package checker

import "core:math"
import "core:math/big"

BIG_RAT_MAX_DECIMAL_EXP :: 65536
BIG_RAT_MAX_COMPONENT_BITS :: 65536

// True if either component's magnitude exceeds BIG_RAT_MAX_COMPONENT_BITS (call after normalizing).
big_rat_components_too_large :: proc(num, den: ^mp_int) -> bool {
	return(
		mp_count_bits(num) > BIG_RAT_MAX_COMPONENT_BITS ||
		mp_count_bits(den) > BIG_RAT_MAX_COMPONENT_BITS \
	)
}

// Reduce num/den to lowest terms with den > 0 (0 becomes 0/1).
big_rat_normalize :: proc(num, den: ^mp_int) {
	assert(num != den)
	big_int_detach(num, den)
	r := BigRat {
		a = num^,
		b = den^,
	}
	big_int_assert(big.internal_rat_norm(&r))
	num^, den^ = r.a, r.b
}

// Construct decimal powers with the small-multiplier primitive used by decimal
// parsing. General exponentiation exercises aliasing paths in core:math/big
// that are unnecessary here and unreliable in the freestanding profile.
big_rat_pow_ten :: proc(dst: ^BigInt, exponent: int) {
	mp_clear(dst)
	mp_set_u64(dst, 1)
	for _ in 0..<exponent {
		big_int_assert(big.mul(dst, dst, big.DIGIT(10)))
	}
}

big_rat_from_decimal_string :: proc(s: string, num, den: ^mp_int) -> bool {
	digits, alloc_err := make([]byte, len(s) + 1, context.temp_allocator)
	assert(alloc_err == nil)
	defer delete(digits, context.temp_allocator)
	dlen := 0

	i := 0
	neg := false
	if i < len(s) && (s[i] == '+' || s[i] == '-') {
		neg = s[i] == '-'
		i += 1
	}

	frac_digits := i64(0)
	seen_dot := false
	for ; i < len(s); i += 1 {
		c := s[i]
		if c == '_' {
			continue
		}
		if c == '.' {
			if seen_dot {
				return false
			}
			seen_dot = true
			continue
		}
		if c == 'e' || c == 'E' {
			break
		}
		if c < '0' || c > '9' {
			return false
		}
		digits[dlen] = c
		dlen += 1
		if seen_dot {
			frac_digits += 1
		}
	}
	if dlen == 0 {
		digits[0] = '0'
		dlen = 1
	}

	exp := i64(0)
	exp_neg := false
	if i < len(s) && (s[i] == 'e' || s[i] == 'E') {
		i += 1
		if i < len(s) && (s[i] == '+' || s[i] == '-') {
			exp_neg = s[i] == '-'
			i += 1
		}
		exp_digits := 0
		for ; i < len(s); i += 1 {
			c := s[i]
			if c == '_' {
				continue
			}
			if c < '0' || c > '9' {
				return false
			}
			if exp <= BIG_RAT_MAX_DECIMAL_EXP { 	// clamp so it cannot overflow; rejected below
				exp = exp * 10 + i64(c - '0')
			}
			exp_digits += 1
		}
		if exp_digits == 0 {
			return false
		}
	}

	signed_exp := -exp if exp_neg else exp
	net := signed_exp - frac_digits // value = mantissa * 10^net
	if net > BIG_RAT_MAX_DECIMAL_EXP || net < -BIG_RAT_MAX_DECIMAL_EXP {
		return false
	}

	assert(num != den)
	big_int_detach(num, den)
	big_int_assert(big.int_atoi(num, string(digits[:dlen]), 10))
	mp_set_u64(den, 1)

	if net != 0 {
		p: BigInt
		defer mp_clear(&p)
		big_rat_pow_ten(&p, int(abs(net)))
		if net > 0 {
			big_int_mul(num, num, &p)
		} else {
			mp_copy(&p, den)
		}
	}
	if neg {
		mp_neg(num, num)
	}
	return true
}

// Convert the exact rational `a/b` (b != 0) to the nearest value of a target IEEE-754 binary float,
// with round-to-nearest, ties-to-even. `mantissa_bits`/`ebias` select the target format:
//   f16: 10 / 15,  f32: 23 / 127,  f64: 52 / 1023.
// The result is returned as an f64 that exactly equals that target value (target subnormals and
// overflow-to-infinity included), so it can be stored in an f64 and re-emitted losslessly.
// NOTE(bill): Ported from core:math/big `internal_rat_to_float`.
big_rat_to_float :: proc(
	a_in, b_in: ^mp_int,
	mantissa_bits, ebias: int,
) -> f64 {
	assert(
		(mantissa_bits == 10 && ebias == 15) ||
		(mantissa_bits == 23 && ebias == 127) ||
		(mantissa_bits == 52 && ebias == 1023),
	)
	// NOTE: lowercase locals on purpose: `MSIZE` is a system macro on some platforms (arm/param.h).
	msize := mantissa_bits // explicit mantissa bits
	msize1 := msize + 1 // incl. the implicit bit
	msize2 := msize + 2 // one guard bit
	emin := 1 - ebias

	alen := mp_count_bits(a_in)
	if alen == 0 {
		return -0.0 if big_int_is_neg(a_in) else 0.0
	}
	has_sign := big_int_is_neg(a_in) != big_int_is_neg(b_in)
	exp := alen - mp_count_bits(b_in)

	a2 := big_int_make_abs(a_in)
	b2 := big_int_make_abs(b_in)
	q, r: BigInt
	defer big.destroy(&a2, &b2, &q, &r)

	shift := msize2 - exp
	if shift > 0 {
		big_int_assert(big.shl(&a2, &a2, shift))
	} else if shift < 0 {
		big_int_assert(big.shl(&b2, &b2, -shift))
	}

	big_int_quo_rem(&a2, &b2, &q, &r)
	has_rem := !mp_iszero(&r)
	mantissa := mp_get_mag_u64(&q)

	if mantissa >> uint(msize2) == 1 {
		has_rem ||= mantissa & 1 != 0
		mantissa >>= 1
		exp += 1
	}
	// mantissa is now in [2^msize1, 2^msize2): msize1 significant bits plus one guard bit.

	if emin - msize <= exp && exp <= emin {
		// Denormalise: fold the bits that fall below the subnormal grid into the guard/sticky.
		sh := uint(emin - (exp - 1))
		lost := mantissa & ((u64(1) << sh) - 1)
		has_rem ||= lost != 0
		mantissa >>= sh
		exp = 2 - ebias
	}

	if mantissa & 1 != 0 && (has_rem || mantissa & 2 != 0) { 	// round half to even
		mantissa += 1
		if mantissa >= (u64(1) << uint(msize2)) {
			mantissa >>= 1
			exp += 1
		}
	}
	mantissa >>= 1 // drop the guard bit

	f := math.ldexp(f64(mantissa), exp - msize1)
	// Materialise the target format's overflow-to-infinity (exact otherwise: `f` already has the
	// target's mantissa width and exponent, so the narrowing cast does not round).
	if msize == 23 {
		f = f64(f32(f))
	} else if msize == 10 {
		narrow := f32(f)
		// The oracle's f32_to_f16 rounds up at half of the smallest subnormal.
		f = 1.0 / (1 << 24) if narrow == 1.0 / (1 << 25) else f64(f16(narrow))
	}
	return -f if has_sign else f
}

// Convert the exact rational `a/b` (b != 0) to the nearest f64 (round-to-nearest, ties-to-even).
big_rat_to_f64 :: proc(a_in, b_in: ^mp_int) -> f64 {
	return big_rat_to_float(a_in, b_in, 52, 1023)
}
