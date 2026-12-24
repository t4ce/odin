package checker

import "base:intrinsics"
import "core:fmt"
import "core:math"
import "core:math/big"

MAX_BIG_INT_SHIFT :: 1024

mp_int :: BigInt
mp_digit :: big.DIGIT
mp_err :: big.Error
MP_OKAY :: big.Error.None
MP_LT :: -1
MP_EQ :: 0
MP_GT :: 1

mp_order :: enum i32 {
	MP_LSB_FIRST = -1,
	MP_MSB_FIRST = 1,
}
mp_endian :: enum i32 {
	MP_LITTLE_ENDIAN = -1,
	MP_NATIVE_ENDIAN = 0,
	MP_BIG_ENDIAN    = 1,
}
MP_LSB_FIRST :: mp_order.MP_LSB_FIRST
MP_MSB_FIRST :: mp_order.MP_MSB_FIRST
MP_LITTLE_ENDIAN :: mp_endian.MP_LITTLE_ENDIAN
MP_NATIVE_ENDIAN :: mp_endian.MP_NATIVE_ENDIAN
MP_BIG_ENDIAN :: mp_endian.MP_BIG_ENDIAN

big_int_dealloc :: proc(dst: ^BigInt) {
	mp_clear(dst)
}

// NOTE: libtommath allows the output to alias an input, so `dst` is not copied first
big_int_add_eq :: proc(dst, x: ^BigInt) {
	big_int_add(dst, dst, x)
}

big_int_sub_eq :: proc(dst, x: ^BigInt) {
	big_int_sub(dst, dst, x)
}

big_int_shl_eq :: proc(dst, x: ^BigInt) {
	big_int_shl(dst, dst, x)
}

big_int_shr_eq :: proc(dst, x: ^BigInt) {
	big_int_shr(dst, dst, x)
}

big_int_mul_eq :: proc(dst, x: ^BigInt) {
	big_int_mul(dst, dst, x)
}

big_int_quo_eq :: proc(dst, x: ^BigInt) {
	big_int_quo(dst, dst, x)
}

big_int_rem_eq :: proc(dst, x: ^BigInt) {
	big_int_rem(dst, dst, x)
}

big_int_sign :: proc(x: ^BigInt) -> i64 {
	if mp_iszero(x) {
		return 0
	}
	return -1 if mp_isneg(x) else 1
}

big_int_from_u64 :: proc(dst: ^BigInt, x: u64) {
	mp_set_u64(dst, x)
}

big_int_from_i64 :: proc(dst: ^BigInt, x: i64) {
	big_int_assert(big.set(dst, x))
}

big_int_init :: proc(dst, src: ^BigInt) {
	mp_copy(src, dst)
}

big_int_make :: proc(b: ^BigInt, abs := false) -> BigInt {
	i: BigInt
	big_int_init(&i, b)
	if abs {
		mp_abs(&i, &i)
	}
	return i
}

big_int_make_abs :: proc(b: ^BigInt) -> BigInt {
	return big_int_make(b, true)
}

big_int_make_u64 :: proc(x: u64) -> BigInt {
	i: BigInt
	big_int_from_u64(&i, x)
	return i
}

big_int_make_i64 :: proc(x: i64) -> BigInt {
	i: BigInt
	big_int_from_i64(&i, x)
	return i
}

big_int_from_string :: proc(dst: ^BigInt, s: string, success: ^bool) {
	success^ = true
	is_negative := false

	base := u64(10)
	text := s
	if len(s) > 2 && s[0] == '0' {
		switch s[1] {
		case 'b':
			base = 2
		case 'o':
			base = 8
		case 'd':
			base = 10
		case 'z':
			base = 12
		case 'x', 'h':
			base = 16
		case:
			break
		}
		if s[1] == 'd' || base != 10 {
			text = s[2:]
		}
	}

	big_int_from_u64(dst, 0)
	i, digit_count := 0, 0
	for ; i < len(text); i += 1 {
		r := text[i]
		if r == '-' {
			if is_negative {
				// NOTE(Jeroen): Can't have a doubly negative number.
				success^ = false
				return
			}
			is_negative = true
			continue
		}
		if r == '_' {
			continue
		}
		v := u64_digit_value(rune(r))
		if v >= base {
			// NOTE(Jeroen): Can still be a valid integer if the next character is an `e` or `E`.
			if r != 'e' && r != 'E' {
				success^ = false
			}
			break
		}
		digit_count += 1

		big_int_assert(big.mul(dst, dst, big.DIGIT(base)))
		big_int_assert(big.int_add_digit(dst, dst, big.DIGIT(v)))
	}
	if digit_count == 0 {
		// a base prefix with only digit separators after it, `0x_`, has no digits at all
		success^ = false
		return
	}
	if i < len(text) && (text[i] == 'e' || text[i] == 'E') {
		i += 1
		if base != 10 {
			// An exponent is only meaningful for a base 10 literal.
			success^ = false
			return
		}
		if i >= len(text) {
			// Nothing follows the exponent marker.
			success^ = false
			return
		}
		if text[i] == '-' {
			// A negative exponent is never an integer.
			// The caller is expected to parse the value as a float instead.
			success^ = false
			return
		}
		if text[i] == '+' {
			i += 1
		}

		exp := u64(0)
		exp_digits := 0
		for ; i < len(text); i += 1 {
			r := text[i]
			if r == '_' {
				continue
			}
			if r < '0' || r > '9' {
				success^ = false
				return
			}
			exp = exp * 10 + u64(r - '0')
			exp_digits += 1
		}
		if exp_digits == 0 {
			success^ = false
			return
		}

		// NOTE(bill): Just limit the maximum exponent to bigger than the actual maximum to allow for keeping overflows
		if exp > 512 {
			success^ = false
			return
		}

		b := big_int_make_u64(base)
		defer big_int_dealloc(&b)
		tmp: BigInt
		defer big_int_dealloc(&tmp)
		big_int_exp_u64(&tmp, &b, exp, success)
		big_int_mul_eq(dst, &tmp)
	}

	if is_negative {
		big_int_neg(dst, dst)
	}
}

big_int_can_be_represented_in_64_bits :: proc(x: ^BigInt) -> bool {
	return mp_count_bits(x) <= 64
}

big_int_to_u64 :: proc(x: ^BigInt) -> u64 {
	assert(!mp_isneg(x))
	return mp_get_mag_u64(x)
}

big_int_to_i64 :: proc(x: ^BigInt) -> i64 {
	mag := mp_get_mag_u64(x)
	return i64(-mag if mp_isneg(x) else mag)
}

big_int_to_f64 :: proc(x: ^BigInt) -> f64 {
	bits := mp_count_bits(x)
	if bits <= 63 {
		f := f64(mp_get_mag_u64(x))
		return -f if big_int_is_neg(x) else f
	}
	shift := bits - 63
	top, err := big.int_bitfield_extract(x, shift, 63)
	big_int_assert(err)
	mantissa := u64(top)
	lsb, lsb_err := big.count_lsb(x)
	big_int_assert(lsb_err)
	if lsb < shift {
		mantissa |= 1
	}
	f := math.ldexp(f64(mantissa), shift)
	return -f if big_int_is_neg(x) else f
}

big_int_neg :: proc(dst, x: ^BigInt) {
	mp_neg(x, dst)
}

big_int_cmp :: proc(x, y: ^BigInt) -> int {
	cmp, err := big.compare(x, y)
	big_int_assert(err)
	return cmp
}

big_int_cmp_zero :: proc(x: ^BigInt) -> int {
	return int(big_int_sign(x))
}

big_int_is_zero :: proc(x: ^BigInt) -> bool {
	return mp_iszero(x)
}

big_int_add :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.add(dst, x, y))
}

big_int_sub :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.sub(dst, x, y))
}

big_int_shl :: proc(dst, x, y: ^BigInt) {
	yy := int(i32(big_int_to_i64(y)))
	big_int_detach(dst, x, y)
	big_int_assert(big.shl(dst, x, yy))
}

big_int_shr :: proc(dst, x, y: ^BigInt) {
	yy := int(i32(big_int_to_i64(y)))
	big_int_detach(dst, x, y)
	big_int_assert(big.shr_signed(dst, x, max(0, yy)))
}

big_int_mul_u64 :: proc(dst, x: ^BigInt, y: u64) {
	d := big_int_make_u64(y)
	defer big_int_dealloc(&d)
	big_int_mul(dst, x, &d)
}

big_int_exp_u64 :: proc(dst, x: ^BigInt, y: u64, success: ^bool) {
	if y > u64(max(i32)) {
		success^ = false
		return
	}

	// Decimal integer exponents are capped at 512 by the caller. Reuse the
	// small multiply path so the freestanding profile does not depend on the
	// generic power helper's destination aliasing.
	big_int_from_u64(dst, 1)
	for _ in 0..<y {
		big_int_mul(dst, dst, x)
	}
	success^ = true
}

big_int_mul :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.mul(dst, x, y))
}

leading_zeros_u64 :: proc(x: u64) -> u64 {
	return u64(intrinsics.count_leading_zeros(x))
}

// `big_int_quo_rem` sets z to the quotient x/y and r to the remainder x%y
// and returns the pair (z, r) for y != 0.
// if y == 0, a division-by-zero run-time panic occurs.
//
// q = x/y with the result truncated to zero
// r = x - y*q
big_int_quo_rem :: proc(x, y, q_, r_: ^BigInt) {
	assert(q_ == nil || q_ != r_)
	big_int_detach(q_, x, y, r_)
	big_int_detach(r_, x, y)
	big_int_assert(big.divmod(q_, r_, x, y))
}

big_int_quo :: proc(z, x, y: ^BigInt) {
	big_int_quo_rem(x, y, z, nil)
}

big_int_rem :: proc(z, x, y: ^BigInt) {
	big_int_quo_rem(x, y, nil, z)
}

big_int_mod_mod :: proc(z, x, y: ^BigInt) {
	big_int_detach(z, x, y)
	q: BigInt
	defer big_int_dealloc(&q)
	big_int_rem(&q, x, y)
	big_int_add(&q, &q, y)
	big_int_rem(z, &q, y)
}

big_int_euclidean_mod :: proc(z, x, y: ^BigInt) {
	big_int_detach(z, x, y)
	y0 := big_int_make_abs(y)
	defer big_int_dealloc(&y0)
	big_int_rem(z, x, y)
	if big_int_is_neg(z) {
		big_int_add(z, z, &y0)
	}
}

big_int_and :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.bit_and(dst, x, y))
}

big_int_and_not :: proc(dst, x, y: ^BigInt) {
	ny: BigInt
	defer big_int_dealloc(&ny)
	big_int_assert(big.bit_complement(&ny, y))
	big_int_detach(dst, y)
	big_int_and(dst, x, &ny)
}

big_int_xor :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.bit_xor(dst, x, y))
}

big_int_or :: proc(dst, x, y: ^BigInt) {
	big_int_detach(dst, x, y)
	big_int_assert(big.bit_or(dst, x, y))
}

big_int_not :: proc(dst, x: ^BigInt, bit_count: i32, is_signed: bool) {
	assert(bit_count >= 0)
	big_int_detach(dst, x)
	if bit_count == 0 {
		big_int_from_u64(dst, 0)
		return
	}
	if big_int_is_neg(x) {
		// ~x == -x - 1
		big_int_neg(dst, x)
		mp_decr(dst)
		big_int_assert(big.mod_bits(dst, dst, int(bit_count)))
		return
	}

	mask, v: BigInt
	defer big.destroy(&mask, &v)
	big_int_assert(big.power_of_two(&mask, int(bit_count)))
	mp_decr(&mask)
	big_int_assert(big.mod_bits(&v, x, int(bit_count)))
	big_int_xor(dst, &v, &mask)

	if is_signed && mp_count_bits(dst) == int(bit_count) {
		big_int_assert(big.power_of_two(&mask, int(bit_count)))
		big_int_sub(dst, dst, &mask)
	}
}

big_int_is_neg :: proc(x: ^BigInt) -> bool {
	return x != nil && mp_isneg(x)
}

big_int_to_string :: proc(
	allocator: Allocator,
	x: ^BigInt,
	base: u64 = 10,
) -> string {
	assert(2 <= base && base <= 16)

	// The diagnostic cutoff is in libtommath limbs (60 bits at the pinned Linux build).
	MP_DIGIT_BITS :: 60
	if mp_count_bits(x) > 497 * MP_DIGIT_BITS {
		decimal, err := big.int_itoa_string(x, 10)
		big_int_assert(err)
		defer delete(decimal)
		sign := "-" if big_int_is_neg(x) else ""
		digits := decimal[len(sign):]
		top := 0
		for c in transmute([]u8)digits[:4] {
			top = top * 10 + int(c - '0')
		}
		// gb_snprintf truncates the mantissa for "%.f".
		mant := int(1.0e-3 * f64(top))
		return fmt.aprintf(
			"~ %s%de%d",
			sign,
			mant,
			len(digits) - 1,
			allocator = allocator,
		)
	}

	s, err := big.int_itoa_string(x, i8(base), allocator = allocator)
	big_int_assert(err)
	if base > 10 {
		for &c in transmute([]u8)s {
			if 'A' <= c && c <= 'F' {
				c += 'a' - 'A'
			}
		}
	}
	return s
}

big_int_log2 :: proc(x: ^BigInt) -> int {
	return mp_count_bits(x) - 1
}

mp_abs :: proc(x, dst: ^mp_int) -> mp_err {
	big_int_detach(dst, x)
	return big_int_assert(big.abs(dst, x))
}

mp_clear :: proc(dst: ^mp_int) {
	big.destroy(dst)
}

mp_cmp_d :: proc(x: ^mp_int, y: mp_digit) -> int {
	cmp, err := big.compare(x, y)
	big_int_assert(err)
	return cmp
}

mp_copy :: proc(x, dst: ^mp_int) -> mp_err {
	big_int_detach(dst, x)
	return big_int_assert(big.copy(dst, x))
}

mp_count_bits :: proc(x: ^mp_int) -> int {
	bits, err := big.count_bits(x)
	big_int_assert(err)
	return bits
}

mp_decr :: proc(dst: ^mp_int) -> mp_err {
	return mp_sub_d(dst, 1, dst)
}

mp_get_mag_u64 :: proc(x: ^mp_int) -> u64 {
	if mp_iszero(x) {
		return 0
	}
	bits, err := big.int_bitfield_extract(x, 0, 64)
	big_int_assert(err)
	return u64(bits)
}

mp_init :: proc(dst: ^mp_int) -> mp_err {
	return big_int_assert(big.zero(dst))
}

mp_isneg :: proc(x: ^mp_int) -> bool {
	return x.sign == .Negative
}

mp_iszero :: proc(x: ^mp_int) -> bool {
	return x.used == 0
}

mp_neg :: proc(x, dst: ^mp_int) -> mp_err {
	big_int_detach(dst, x)
	return big_int_assert(big.neg(dst, x))
}

mp_pack :: proc(
	rop: rawptr,
	maxcount: uint,
	written: ^uint,
	order: mp_order,
	size: uint,
	endian: mp_endian,
	nails: uint,
	op: ^mp_int,
) -> mp_err {
	count := mp_pack_count(op, nails, size)
	if count > maxcount {
		return .Buffer_Overflow
	}
	little :=
		endian == MP_LITTLE_ENDIAN ||
		(endian == MP_NATIVE_ENDIAN && ODIN_ENDIAN == .Little)
	nail_bytes, odd_nails := nails / 8, nails % 8
	word_bits := size * 8 - nails
	magnitude_bits := uint(mp_count_bits(op))
	out := ([^]byte)(rop)
	for i in 0 ..< count {
		word := i if order == MP_LSB_FIRST else count - 1 - i
		for j in 0 ..< size {
			index := j if little else size - 1 - j
			bits := byte(0)
			if j < size - nail_bytes {
				offset := i * word_bits + j * 8
				// Extraction past the magnitude's last bit is an error in core:math/big.
				if offset < magnitude_bits {
					width := 8 if j < size - nail_bytes - 1 else 8 - odd_nails
					v, err := big.int_bitfield_extract(op, int(offset), int(width))
					big_int_assert(err)
					bits = byte(v)
				}
			}
			out[word * size + index] = bits
		}
	}
	if written != nil {
		written^ = count
	}
	return MP_OKAY
}

mp_pack_count :: proc(op: ^mp_int, nails, size: uint) -> uint {
	assert(size > 0 && size <= max(uint) / 8 && nails < size * 8)
	word_bits := size * 8 - nails
	bits := uint(mp_count_bits(op))
	return bits / word_bits + uint(bits % word_bits != 0)
}

mp_set_u64 :: proc(dst: ^mp_int, x: u64) {
	big_int_assert(big.set(dst, x))
}

mp_sub_d :: proc(x: ^mp_int, y: mp_digit, dst: ^mp_int) -> mp_err {
	big_int_detach(dst, x)
	return big_int_assert(big.sub(dst, x, y))
}

@(private)
big_int_assert :: proc(err: big.Error, loc := #caller_location) -> big.Error {
	if err != nil {
		errors := big.Error_String
		panic(errors[err], loc)
	}
	return err
}

@(private)
big_int_detach :: proc(dst: ^BigInt, inputs: ..^BigInt) {
	if dst == nil || raw_data(dst.digit) == nil {
		return
	}
	for src in inputs {
		if src != nil && dst != src && raw_data(dst.digit) == raw_data(src.digit) {
			// A copied Int header can share limbs with a different input pointer.
			dst^ = big_int_make(dst)
			return
		}
	}
}
