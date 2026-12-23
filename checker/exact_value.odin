package checker

import "core:fmt"
import "core:hash"
import "core:math"
import "core:math/big"
import "core:mem"
import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

hash_exact_value :: proc(v: ExactValue) -> uintptr {
	v := v
	res: uintptr
	#partial switch v.kind {
	case ExactValue_Invalid:
		return 0
	case ExactValue_Bool:
		res = uintptr(hash.fnv32a(([^]byte)(&v.value_bool)[:size_of(bool)]))
	case ExactValue_String:
		res = uintptr(hash.fnv32a(transmute([]byte)v.value_string))
	case ExactValue_String16:
		res = uintptr(
			hash.fnv32a(
				([^]byte)(v.value_string16.text)[:v.value_string16.len * size_of(u16)],
			),
		)
	case ExactValue_Integer:
		key := hash_integer_digits(&v.value_integer)
		last := u32(1) if mp_isneg(&v.value_integer) else 0
		res = uintptr((key ~ last) * u32(0x01000193))
	case ExactValue_Float:
		res = uintptr(hash.fnv32a(([^]byte)(&v.value_float)[:size_of(f64)]))
	case ExactValue_Rational:
		n := &v.value_rational.a
		d := &v.value_rational.b
		kn := hash_integer_digits(n)
		kd := hash_integer_digits(d)
		sign := u32(1) if mp_isneg(n) else 0
		res = uintptr(((kn ~ sign) * u32(0x01000193)) ~ kd)
	case ExactValue_Pointer:
		res = uintptr(ptr_map_hash_key(uintptr(v.value_pointer)))
	case ExactValue_Complex:
		res =
			hash_exact_value(v.value_complex.real) ~
			(hash_exact_value(v.value_complex.imag) * 0x01000193)
	case ExactValue_Quaternion:
		res =
			hash_exact_value(v.value_quaternion.real) ~
			(hash_exact_value(v.value_quaternion.imag) * 0x01000193) ~
			(hash_exact_value(v.value_quaternion.jmag) * 0x01000193) ~
			(hash_exact_value(v.value_quaternion.kmag) * 0x01000193)
	case ExactValue_Compound:
		res = uintptr(ptr_map_hash_key(rawptr(v.value_compound)))
	case ExactValue_Procedure:
		res = uintptr(ptr_map_hash_key(rawptr(v.value_procedure)))
	case ExactValue_AsmTemplate:
		res = uintptr(ptr_map_hash_key(rawptr(v.value_asm_template)))
	case ExactValue_Typeid:
		res = uintptr(ptr_map_hash_key(rawptr(v.value_typeid)))
	case ExactValue_Variant:
		res = uintptr(ptr_map_hash_key(rawptr(v.value_variant)))
	case:
		res = uintptr(hash.fnv32a(([^]byte)(&v)[:size_of(ExactValue)]))
	}
	return res & 0x7fffffff

	hash_integer_digits :: proc(x: ^BigInt) -> u32 {
		count := big.internal_int_pack_count(x, u64, 4)
		digits := make([]u64, count, context.temp_allocator)
		defer delete(digits, context.temp_allocator)
		written, err := big.internal_int_pack(x, digits, 4)
		assert(written == count && err == nil)
		return hash.fnv32a(mem.slice_data_cast([]byte, digits))
	}
}

exact_value_compound :: proc(node: ^Ast) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Compound,
	}
	result.value_compound = node
	return result
}
exact_value_bool :: proc(b: bool) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Bool,
	}
	result.value_bool = b
	return result
}
exact_value_string :: proc(string: string) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_String,
	}
	result.value_string = string
	return result
}
exact_value_string16 :: proc(string: String16) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_String16,
	}
	result.value_string16 = string
	return result
}
exact_value_to_path_string :: proc(v: ExactValue, out: ^string) -> bool {
	out^ = ""
	if v.kind == ExactValue_String {
		out^ = v.value_string
		return true
	}
	if v.kind == ExactValue_String16 {
		out^ = string16_to_string(permanent_allocator(), v.value_string16)
		return v.value_string16.len == 0 || len(out^) > 0
	}
	return false
}
exact_value_i64 :: proc(i: i64) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Integer,
	}
	big_int_from_i64(&result.value_integer, i)
	return result
}
exact_value_u64 :: proc(i: u64) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Integer,
	}
	big_int_from_u64(&result.value_integer, i)
	return result
}
exact_value_float :: proc(f: f64) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Float,
	}
	result.value_float = f
	return result
}
// Make an exact-rational value from num/den (copied and reduced to lowest terms, den > 0).
exact_value_rational_from_ints :: proc(num, den: ^BigInt) -> ExactValue {
	br := permanent_alloc_item(BigRat)
	mp_init(&br.a)
	mp_init(&br.b)
	mp_copy(num, &br.a)
	mp_copy(den, &br.b)
	big_rat_normalize(&br.a, &br.b)
	result := ExactValue {
		kind = ExactValue_Rational,
	}
	result.value_rational = br
	return result
}
exact_value_rational_from_integer :: proc(i: ^BigInt) -> ExactValue {
	one: mp_int
	mp_init(&one)
	defer mp_clear(&one)
	mp_set_u64(&one, 1)
	return exact_value_rational_from_ints(i, &one)
}
exact_value_rational_arith_result :: proc(num, den: ^BigInt) -> ExactValue {
	r := exact_value_rational_from_ints(num, den) // normalizes (GCD reduce)
	if big_rat_components_too_large(&r.value_rational.a, &r.value_rational.b) {
		return exact_value_float(
			big_rat_to_f64(&r.value_rational.a, &r.value_rational.b),
		)
	}
	return r
}
exact_value_as_rational_if_integer :: proc(v: ExactValue) -> ExactValue {
	v := v
	if v.kind == ExactValue_Integer {
		return exact_value_rational_from_integer(&v.value_integer)
	}
	return v
}
// Exact-component constructors: each component is a numeric ExactValue (Integer/Rational/Float).
exact_value_complex_ev :: proc(real, imag: ExactValue) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Complex,
	}
	result.value_complex = permanent_alloc_item(ExactComplex)
	result.value_complex.real = real
	result.value_complex.imag = imag
	return result
}
exact_value_quaternion_ev :: proc(
	real, imag, jmag, kmag: ExactValue,
) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Quaternion,
	}
	result.value_quaternion = permanent_alloc_item(ExactQuaternion)
	result.value_quaternion.real = real
	result.value_quaternion.imag = imag
	result.value_quaternion.jmag = jmag
	result.value_quaternion.kmag = kmag
	return result
}
exact_value_complex :: proc(real, imag: f64) -> ExactValue {
	return exact_value_complex_ev(
		exact_value_float(real),
		exact_value_float(imag),
	)
}
exact_value_quaternion :: proc(real, imag, jmag, kmag: f64) -> ExactValue {
	return exact_value_quaternion_ev(
		exact_value_float(real),
		exact_value_float(imag),
		exact_value_float(jmag),
		exact_value_float(kmag),
	)
}
exact_value_pointer :: proc(ptr: i64) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Pointer,
	}
	result.value_pointer = ptr
	return result
}
exact_value_procedure :: proc(node: ^Ast) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Procedure,
	}
	result.value_procedure = node
	return result
}
exact_value_typeid :: proc(type: ^Type) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Typeid,
	}
	result.value_typeid = type
	return result
}
exact_value_variant :: proc(node: ^Ast) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Variant,
	}
	result.value_variant = node
	return result
}
exact_value_integer_from_string :: proc(string: string) -> ExactValue {
	result := ExactValue {
		kind = ExactValue_Integer,
	}
	success: bool
	big_int_from_string(&result.value_integer, string, &success)
	if !success {
		result = ExactValue {
			kind = ExactValue_Invalid,
		}
	}
	return result
}
float_from_string :: proc(string: string, success: ^bool = nil) -> f64 {
	buf: [128]byte
	data := buf[:]
	if len(string) >= 128 {
		data = make([]byte, len(string) + 1, context.temp_allocator)
		defer delete(data, context.temp_allocator)
		n := 0
		for c in transmute([]byte)string {
			c := c
			if c == '_' {continue}
			if c == 'E' {c = 'e'}
			data[n] = c
			n += 1
		}
		data[n] = 0
		f, nr, _ := strconv.parse_f64_prefix(strings.string_from_ptr(raw_data(data), n))
		if success != nil {success^ = nr == n}
		return f
	}
	n := 0
	for c in transmute([]byte)string {
		c := c
		if c == '_' {continue}
		if c == 'E' {c = 'e'}
		data[n] = c
		n += 1
	}
	data[n] = 0
	f, nr, _ := strconv.parse_f64_prefix(strings.string_from_ptr(raw_data(data), n))
	if success != nil {success^ = nr == n}
	return f
	/*
	isize i = 0;
	u8 *str = string.text;
	isize len = string.len;

	f64 sign = 1.0;
	if (str[i] == '-') {
		sign = -1.0;
		i++;
	} else if (*str == '+') {
		i++;
	}

	f64 value = 0.0;
	for (; i < len; i++) {
		Rune r = cast(Rune)str[i];
		if (r == '_') {
			continue;
		}
		i64 v = digit_value(r);
		if (v >= 10) {
			break;
		}
		value *= 10.0;
		value += v;
	}

	if (str[i] == '.') {
		f64 pow10 = 10.0;
		i++;
		for (; i < string.len; i++) {
			Rune r = cast(Rune)str[i];
			if (r == '_') {
				continue;
			}
			i64 v = digit_value(r);
			if (v >= 10) {
				break;
			}
			value += v/pow10;
			pow10 *= 10.0;
		}
	}

	bool frac = false;
	f64 scale = 1.0;
	if ((str[i] == 'e') || (str[i] == 'E')) {
		i++;

		if (str[i] == '-') {
			frac = true;
			i++;
		} else if (str[i] == '+') {
			i++;
		}

		u32 exp = 0;
		for (; i < len; i++) {
			Rune r = cast(Rune)str[i];
			if (r == '_') {
				continue;
			}
			u32 d = cast(u32)digit_value(r);
			if (d >= 10) {
				break;
			}
			exp = exp * 10 + d;
		}
		if (exp > 308) exp = 308;

		while (exp >= 50) { scale *= 1e50; exp -= 50; }
		while (exp >=  8) { scale *= 1e8;  exp -=  8; }
		while (exp >   0) { scale *= 10.0; exp -=  1; }
	}

	return sign * (frac ? (value / scale) : (value * scale));
*/
}
exact_value_float_from_string :: proc(string: string) -> ExactValue {
	if len(string) > 2 && string[0] == '0' && string[1] == 'h' {
		digit_count := 0
		for i := 2; i < len(string); i += 1 {
			if string[i] != '_' {digit_count += 1}
		}
		u := u64_from_string(string)
		if digit_count == 4 {
			x := u16(u)
			f := f32(transmute(f16)x)
			return exact_value_float(f64(f))
		} else if digit_count == 8 {
			x := u32(u)
			f := transmute(f32)x
			return exact_value_float(f64(f))
		} else if digit_count == 16 {
			f := transmute(f64)u
			return exact_value_float(f)
		} else {
			// GB_PANIC("Invalid hexadecimal float, expected 4, 8, or 16 digits, got %td", digit_count);
			// NOTE(bill): This should be caught by the tokenizer, so just pretend it's an f64
			f := transmute(f64)u
			return exact_value_float(f)
		}
	}
	if !string_contains_char(string, '.') && !string_contains_char(string, '-') {
		// NOTE(bill): treat as integer
		return exact_value_integer_from_string(string)
	}
	// A finite base-10 floating-point literal is kept as an EXACT rational so that constant folding is
	// exact and only rounds once, when the constant is finally given a concrete type (see
	// `exact_value_to_float` and `check_representable_as_constant`). This mirrors Go's `go/constant`,
	// where small values are held as `big.Rat`. The `0h...` hexadecimal-float path above keeps its
	// exact bit pattern as an `f64`; that is also the side channel for the +/-Inf and NaN values that a
	// rational cannot represent.
	num, den: mp_int
	if big_rat_from_decimal_string(string, &num, &den) {
		// A zero-valued literal stays an f64 so that signed zero survives: a rational 0/1 has no sign,
		// but `-0.0` (unary minus applied to this `0.0`) must keep its sign bit.
		is_zero := mp_iszero(&num)
		if is_zero {
			mp_clear(&num)
			mp_clear(&den)
			return exact_value_float(0.0)
		}
		r := exact_value_rational_from_ints(&num, &den)
		mp_clear(&num)
		mp_clear(&den)
		return r
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_from_basic_literal :: proc(
	kind: TokenKind,
	string: string,
) -> ExactValue {
	#partial switch kind {
	case Token_String:
		return exact_value_string(string)
	case Token_Integer:
		return exact_value_integer_from_string(string)
	case Token_Float:
		return exact_value_float_from_string(string)
	case Token_Imag:
		str := string
		last_rune := rune(str[len(str) - 1])
		str = str[:len(str) - 1] // Ignore the 'i|j|k'
		// Parse the magnitude with the same exact (rational) path as an ordinary float literal so the
		// imaginary component keeps full precision rather than being pre-rounded to f64.
		imag := exact_value_float_from_string(str)
		zero := exact_value_i64(0)
		switch last_rune {
		case 'i':
			return exact_value_complex_ev(zero, imag)
		case 'j':
			return exact_value_quaternion_ev(zero, zero, imag, zero)
		case 'k':
			return exact_value_quaternion_ev(zero, zero, zero, imag)
		case:
			panic("Invalid imaginary basic literal")
		}
	case Token_Rune:
		r := utf8.RUNE_ERROR
		if len(string) == 1 {
			r = rune(string[0])
		} else {
			r, _ = utf8.decode_rune_in_string(string)
		}
		return exact_value_i64(i64(r))
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_to_integer :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Bool:
		i: i64
		if v.value_bool {
			i = 1
		}
		return exact_value_i64(i)
	case ExactValue_Integer:
		return v
	case ExactValue_Float:
		min := f64(-9223372036854775808) // -2^63
		max := -min // 2^63, one past I64_MAX
		// NOTE: the conversion below is undefined outside of this range, NaN included
		if !(v.value_float >= min && v.value_float < max) {
			break
		}
		i := i64(v.value_float)
		f := f64(i)
		if f == v.value_float {
			return exact_value_i64(i)
		}
	case ExactValue_Pointer:
		return exact_value_i64(i64(int(v.value_pointer)))
	case ExactValue_Rational:
		// NOTE(bill): Only an exact integer (den == 1 after reduction) converts to an integer
		if mp_cmp_d(&v.value_rational.b, 1) == MP_EQ {
			r := ExactValue {
				kind = ExactValue_Integer,
			}
			mp_init(&r.value_integer)
			mp_copy(&v.value_rational.a, &r.value_integer)
			return r
		}
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_to_float :: proc(v: ExactValue) -> ExactValue {
	v := v
	#partial switch v.kind {
	case ExactValue_Integer:
		return exact_value_float(big_int_to_f64(&v.value_integer))
	case ExactValue_Float:
		return v
	case ExactValue_Rational:
		return exact_value_float(
			big_rat_to_f64(&v.value_rational.a, &v.value_rational.b),
		)
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_to_complex :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer, ExactValue_Float, ExactValue_Rational:
		return exact_value_complex_ev(v, exact_value_i64(0)) // keep the real component exact
	case ExactValue_Complex:
		return v
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_to_quaternion :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer, ExactValue_Float, ExactValue_Rational:
		return exact_value_quaternion_ev(
			v,
			exact_value_i64(0),
			exact_value_i64(0),
			exact_value_i64(0),
		)
	case ExactValue_Complex:
		return exact_value_quaternion_ev(
			v.value_complex.real,
			v.value_complex.imag,
			exact_value_i64(0),
			exact_value_i64(0),
		)
	case ExactValue_Quaternion:
		return v
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_real :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer, ExactValue_Float, ExactValue_Rational:
		return v
	case ExactValue_Complex:
		return v.value_complex.real
	case ExactValue_Quaternion:
		return v.value_quaternion.real
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_imag :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer, ExactValue_Float, ExactValue_Rational:
		return exact_value_i64(0)
	case ExactValue_Complex:
		return v.value_complex.imag
	case ExactValue_Quaternion:
		return v.value_quaternion.imag
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_jmag :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer,
	     ExactValue_Float,
	     ExactValue_Rational,
	     ExactValue_Complex:
		return exact_value_i64(0)
	case ExactValue_Quaternion:
		return v.value_quaternion.jmag
	}
	return ExactValue{kind = ExactValue_Invalid}
}
exact_value_kmag :: proc(v: ExactValue) -> ExactValue {
	#partial switch v.kind {
	case ExactValue_Integer,
	     ExactValue_Float,
	     ExactValue_Rational,
	     ExactValue_Complex:
		return exact_value_i64(0)
	case ExactValue_Quaternion:
		return v.value_quaternion.kmag
	}
	return ExactValue{kind = ExactValue_Invalid}
}
// gb_internal ExactValue exact_value_make_imag(ExactValue v) {
// 	switch (v.kind) {
// 	case ExactValue_Integer:
// 		return exact_value_complex(0, exact_value_to_float(v).value_float);
// 	case ExactValue_Float:
// 		return exact_value_complex(0, v.value_float);
// 	default:
// 		GB_PANIC("Expected an integer or float type for 'exact_value_make_imag'");
// 	}
// 	ExactValue r = {ExactValue_Invalid};
// 	return r;
// }

// gb_internal ExactValue exact_value_make_jmag(ExactValue v) {
// 	switch (v.kind) {
// 	case ExactValue_Integer:
// 		return exact_value_quaternion(0, 0, exact_value_to_float(v).value_float, 0);
// 	case ExactValue_Float:
// 		return exact_value_quaternion(0, 0, v.value_float, 0);
// 	default:
// 		GB_PANIC("Expected an integer or float type for 'exact_value_make_jmag'");
// 	}
// 	ExactValue r = {ExactValue_Invalid};
// 	return r;
// }

// gb_internal ExactValue exact_value_make_kmag(ExactValue v) {
// 	switch (v.kind) {
// 	case ExactValue_Integer:
// 		return exact_value_quaternion(0, 0, 0, exact_value_to_float(v).value_float);
// 	case ExactValue_Float:
// 		return exact_value_quaternion(0, 0, 0, exact_value_to_float(v).value_float);
// 	default:
// 		GB_PANIC("Expected an integer or float type for 'exact_value_make_kmag'");
// 	}
// 	ExactValue r = {ExactValue_Invalid};
// 	return r;
// }

exact_value_to_i64 :: proc(v: ExactValue) -> i64 {
	v := exact_value_to_integer(v)
	if v.kind == ExactValue_Integer {
		return big_int_to_i64(&v.value_integer)
	}
	return 0
}
exact_value_to_u64 :: proc(v: ExactValue) -> u64 {
	v := exact_value_to_integer(v)
	if v.kind == ExactValue_Integer {
		return big_int_to_u64(&v.value_integer)
	}
	return 0
}
exact_value_to_f64 :: proc(v: ExactValue) -> f64 {
	v := exact_value_to_float(v)
	if v.kind == ExactValue_Float {
		return v.value_float
	}
	return 0.0
}
exact_unary_operator_value :: proc(
	op: TokenKind,
	v: ExactValue,
	precision: i32,
	is_unsigned: bool,
) -> ExactValue {
	v := v
	#partial switch op {
	case Token_Add:
		#partial switch v.kind {
		case ExactValue_Invalid,
		     ExactValue_Integer,
		     ExactValue_Rational,
		     ExactValue_Float,
		     ExactValue_Complex,
		     ExactValue_Quaternion:
			return v
		}
	case Token_Sub:
		#partial switch v.kind {
		case ExactValue_Invalid:
			return v
		case ExactValue_Integer:
			i := ExactValue {
				kind = ExactValue_Integer,
			}
			big_int_neg(&i.value_integer, &v.value_integer)
			return i
		case ExactValue_Float:
			i := v
			i.value_float = -i.value_float
			return i
		case ExactValue_Rational:
			n: mp_int
			mp_init(&n)
			defer mp_clear(&n)
			big_int_neg(&n, &v.value_rational.a)
			return exact_value_rational_from_ints(&n, &v.value_rational.b)
		case ExactValue_Complex:
			re := exact_unary_operator_value(
				Token_Sub,
				v.value_complex.real,
				precision,
				is_unsigned,
			)
			im := exact_unary_operator_value(
				Token_Sub,
				v.value_complex.imag,
				precision,
				is_unsigned,
			)
			return exact_value_complex_ev(re, im)
		case ExactValue_Quaternion:
			re := exact_unary_operator_value(
				Token_Sub,
				v.value_quaternion.real,
				precision,
				is_unsigned,
			)
			im := exact_unary_operator_value(
				Token_Sub,
				v.value_quaternion.imag,
				precision,
				is_unsigned,
			)
			jm := exact_unary_operator_value(
				Token_Sub,
				v.value_quaternion.jmag,
				precision,
				is_unsigned,
			)
			km := exact_unary_operator_value(
				Token_Sub,
				v.value_quaternion.kmag,
				precision,
				is_unsigned,
			)
			return exact_value_quaternion_ev(re, im, jm, km)
		}
	case Token_Xor:
		#partial switch v.kind {
		case ExactValue_Invalid:
			return v
		case ExactValue_Integer:
			assert(precision != 0)
			i := ExactValue {
				kind = ExactValue_Integer,
			}
			big_int_not(&i.value_integer, &v.value_integer, precision, !is_unsigned)
			return i
		case:
			break
		}
	case Token_Not:
		#partial switch v.kind {
		case ExactValue_Invalid:
			return v
		case ExactValue_Bool:
			return exact_value_bool(!v.value_bool)
		}
	}
	error_value: ExactValue
	return error_value
}
// NOTE(bill): Make sure things are evaluated in correct order
exact_value_order :: proc(v: ExactValue) -> i32 {
	#partial switch v.kind {
	case ExactValue_Invalid, ExactValue_Compound, ExactValue_Variant:
		return 0
	case ExactValue_Bool, ExactValue_String, ExactValue_String16:
		return 1
	case ExactValue_Integer:
		return 2
	case ExactValue_Rational:
		// exact; between integer and (lossy) float
		return 3
	case ExactValue_Float:
		return 4
	case ExactValue_Complex:
		return 5
	case ExactValue_Quaternion:
		return 6
	case ExactValue_Pointer:
		return 7
	case ExactValue_Procedure, ExactValue_Typeid:
		return 8
	case:
		fmt.panicf("How'd you get here? Invalid Value.kind %d", v.kind)
	}
}
match_exact_values :: proc(x, y: ^ExactValue) {
	if exact_value_order(y^) < exact_value_order(x^) {
		match_exact_values(y, x)
		return
	}
	#partial switch x.kind {
	case ExactValue_Invalid:
		y^ = x^
		return
	case ExactValue_Bool,
	     ExactValue_String,
	     ExactValue_String16,
	     ExactValue_Quaternion,
	     ExactValue_Pointer,
	     ExactValue_Compound,
	     ExactValue_Procedure,
	     ExactValue_Typeid:
		return
	case ExactValue_Integer:
		#partial switch y.kind {
		case ExactValue_Integer:
			return
		case ExactValue_Rational:
			// Promote the integer to an exact rational so folding stays exact.
			x^ = exact_value_rational_from_integer(&x.value_integer)
			return
		case ExactValue_Float:
			// TODO(bill): Is this good enough?
			x^ = exact_value_float(big_int_to_f64(&x.value_integer))
			return
		case ExactValue_Complex:
			x^ = exact_value_to_complex(x^) // keep the integer component exact
			return
		case ExactValue_Quaternion:
			x^ = exact_value_to_quaternion(x^) // keep the integer component exact
			return
		}
	case ExactValue_Rational:
		#partial switch y.kind {
		case ExactValue_Rational:
			return
		case ExactValue_Float:
			x^ = exact_value_to_float(x^)
			return
		case ExactValue_Complex:
			x^ = exact_value_to_complex(x^)
			return
		case ExactValue_Quaternion:
			x^ = exact_value_to_quaternion(x^)
			return
		}
	case ExactValue_Float:
		#partial switch y.kind {
		case ExactValue_Float:
			return
		case ExactValue_Complex:
			x^ = exact_value_to_complex(x^)
			return
		case ExactValue_Quaternion:
			x^ = exact_value_to_quaternion(x^)
			return
		}
	case ExactValue_Complex:
		#partial switch y.kind {
		case ExactValue_Complex:
			return
		case ExactValue_Quaternion:
			x^ = exact_value_to_quaternion(x^)
			return
		}
	case ExactValue_Variant:
		match_exact_values_variant(x, y)
		return
	}
	compiler_error(
		"match_exact_values: How'd you get here? Invalid ExactValueKind %d",
		x.kind,
	)
}
exact_binary_operator_value :: proc(
	op: TokenKind,
	x, y: ExactValue,
) -> ExactValue {
	x, y := x, y
	match_exact_values(&x, &y)

	error: {
		#partial switch x.kind {
		case ExactValue_Invalid:
			return x
		case ExactValue_Bool:
			#partial switch op {
			case Token_CmpAnd:
				return exact_value_bool(x.value_bool && y.value_bool)
			case Token_CmpOr:
				return exact_value_bool(x.value_bool || y.value_bool)
			case Token_And:
				return exact_value_bool(x.value_bool & y.value_bool)
			case Token_Or:
				return exact_value_bool(x.value_bool | y.value_bool)
			case Token_AndNot:
				return exact_value_bool(x.value_bool & !y.value_bool)
			case Token_Xor:
				return exact_value_bool(
					(x.value_bool && !y.value_bool) || (!x.value_bool && y.value_bool),
				)
			case:
				break error
			}
		case ExactValue_Integer:
			a, b := &x.value_integer, &y.value_integer
			c: BigInt
			#partial switch op {
			case Token_Add:
				big_int_add(&c, a, b)
			case Token_Sub:
				big_int_sub(&c, a, b)
			case Token_Mul:
				big_int_mul(&c, a, b)
			case Token_Quo:
				return exact_value_float(
					math.mod(big_int_to_f64(a), big_int_to_f64(b)),
				)
			case Token_QuoEq:
				big_int_quo(&c, a, b) // NOTE(bill): Integer division
			case Token_Mod:
				big_int_rem(&c, a, b)
			case Token_ModMod:
				big_int_mod_mod(&c, a, b)
			case Token_And:
				big_int_and(&c, a, b)
			case Token_Or:
				big_int_or(&c, a, b)
			case Token_Xor:
				big_int_xor(&c, a, b)
			case Token_AndNot:
				big_int_and_not(&c, a, b)
			case Token_Shl:
				big_int_shl(&c, a, b)
			case Token_Shr:
				big_int_shr(&c, a, b)
			case:
				break error
			}
			res := ExactValue {
				kind = ExactValue_Integer,
			}
			res.value_integer = c
			return res
		case ExactValue_Rational:
			// Exact rational arithmetic: a/b (op) c/d, result reduced to lowest terms.
			an, ad := &x.value_rational.a, &x.value_rational.b
			bn, bd := &y.value_rational.a, &y.value_rational.b
			nn, nd, t1, t2: mp_int
			mp_init(&nn); mp_init(&nd); mp_init(&t1); mp_init(&t2)
			defer mp_clear(
				&nn,
			); defer mp_clear(&nd); defer mp_clear(&t1); defer mp_clear(&t2)
			#partial switch op {
			case Token_Add:
				// (an*bd + bn*ad) / (ad*bd)
				big_int_mul(
					&t1,
					an,
					bd,
				); big_int_mul(&t2, bn, ad); big_int_add(&nn, &t1, &t2); big_int_mul(&nd, ad, bd)
			case Token_Sub:
				big_int_mul(&t1, an, bd); big_int_mul(&t2, bn, ad)
				big_int_sub(&nn, &t1, &t2)
				big_int_mul(&nd, ad, bd)
			case Token_Mul:
				big_int_mul(&nn, an, bn); big_int_mul(&nd, ad, bd)
			case Token_Quo:
				// (an/ad) / (bn/bd) = (an*bd) / (ad*bn)
				big_int_mul(&nn, an, bd); big_int_mul(&nd, ad, bn)
			case:
				break error
			}
			return exact_value_rational_arith_result(&nn, &nd)
		case ExactValue_Float:
			a, b := x.value_float, y.value_float
			#partial switch op {
			case Token_Add:
				return exact_value_float(a + b)
			case Token_Sub:
				return exact_value_float(a - b)
			case Token_Mul:
				return exact_value_float(a * b)
			case Token_Quo:
				return exact_value_float(a / b)
			case:
				break error
			}
		case ExactValue_Complex:
			// Exact per-component arithmetic (each component is an Integer/Rational/Float ExactValue).
			y = exact_value_to_complex(y)
			a, b := x.value_complex.real, x.value_complex.imag
			c, d := y.value_complex.real, y.value_complex.imag
			real, imag: ExactValue
			#partial switch op {
			case Token_Add:
				real = EV_ADD(a, c)
				imag = EV_ADD(b, d)
			case Token_Sub:
				real = EV_SUB(a, c)
				imag = EV_SUB(b, d)
			case Token_Mul:
				real = EV_SUB(EV_MUL(a, c), EV_MUL(b, d)) // a*c - b*d
				imag = EV_ADD(EV_MUL(b, c), EV_MUL(a, d)) // b*c + a*d
			case Token_Quo:
				s := EV_ADD(EV_MUL(c, c), EV_MUL(d, d)) // c*c + d*d
				real = EV_QUO(EV_ADD(EV_MUL(a, c), EV_MUL(b, d)), s) // (a*c + b*d)/s
				imag = EV_QUO(EV_SUB(EV_MUL(b, c), EV_MUL(a, d)), s) // (b*c - a*d)/s
			case:
				break error
			}
			return exact_value_complex_ev(real, imag)
		case ExactValue_Quaternion:
			y = exact_value_to_quaternion(y)
			xr, xi, xj, xk :=
				x.value_quaternion.real,
				x.value_quaternion.imag,
				x.value_quaternion.jmag,
				x.value_quaternion.kmag
			yr, yi, yj, yk :=
				y.value_quaternion.real,
				y.value_quaternion.imag,
				y.value_quaternion.jmag,
				y.value_quaternion.kmag
			real, imag, jmag, kmag: ExactValue
			#partial switch op {
			case Token_Add:
				real = EV_ADD(xr, yr); imag = EV_ADD(xi, yi); jmag = EV_ADD(xj, yj)
				kmag = EV_ADD(xk, yk)
			case Token_Sub:
				real = EV_SUB(xr, yr); imag = EV_SUB(xi, yi); jmag = EV_SUB(xj, yj)
				kmag = EV_SUB(xk, yk)
			case Token_Mul:
				// Hamilton product (matches the previous f64 formulas term-for-term).
				imag = EV_SUB(
					EV_ADD(EV_ADD(EV_MUL(xr, yi), EV_MUL(xi, yr)), EV_MUL(xj, yk)),
					EV_MUL(xk, yj),
				)
				jmag = EV_ADD(
					EV_ADD(EV_SUB(EV_MUL(xr, yj), EV_MUL(xi, yk)), EV_MUL(xj, yr)),
					EV_MUL(xk, yi),
				)
				kmag = EV_ADD(
					EV_SUB(EV_ADD(EV_MUL(xr, yk), EV_MUL(xi, yj)), EV_MUL(xj, yi)),
					EV_MUL(xk, yr),
				)
				real = EV_SUB(
					EV_SUB(EV_SUB(EV_MUL(xr, yr), EV_MUL(xi, yi)), EV_MUL(xj, yj)),
					EV_MUL(xk, yk),
				)
			case Token_Quo:
				// q1 / q2 = q1 * conj(q2) / |q2|^2
				nyi, nyj, nyk := EV_NEG(yi), EV_NEG(yj), EV_NEG(yk)
				mag2 := EV_ADD(
					EV_ADD(EV_ADD(EV_MUL(yr, yr), EV_MUL(yi, yi)), EV_MUL(yj, yj)),
					EV_MUL(yk, yk),
				)
				imag = EV_SUB(
					EV_ADD(EV_ADD(EV_MUL(xr, nyi), EV_MUL(xi, yr)), EV_MUL(xj, nyk)),
					EV_MUL(xk, nyj),
				)
				jmag = EV_ADD(
					EV_ADD(EV_SUB(EV_MUL(xr, nyj), EV_MUL(xi, nyk)), EV_MUL(xj, yr)),
					EV_MUL(xk, nyi),
				)
				kmag = EV_ADD(
					EV_SUB(EV_ADD(EV_MUL(xr, nyk), EV_MUL(xi, nyj)), EV_MUL(xj, nyi)),
					EV_MUL(xk, yr),
				)
				real = EV_SUB(
					EV_SUB(EV_SUB(EV_MUL(xr, yr), EV_MUL(xi, nyi)), EV_MUL(xj, nyj)),
					EV_MUL(xk, nyk),
				)
				imag = EV_QUO(imag, mag2)
				jmag = EV_QUO(jmag, mag2)
				kmag = EV_QUO(kmag, mag2)
				real = EV_QUO(real, mag2)
			case:
				break error
			}
			return exact_value_quaternion_ev(real, imag, jmag, kmag)
		case ExactValue_String:
			if op != Token_Add {break error}
			// NOTE(bill): How do you minimize this over allocation?
			sx, sy := x.value_string, y.value_string
			total := len(sx) + len(sy)
			data := make([]u8, total, permanent_allocator())
			copy(data, sx); copy(data[len(sx):], sy)
			return exact_value_string(string(data))
		case ExactValue_String16:
			if op != Token_Add {break error}
			// NOTE(bill): How do you minimize this over allocation?
			sx, sy := x.value_string16, y.value_string16
			len := sx.len + sy.len
			data := make([]u16, len, permanent_allocator())
			copy(data, sx.text[:sx.len]); copy(data[sx.len:], sy.text[:sy.len])
			return exact_value_string16(make_string16(raw_data(data), len))
		}
	}
	// NOTE(bill): MSVC accepts this??? apparently you cannot declare variables immediately after labels...
	return empty_exact_value

	EV_MUL :: proc(
		p, q: ExactValue,
	) -> ExactValue {return exact_binary_operator_value(Token_Mul, p, q)}
	EV_ADD :: proc(
		p, q: ExactValue,
	) -> ExactValue {return exact_binary_operator_value(Token_Add, p, q)}
	EV_SUB :: proc(
		p, q: ExactValue,
	) -> ExactValue {return exact_binary_operator_value(Token_Sub, p, q)}
	EV_QUO :: proc(
		p, q: ExactValue,
	) -> ExactValue {return exact_binary_operator_value(
			Token_Quo,
			exact_value_as_rational_if_integer(p),
			exact_value_as_rational_if_integer(q),
		)}
	EV_NEG :: proc(
		p: ExactValue,
	) -> ExactValue {return exact_unary_operator_value(Token_Sub, p, 0, false)}
}
exact_value_add :: proc(x, y: ExactValue) -> ExactValue {
	return exact_binary_operator_value(Token_Add, x, y)
}
exact_value_sub :: proc(x, y: ExactValue) -> ExactValue {
	return exact_binary_operator_value(Token_Sub, x, y)
}
exact_value_mul :: proc(x, y: ExactValue) -> ExactValue {
	return exact_binary_operator_value(Token_Mul, x, y)
}
exact_value_quo :: proc(x, y: ExactValue) -> ExactValue {
	return exact_binary_operator_value(Token_Quo, x, y)
}
exact_value_shift :: proc(op: TokenKind, x, y: ExactValue) -> ExactValue {
	return exact_binary_operator_value(op, x, y)
}
exact_value_increment_one :: proc(x: ExactValue) -> ExactValue {
	return exact_binary_operator_value(Token_Add, x, exact_value_i64(1))
}
cmp_f64 :: proc(a, b: f64) -> i32 {
	return (i32(1) if a > b else 0) - (i32(1) if a < b else 0)
}
// NOTE(bill): this isn't the same as `compare_exact_values` in that even if the implicit types do not match, the values could e.g. 1 vs 1.0
are_exact_values_identical :: proc(x, y: ExactValue) -> bool {
	x, y := x, y
	if x.kind != y.kind || x.variant_type != y.variant_type {
		return false
	}
	#partial switch x.kind {
	case ExactValue_Invalid:
		return true
	case ExactValue_Integer:
		return big_int_cmp(&x.value_integer, &y.value_integer) == 0
	case ExactValue_Float:
		return transmute(u64)x.value_float == transmute(u64)y.value_float
	case ExactValue_Bool:
		return x.value_bool == y.value_bool
	case ExactValue_String:
		return x.value_string == y.value_string
	case ExactValue_Pointer:
		return x.value_pointer == y.value_pointer
	case ExactValue_Typeid:
		return x.value_typeid == y.value_typeid
	case ExactValue_Compound:
		return x.value_compound == y.value_compound
	case ExactValue_Procedure:
		return x.value_procedure == y.value_procedure
	case ExactValue_AsmTemplate:
		return x.value_asm_template == y.value_asm_template
	case ExactValue_Variant:
		return x.value_variant == y.value_variant
	case ExactValue_Rational:
		return x.value_rational == y.value_rational
	case ExactValue_Complex:
		return x.value_complex == y.value_complex
	case ExactValue_Quaternion:
		return x.value_quaternion == y.value_quaternion
	case ExactValue_String16:
		if x.value_string16.len != y.value_string16.len {return false}
		for i in 0 ..< x.value_string16.len {
			if x.value_string16.text[i] != y.value_string16.text[i] {return false}
		}
		return true
	}
	return false
}
compare_exact_values :: proc(op: TokenKind, x, y: ExactValue) -> bool {
	x, y := x, y
	match_exact_values(&x, &y)
	#partial switch x.kind {
	case ExactValue_Invalid:
		return false
	case ExactValue_Bool:
		#partial switch op {
		case Token_CmpEq:
			return x.value_bool == y.value_bool
		case Token_NotEq:
			return x.value_bool != y.value_bool
		}
	case ExactValue_Integer:
		cmp := big_int_cmp(&x.value_integer, &y.value_integer)
		#partial switch op {
		case Token_CmpEq:
			return cmp == 0
		case Token_NotEq:
			return cmp != 0
		case Token_Lt:
			return cmp < 0
		case Token_LtEq:
			return cmp <= 0
		case Token_Gt:
			return cmp > 0
		case Token_GtEq:
			return cmp >= 0
		}
	case ExactValue_Rational:
		// a/b (op) c/d with b,d > 0  <=>  a*d (op) c*b
		lhs, rhs: mp_int
		mp_init(&lhs); mp_init(&rhs)
		defer mp_clear(&lhs); defer mp_clear(&rhs)
		big_int_mul(&lhs, &x.value_rational.a, &y.value_rational.b)
		big_int_mul(&rhs, &y.value_rational.a, &x.value_rational.b)
		cmp := big_int_cmp(&lhs, &rhs)
		#partial switch op {
		case Token_CmpEq:
			return cmp == 0
		case Token_NotEq:
			return cmp != 0
		case Token_Lt:
			return cmp < 0
		case Token_LtEq:
			return cmp <= 0
		case Token_Gt:
			return cmp > 0
		case Token_GtEq:
			return cmp >= 0
		}
	case ExactValue_Float:
		a, b := x.value_float, y.value_float
		if math.is_nan(a) || math.is_nan(b) {return op == Token_NotEq}
		#partial switch op {
		case Token_CmpEq:
			return cmp_f64(a, b) == 0
		case Token_NotEq:
			return cmp_f64(a, b) != 0
		case Token_Lt:
			return cmp_f64(a, b) < 0
		case Token_LtEq:
			return cmp_f64(a, b) <= 0
		case Token_Gt:
			return cmp_f64(a, b) > 0
		case Token_GtEq:
			return cmp_f64(a, b) >= 0
		}
	case ExactValue_Complex:
		// Compare component-wise using exact comparisons (each component is a numeric ExactValue).
		a, b := x.value_complex^, y.value_complex^
		real_eq := compare_exact_values(Token_CmpEq, a.real, b.real)
		imag_eq := compare_exact_values(Token_CmpEq, a.imag, b.imag)
		#partial switch op {
		case Token_CmpEq:
			return real_eq && imag_eq
		case Token_NotEq:
			return !real_eq || !imag_eq
		}
	case ExactValue_Quaternion:
		a, b := x.value_quaternion^, y.value_quaternion^
		real_eq := compare_exact_values(Token_CmpEq, a.real, b.real)
		imag_eq := compare_exact_values(Token_CmpEq, a.imag, b.imag)
		jmag_eq := compare_exact_values(Token_CmpEq, a.jmag, b.jmag)
		kmag_eq := compare_exact_values(Token_CmpEq, a.kmag, b.kmag)
		#partial switch op {
		case Token_CmpEq:
			return real_eq && imag_eq && jmag_eq && kmag_eq
		case Token_NotEq:
			return !real_eq || !imag_eq || !jmag_eq || !kmag_eq
		}
	case ExactValue_String:
		a, b := x.value_string, y.value_string
		#partial switch op {
		case Token_CmpEq:
			return a == b
		case Token_NotEq:
			return a != b
		case Token_Lt:
			return compare_text(raw_data(a), len(a), raw_data(b), len(b), 1) < 0
		case Token_LtEq:
			return compare_text(raw_data(a), len(a), raw_data(b), len(b), 1) <= 0
		case Token_Gt:
			return compare_text(raw_data(a), len(a), raw_data(b), len(b), 1) > 0
		case Token_GtEq:
			return compare_text(raw_data(a), len(a), raw_data(b), len(b), 1) >= 0
		}
	case ExactValue_String16:
		a, b := x.value_string16, y.value_string16
		#partial switch op {
		case Token_CmpEq:
			return(
				a.len == b.len &&
				(a.len == 0 ||
						mem.compare_ptrs(a.text, b.text, a.len * size_of(u16)) == 0) \
			)
		case Token_NotEq:
			return(
				!(a.len == b.len &&
					(a.len == 0 ||
							mem.compare_ptrs(a.text, b.text, a.len * size_of(u16)) == 0)) \
			)
		case Token_Lt:
			return compare_text(a.text, a.len, b.text, b.len, size_of(u16)) < 0
		case Token_LtEq:
			return compare_text(a.text, a.len, b.text, b.len, size_of(u16)) <= 0
		case Token_Gt:
			return compare_text(a.text, a.len, b.text, b.len, size_of(u16)) > 0
		case Token_GtEq:
			return compare_text(a.text, a.len, b.text, b.len, size_of(u16)) >= 0
		}
	case ExactValue_Pointer:
		#partial switch op {
		case Token_CmpEq:
			return x.value_pointer == y.value_pointer
		case Token_NotEq:
			return x.value_pointer != y.value_pointer
		case Token_Lt:
			return x.value_pointer < y.value_pointer
		case Token_LtEq:
			return x.value_pointer <= y.value_pointer
		case Token_Gt:
			return x.value_pointer > y.value_pointer
		case Token_GtEq:
			return x.value_pointer >= y.value_pointer
		}
		fallthrough
	case ExactValue_Typeid:
		#partial switch op {
		case Token_CmpEq:
			return x.value_typeid == y.value_typeid
		case Token_NotEq:
			return x.value_typeid != y.value_typeid
		}
	case ExactValue_Procedure:
		#partial switch op {
		case Token_CmpEq:
			return x.value_procedure == y.value_procedure
		case Token_NotEq:
			return x.value_procedure != y.value_procedure
		}
	case ExactValue_Compound:
		if op != Token_CmpEq && op != Token_NotEq {return false}
		if x.kind != y.kind {return false}
		return compare_exact_values_compound_lit(op, x, y)
	case ExactValue_Variant:
		if op != Token_CmpEq && op != Token_NotEq {return false}
		if x.kind != y.kind {return op == Token_NotEq}
		return compare_exact_values_variant(op, x, y)
	}
	fmt.panicf("Invalid comparison: %d", x.kind)

	compare_text :: proc(
		a: rawptr,
		alen: int,
		b: rawptr,
		blen, width: int,
	) -> i32 {
		if a == b {return i32(alen - blen)}
		if a == nil {return -1}
		if b == nil {return 1}
		res := i32(mem.compare_ptrs(a, b, min(alen, blen) * width))
		if res == 0 {res = i32(alen - blen)}
		return res
	}
}
write_exact_complex_component_to_string :: proc(
	str: gbString,
	comp: ExactValue,
	string_limit: int,
) -> gbString {
	f := exact_value_to_f64(comp)
	// The float formatter cannot render a magnitude at or beyond 2**63 (it prints 2**63's digits on a
	// loop), and that also catches Inf/NaN since the range test below is false for them. For an exact
	// integer/rational component that large, print its exact form (digits, or `num.0/den`) instead.
	LIMIT :: 9223372036854775808.0 // 2**63
	formatter_safe := (f >= -LIMIT) && (f <= LIMIT)
	if !formatter_safe &&
	   (comp.kind == ExactValue_Integer || comp.kind == ExactValue_Rational) {
		return write_exact_value_to_string(str, comp, string_limit)
	}
	return gb_string_append_fmt(str, "%.17g", f)
}
write_exact_value_to_string :: proc(
	str: gbString,
	v: ExactValue,
	string_limit: int = 36,
) -> gbString {
	str, v, string_limit := str, v, string_limit
	#partial switch v.kind {
	case ExactValue_Invalid:
		return str
	case ExactValue_Bool:
		return gb_string_appendc(str, "true" if v.value_bool else "false")
	case ExactValue_String:
		s := quote_to_ascii(heap_allocator(), v.value_string)
		string_limit = max(string_limit, 36)
		if len(s) <= string_limit {
			str = gb_string_append_length(str, raw_data(s), len(s))
		} else {
			n := string_limit / 5
			str = gb_string_append_length(str, raw_data(s), n)
			str = gb_string_append_fmt(str, "\"..%d chars..\"", len(s) - 2 * n)
			str = gb_string_append_length(str, &raw_data(s)[len(s) - n], n)
		}
		delete(s, heap_allocator())
		return str
	case ExactValue_String16:
		s := quote_to_ascii(heap_allocator(), v.value_string16)
		string_limit = max(string_limit, 36)
		if len(s) <= string_limit {
			str = gb_string_append_length(str, raw_data(s), len(s))
		} else {
			n := string_limit / 5
			str = gb_string_append_length(str, raw_data(s), n)
			str = gb_string_append_fmt(str, "\"..%d chars..\"", len(s) - 2 * n)
			str = gb_string_append_length(str, &raw_data(s)[len(s) - n], n)
		}
		delete(s, heap_allocator())
		return str
	case ExactValue_Integer:
		s := big_int_to_string(heap_allocator(), &v.value_integer)
		str = gb_string_append_length(str, raw_data(s), len(s))
		delete(s, heap_allocator())
		return str
	// NOTE(tf2spi): %.17g is specific enough to canonically serialize f64
	case ExactValue_Float:
		return gb_string_append_fmt(str, "%.17g", v.value_float)
	case ExactValue_Rational:
		// Integer-valued (den == 1, e.g. an overflowing literal like `1.0e400`) prints its exact decimal,
		// so a diagnostic shows the real magnitude rather than an f64 that has rounded to +Inf.
		if mp_cmp_d(&v.value_rational.b, 1) == MP_EQ {
			s := big_int_to_string(heap_allocator(), &v.value_rational.a)
			str = gb_string_append_length(str, raw_data(s), len(s))
			delete(s, heap_allocator())
			return str
		}
		// Non-integer: print the exact fraction as `<num>.0/<den>` (e.g. `1.0/3`). The `.0` on the
		// numerator marks it as a decimal division, so it reads as the float `1.0/3` rather than the
		// integer division `1/3` (which would be 0), and it round-trips as valid Odin source.
		{
			ns := big_int_to_string(heap_allocator(), &v.value_rational.a)
			ds := big_int_to_string(heap_allocator(), &v.value_rational.b)
			str = gb_string_append_length(str, raw_data(ns), len(ns))
			str = gb_string_append_fmt(str, ".0/")
			str = gb_string_append_length(str, raw_data(ds), len(ds))
			delete(ns, heap_allocator())
			delete(ds, heap_allocator())
			return str
		}
	case ExactValue_Complex:
		str = write_exact_complex_component_to_string(
			str,
			v.value_complex.real,
			string_limit,
		)
		str = gb_string_append_fmt(str, "+")
		str = write_exact_complex_component_to_string(
			str,
			v.value_complex.imag,
			string_limit,
		)
		return gb_string_append_fmt(str, "i")
	case ExactValue_Quaternion:
		str = write_exact_complex_component_to_string(
			str,
			v.value_quaternion.real,
			string_limit,
		)
		str = gb_string_append_fmt(str, "+")
		str = write_exact_complex_component_to_string(
			str,
			v.value_quaternion.imag,
			string_limit,
		)
		str = gb_string_append_fmt(str, "i+")
		str = write_exact_complex_component_to_string(
			str,
			v.value_quaternion.jmag,
			string_limit,
		)
		str = gb_string_append_fmt(str, "j+")
		str = write_exact_complex_component_to_string(
			str,
			v.value_quaternion.kmag,
			string_limit,
		)
		return gb_string_append_fmt(str, "k")
	case ExactValue_Pointer:
		return str
	case ExactValue_Compound:
		return write_expr_to_string(str, v.value_compound, 0)
	case ExactValue_Procedure:
		return write_expr_to_string(str, v.value_procedure, 0)
	case ExactValue_Variant:
		return write_expr_to_string(str, v.value_variant, 0)
	}
	return str
}
exact_value_to_string :: proc(
	v: ExactValue,
	string_limit: int = 36,
) -> gbString {
	return write_exact_value_to_string(
		gb_string_make(heap_allocator(), ""),
		v,
		string_limit,
	)
}
