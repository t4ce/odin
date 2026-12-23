#+build !freestanding
package checker

import "core:testing"

@(test)
big_int_decimal_test :: proc(t: ^testing.T) {
	decimal, hexadecimal: BigInt
	defer big_int_dealloc(&decimal)
	defer big_int_dealloc(&hexadecimal)
	ok: bool
	text :: "340282366920938463463374607431768211456"
	big_int_from_string(&decimal, text, &ok)
	testing.expect(t, ok)
	big_int_from_string(&hexadecimal, "0x100000000000000000000000000000000", &ok)
	testing.expect(t, ok)
	testing.expect_value(t, big_int_cmp(&decimal, &hexadecimal), 0)

	s := big_int_to_string(context.allocator, &decimal)
	defer delete(s)
	testing.expect_value(t, s, text)

	big_int_neg(&decimal, &decimal)
	negative := big_int_to_string(context.allocator, &decimal)
	defer delete(negative)
	testing.expect_value(t, negative, "-" + text)

	big_int_from_string(&decimal, "0x_DEAD_BEEF", &ok)
	testing.expect(t, ok)
	hex := big_int_to_string(context.allocator, &decimal, 16)
	defer delete(hex)
	testing.expect_value(t, hex, "deadbeef")

	big_int_from_string(&decimal, "12e+3", &ok)
	testing.expect(t, ok)
	testing.expect_value(t, big_int_to_u64(&decimal), 12000)
	big_int_from_string(&decimal, "12e-3", &ok)
	testing.expect(t, !ok)
	big_int_from_string(&decimal, "0x_", &ok)
	testing.expect(t, !ok)
}

@(test)
big_int_quo_rem_sign_test :: proc(t: ^testing.T) {
	x, y, q, r, m: BigInt
	defer big_int_dealloc(&x)
	defer big_int_dealloc(&y)
	defer big_int_dealloc(&q)
	defer big_int_dealloc(&r)
	defer big_int_dealloc(&m)
	cases := [?]struct {
		x, y, quo, rem, mod_mod: i64,
	} {
		{7, 3, 2, 1, 1},
		{-7, 3, -2, -1, 2},
		{7, -3, -2, 1, -2},
		{-7, -3, 2, -1, -1},
		{-2, 3, 0, -2, 1},
		{-6, -3, 2, 0, 0},
	}
	for c in cases {
		big_int_from_i64(&x, c.x)
		big_int_from_i64(&y, c.y)
		big_int_quo_rem(&x, &y, &q, &r)
		testing.expect_value(t, big_int_to_i64(&q), c.quo)
		testing.expect_value(t, big_int_to_i64(&r), c.rem)
		big_int_mod_mod(&m, &x, &y)
		testing.expect_value(t, big_int_to_i64(&m), c.mod_mod)

		big_int_quo_rem(&x, &y, &y, &x)
		testing.expect_value(t, big_int_to_i64(&y), c.quo)
		testing.expect_value(t, big_int_to_i64(&x), c.rem)

		big_int_from_i64(&x, c.x)
		big_int_from_i64(&y, c.y)
		big_int_mod_mod(&y, &x, &y)
		testing.expect_value(t, big_int_to_i64(&y), c.mod_mod)
	}
}

@(test)
big_int_negative_shift_test :: proc(t: ^testing.T) {
	x, y, z: BigInt
	defer big_int_dealloc(&x)
	defer big_int_dealloc(&y)
	defer big_int_dealloc(&z)
	big_int_from_i64(&x, -7)

	big_int_from_i64(&y, 1)
	big_int_shr(&z, &x, &y)
	testing.expect_value(t, big_int_to_i64(&z), -4)
	big_int_shr(&x, &x, &y)
	testing.expect_value(t, big_int_to_i64(&x), -4)

	big_int_from_i64(&x, -7)
	big_int_from_i64(&y, 63)
	big_int_shr(&y, &x, &y)
	testing.expect_value(t, big_int_to_i64(&y), -1)

	big_int_from_i64(&y, 8)
	big_int_shl_eq(&x, &y)
	testing.expect_value(t, big_int_to_i64(&x), -1792)
	big_int_shr_eq(&x, &y)
	testing.expect_value(t, big_int_to_i64(&x), -7)
}

@(test)
big_int_shared_limbs_test :: proc(t: ^testing.T) {
	x := big_int_make_i64(-7)
	y := big_int_make_i64(3)
	z := x
	defer big_int_dealloc(&x)
	defer big_int_dealloc(&y)
	defer big_int_dealloc(&z)
	big_int_add(&z, &x, &y)
	testing.expect_value(t, big_int_to_i64(&x), -7)
	testing.expect_value(t, big_int_to_i64(&z), -4)
}
