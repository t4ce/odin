package backend

import "../checker"
import "core:sync"
import "../vendored/odin-son/bac"
import "core:fmt"
import math_bits "core:math/bits"
import "core:slice"
import "core:strings"

// Odin/src/llvm_backend_expr.cpp at 709b1cf51.

// 5–101
lb_emit_logical_binary_expr :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	left, right: ^checker.Ast,
	final_type: ^Type,
) -> lbValue {
	rhs := lb_create_block(p, "logical.cmp.rhs")
	done := lb_create_block(p, "logical.cmp.done")

	short_circuit: lbValue
	if op == checker.Token_CmpAnd {
		lb_build_cond(p, left, rhs, done)
		short_circuit = lb_const_int(p, checker.t_llvm_bool, 0)
	} else if op == checker.Token_CmpOr {
		lb_build_cond(p, left, done, rhs)
		short_circuit = lb_const_int(p, checker.t_llvm_bool, 1)
	}

	if !lb_has_enabled_predecessor(rhs) {
		if !lb_has_enabled_predecessor(done) do return {type = final_type}
		lb_start_block(p, done)
		return short_circuit
	}

	if !lb_has_enabled_predecessor(done) {
		lb_start_block(p, rhs)
		if lb_is_expr_untyped_const(right) {
			return emit_untyped_const(p, right, checker.default_type(final_type))
		}
		return lb_build_expr(p, right)
	}

	short_circuit_count := len(done.incoming)
	lb_start_block(p, rhs)
	edge: lbValue
	if lb_is_expr_untyped_const(right) {
		edge = emit_untyped_const(p, right, checker.t_llvm_bool)
	} else {
		edge = lb_build_expr(p, right)
		if p.current != nil && !p.current.terminated {
			edge = lb_emit_conv(p, edge, checker.t_llvm_bool)
		}
	}

	rhs_edge: ^lbEdge
	if p.current != nil && !p.current.terminated {
		assert(edge.type == checker.t_llvm_bool)
		rhs_edge = lb_emit_jump(p, done)
	}
	lb_start_block(p, done)

	// NOTE(bill): this now only uses i1 for the logic to prevent issues with corrupted booleans which are not of value 0 or 1 (e.g. 2)
	// Doing this may produce slightly worse code as a result but it will be correct behaviour
	res := lb_create_phi(p, "", checker.t_llvm_bool)
	for pred in done.incoming[:short_circuit_count] {
		if pred.enabled {
			lb_add_phi_incoming(res, pred, short_circuit)
		}
	}
	if rhs_edge != nil {
		lb_add_phi_incoming(res, rhs_edge, edge)
	}
	return lb_emit_conv(p, res.value, checker.default_type(final_type))

	emit_untyped_const :: proc(
		p: ^lbProcedure,
		expr: ^checker.Ast,
		type: ^Type,
	) -> lbValue {
		assert(checker.is_type_typed(type))
		tv := checker.type_and_value_of_expr(expr)
		return lb_emit_const_value(p, type, tv.value)
	}
}

// 104–283
lb_emit_unary_arith :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	x: lbValue,
	type: ^Type,
) -> lbValue {
	#partial switch op {
	case .Token_Add:
		return x
	case .Token_Not, // Boolean not
	     .Token_Xor, // Bitwise not
	     .Token_Sub: // Number negation
	case .Token_Pointer:
		panic("This should be handled elsewhere")
	}

	if checker.is_type_array_like(x.type) {
		// IMPORTANT TODO(bill): This is very wasteful with regards to stack memory
		tl := checker.base_type(x.type)
		val := lb_address_from_load_or_generate_local(p, x)
		assert(checker.is_type_array_like(type))
		elem_type := checker.base_array_type(type)

		// NOTE(bill): Doesn't need to be zero because it will be initialized in the loops
		res_addr := lb_add_local_generated(p, type, false)
		res := lb_addr_get_ptr(p, res_addr)

		inline_array_arith :=
			checker.type_size_of(type) <= checker.build_context.max_simd_align

		count := i32(checker.get_array_type_count(tl))

		// The LLVM-only array autovectorization is omitted in M2.
		if inline_array_arith {
			// inline
			for i: i32 = 0; i < count; i += 1 {
				ptr := lb_emit_array_epi(p, val, int(i))
				e := lb_addr_load(p, {node = ptr.node, type = elem_type})
				z := lb_emit_unary_arith(p, op, e, elem_type)
				if p.current == nil || p.current.terminated {
					return {}
				}
				dst := lb_emit_array_epi(p, res, int(i))
				lb_addr_store(p, {node = dst.node, type = elem_type}, z)
			}
		} else {
			loop_data := lb_loop_start(p, int(count), checker.t_i32)

			ptr := lb_emit_array_ep(p, val, loop_data.idx)
			e := lb_addr_load(p, {node = ptr.node, type = elem_type})
			z := lb_emit_unary_arith(p, op, e, elem_type)

			if p.current != nil && !p.current.terminated {
				dst := lb_emit_array_ep(p, res, loop_data.idx)
				lb_addr_store(p, {node = dst.node, type = elem_type}, z)
				lb_loop_end(p, loop_data)
			} else {
				lb_start_block(p, loop_data.done)
			}
		}
		return lb_addr_load(p, res_addr)
	}

	if op == .Token_Xor {
		cmp: lbValue
		if checker.is_type_bit_set(x.type) {
			// NOTE: `mask &~ x` rather than `x ~ mask`, so that bits outside of the set are cleared,
			// as they are for a constant `~x`
			ev_mask := checker.exact_bit_set_all_set_mask(x.type)
			mask := lb_emit_const_value(p, x.type, ev_mask)
			res := lb_emit_arith(p, .Token_AndNot, mask, x, x.type)
			return lb_emit_conv(p, res, type)
		} else {
			cmp = lb_emit_bitwise_not(p, x)
		}
		if p.current == nil || p.current.terminated {
			return cmp
		}
		return lb_emit_conv(p, cmp, type)
	}

	if op == .Token_Not {
		cmp := lb_emit_compare_zero(p, .Eq, x)
		cmp.type = checker.t_llvm_bool
		return lb_emit_conv(p, cmp, type)
	}

	if op == .Token_Sub &&
	   checker.is_type_integer(type) &&
	   checker.is_type_different_to_arch_endianness(type) {
		platform_type := checker.integer_endian_type_to_platform_type(type)
		v := lb_emit_byte_swap(p, x, platform_type)

		res := lb_emit_int_neg(p, v)

		return lb_emit_byte_swap(p, res, type)
	}

	if op == .Token_Sub &&
	   checker.is_type_float(type) &&
	   checker.is_type_different_to_arch_endianness(type) {
		platform_type := checker.integer_endian_type_to_platform_type(type)
		v := lb_emit_byte_swap(p, x, platform_type)

		res := lb_emit_float_neg(p, v)

		return lb_emit_byte_swap(p, res, type)
	}

	bt := checker.base_type(type)
	res: lbValue

	#partial switch op {
	case .Token_Not, // Boolean not
	     .Token_Xor:
		// Bitwise not
		res = lb_emit_bitwise_not(p, x)
		res.type = x.type
		return res
	case .Token_Sub:
		// Number negation
		if checker.is_type_integer(x.type) {
			res = lb_emit_int_neg(p, x)
		} else if bt.kind == .Type_Enum &&
		   checker.is_type_integer(bt.Enum.base_type) {
			res = lb_emit_int_neg(p, x)
		} else if checker.is_type_float(x.type) {
			res = lb_emit_float_neg(p, x)
		} else if checker.is_type_complex(x.type) {
			v0 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 0))
			v1 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 1))

			fields := [2]lbValue{v0, v1}
			return lb_build_struct_value(p, x.type, raw_data(fields[:]), len(fields))
		} else if checker.is_type_quaternion(x.type) {
			v0 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 0))
			v1 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 1))
			v2 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 2))
			v3 := lb_emit_float_neg(p, lb_emit_struct_ev(p, x, 3))

			fields := [4]lbValue{v0, v1, v2, v3}
			return lb_build_struct_value(p, x.type, raw_data(fields[:]), len(fields))
		} else if checker.is_type_simd_vector(x.type) {
			elem := checker.base_array_type(x.type)
			if checker.is_type_float(elem) {
				res = lb_emit_float_neg(p, x)
			} else {
				res = lb_emit_int_neg(p, x)
			}
		} else if checker.is_type_matrix(x.type) {
			zero := lb_emit_const_nil(p, type)
			return lb_emit_arith_matrix(p, .Token_Sub, zero, x, type, true)
		} else {
			fmt.panicf(
				"Unhandled type %s",
				strings.to_string(checker.type_to_string(x.type)),
			)
		}
		res.type = x.type
		return res
	}

	return res
}

// 284–305
lb_get_file_feature_flags :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast = nil,
) -> u64 {
	file: ^checker.AstFile

	if expr != nil {
		file = checker.Ast_file(expr)
	}

	if file != nil {
		// it is now set
	} else if p.body != nil && checker.Ast_file(p.body) != nil {
		file = checker.Ast_file(p.body)
	} else if p.type_expr != nil && checker.Ast_file(p.type_expr) != nil {
		file = checker.Ast_file(p.type_expr)
	} else if p.entity != nil && p.entity.file != nil {
		file = p.entity.file
	}

	if file != nil && file.feature_flags_set {
		return file.feature_flags
	}
	return 0
}

// 309–326
lb_check_for_integer_division_by_zero_behaviour :: proc(
	p: ^lbProcedure,
) -> checker.IntegerDivisionByZeroKind {
	flags := lb_get_file_feature_flags(p)

	if (flags & checker.OptInFeatureFlag_IntegerDivisionByZero_Trap) != 0 {
		return checker.IntegerDivisionByZero_Trap
	}
	if (flags & checker.OptInFeatureFlag_IntegerDivisionByZero_Zero) != 0 {
		return checker.IntegerDivisionByZero_Zero
	}
	if (flags & checker.OptInFeatureFlag_IntegerDivisionByZero_Self) != 0 {
		return checker.IntegerDivisionByZero_Self
	}
	if (flags & checker.OptInFeatureFlag_IntegerDivisionByZero_AllBits) != 0 {
		return checker.IntegerDivisionByZero_AllBits
	}

	return checker.build_context.integer_division_by_zero_behaviour
}

// 332–341
// LLVM has srem(min(Integer_Type), -1) as UB and it raises an FP exception on a hardware
// divide, yet `x % -1` is 0 for every x; `x srem 1` is 0 too and cannot trap, so a runtime
// -1 divisor can be swapped for 1. Vectorizable.
lb_srem_safe_divisor :: proc(p: ^lbProcedure, rhs: lbValue) -> lbValue {
	// Explicit SIMD arithmetic is dispatched before this scalar helper.
	assert(!checker.is_type_simd_vector(rhs.type))
	minus_one := lb_emit_int_all_ones(p, rhs.type)
	// build 1 as neg(-1), this folds for both scalars and vectors
	one := lb_emit_int_neg(p, minus_one)
	if all_ones, is_const_int := lb_is_const_int_all_ones(p, rhs); is_const_int {
		return one if all_ones else rhs
	}
	is_minus_one := lb_emit_comp(p, .Token_CmpEq, rhs, minus_one)
	return lb_emit_select(p, is_minus_one, one, rhs)
}

// 348–358
// LLVM has sdiv(min(Integer_Type), -1) as UB and it raises an FP exception on a hardware
// divide, yet Odin integer arithmetic wraps, so the quotient is -x for every x; `x sdiv 1`
// is x and cannot trap, so a runtime -1 divisor is swapped for 1 and the quotient negated.
// Vectorizable.
lb_sdiv_wrapping :: proc(p: ^lbProcedure, lhs, rhs: lbValue) -> lbValue {
	// Explicit SIMD arithmetic is dispatched before this scalar helper.
	assert(!checker.is_type_simd_vector(rhs.type))
	minus_one := lb_emit_int_all_ones(p, rhs.type)
	if all_ones, is_const_int := lb_is_const_int_all_ones(p, rhs); is_const_int {
		if all_ones {
			return lb_emit_int_neg(p, lhs)
		}
		return lb_emit_signed_div_raw(p, lhs, rhs)
	}
	// build 1 as neg(-1), this folds for both scalars and vectors
	one := lb_emit_int_neg(p, minus_one)
	is_minus_one := lb_emit_comp(p, .Token_CmpEq, rhs, minus_one)
	q := lb_emit_signed_div_raw(
		p,
		lhs,
		lb_emit_select(p, is_minus_one, one, rhs),
	)
	return lb_emit_select(p, is_minus_one, lb_emit_int_neg(p, q), q)
}

// 363–413
// implements %% (the remainder/floored mod operator) on signed integers;
// this is branchless and vectorizable, so it also covers vectors
lb_emit_signed_floor_mod :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
) -> lbValue {
	// constants implement this as srem(srem(x, y) + y, y), which is mathematically correct,
	// and works for arbitrary precision integers, but the add can wrap at finite precision

	bitwidth := 8 * checker.type_size_of(lhs.type)
	rhs_bits, rhs_is_const := lb_immediate_integer(p, rhs)
	if rhs_is_const {
		// The immediate may contain bits above the operand's width.
		shift := uint(64 - bitwidth)
		rhs_bits = (rhs_bits << shift) >> shift
	}

	// the Odin spec mandates min(Integer_Type) %% -1 must be 0,
	// a constant rhs = -1 can fold the whole operation, a runtime one is handled by the swap
	if rhs_is_const && rhs_bits == -1 {
		return lb_const_int(p, rhs.type, 0) // the entire %% op folds to 0
	}
	r := lb_emit_integer_divrem_raw(p, .Rem, lhs, lb_srem_safe_divisor(p, rhs))
	// srem truncs to 0, so r needs a +rhs correction when the operands signs differ (and r != 0)
	// so we implement
	// r = lhs % rhs
	// if (r != 0 && sign(lhs) != sign(rhs))
	// 	 return r + rhs
	// else return r

	// the sign of a const rhs is compile time known, which simplifies the correction to a mask
	zero := lb_const_int(p, lhs.type, 0)
	if rhs_is_const {
		// both operands are constant, so this folds
		// always true in current LLVM, only here for future proofing
		negative_rhs := rhs_bits < 0
		// r has the sign of lhs (trunc mod), we use it here instead of lhs,
		// cause the r = 0 case works out cleanly (-> mask = 0);
		// correction only for (neg rhs and pos r) OR (pos rhs and neg r),
		// so this is why we need to neg(r) for negative rhs;
		// build mask by right extending the sign bit s >> bitwidth-1 (arithmetic shift)
		// then r = r + (rhs & mask)
		s := lb_emit_binop(p, .Sub, zero, r) if negative_rhs else r
		bits_to_shift := lb_const_int(p, lhs.type, bitwidth - 1)
		mask := lb_emit_binop(p, .Shr, s, bits_to_shift)
		correction := lb_emit_binop(p, .And, rhs, mask)
		return lb_emit_binop(p, .Add, r, correction)
	}

	// this can only ever wrap when r and rhs have the same sign (cause |r| < |rhs|),
	// and in that case the value is discarded in the select below (so no UB)
	corrected := lb_emit_binop(p, .Add, r, rhs)

	// lhs^rhs is negative for differing signs and >=0 for equal signs
	xored := lb_emit_binop(p, .Xor, lhs, rhs)
	different_signs := lb_emit_compare(p, .Lt, xored, zero)
	r_is_non_zero := lb_emit_compare(p, .Ne, r, zero)
	cond := lb_emit_binop(p, .And, different_signs, r_is_non_zero)
	return lb_emit_select(p, cond, corrected, r)
}

// A 16 byte integer array is one SSE2 operation. Both operands are read
// before the result is written, and the loads tolerate any alignment.
lb_emit_arith_array_v128 :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	x, y: lbValue,
	type: ^Type,
) -> (
	lbValue,
	bool,
) {
	@(static, rodata)
	ops := #partial [checker.TokenKind]bac.Bin_Op {
		.Token_Add = .Add,
		.Token_Sub = .Sub,
		.Token_And = .And,
		.Token_Or  = .Or,
		.Token_Xor = .Xor,
	}
	t := checker.base_type(type)
	if ops[op] == {} || t.kind != .Type_Array || checker.type_size_of(t) != 16 {
		return {}, false
	}
	elem := checker.core_type(t.Array.elem)
	if !checker.is_type_integer(elem) || checker.is_type_different_to_arch_endianness(elem) {
		return {}, false
	}
	lane: bac.Lane_Type
	switch checker.type_size_of(elem) {
	case 1:
		lane = .I8
	case 2:
		lane = .I16
	case 4:
		lane = .I32
	case 8:
		lane = .I64
	case:
		return {}, false
	}
	if p.current == nil || p.current.terminated do return {}, false

	left := lb_load_simd_v128(p, {node = x.node, type = type, is_address = true})
	right := lb_load_simd_v128(
		p,
		{node = y.node, type = type, is_address = true},
		distinct_storage = op == .Token_Sub || op == .Token_Xor,
	)
	value := lb_retain(
		p,
		bac.add_bin_op(&p.ir, "array.simd", ops[op], .V128, left, right, lane = lane),
	)
	slot := lb_add_local_generated_temp(p, type, 16)
	b := lb_current_block(p)
	b.mem = lb_retain(p, bac.add_store(&p.ir, "array.simd", b.ctrl, b.mem, slot.node, value))
	return {node = slot.node, type = type, is_address = true}, true
}

// 689–758
lb_emit_arith_array :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	assert(
		checker.is_type_array_like(lhs.type) ||
		checker.is_type_array_like(rhs.type),
	)

	lhs := lb_emit_conv(p, lhs, type)
	rhs := lb_emit_conv(p, rhs, type)

	assert(checker.is_type_array_like(type))
	elem_type := checker.base_array_type(type)

	count := checker.get_array_type_count(type)

	// NOTE(bill, 2021-06-12): Try to do a direct operation as a vector, if possible
	// M2 uses the scalar loop for ordinary arrays.
	assert(lhs.is_address && rhs.is_address)
	// The value's backing storage may differ from the original lvalue.
	x := lb_addr_get_ptr(p, {node = lhs.node, type = lhs.type})
	y := lb_addr_get_ptr(p, {node = rhs.node, type = rhs.type})

	if value, ok := lb_emit_arith_array_v128(p, op, x, y, type); ok do return value

	res := lb_add_local_generated(p, type, false)
	dst := lb_addr_get_ptr(p, res)

	loop_data := lb_loop_start(p, int(count), checker.t_i32)

	a_ptr := lb_emit_array_ep(p, x, loop_data.idx)
	b_ptr := lb_emit_array_ep(p, y, loop_data.idx)
	dst_ptr := lb_emit_array_ep(p, dst, loop_data.idx)

	a := lb_emit_load_ptr(p, a_ptr)
	b := lb_emit_load_ptr(p, b_ptr)
	c := lb_emit_arith(p, op, a, b, elem_type)
	if p.current != nil && !p.current.terminated {
		lb_addr_store(p, {node = dst_ptr.node, type = elem_type}, c)
		lb_loop_end(p, loop_data)
	} else {
		lb_start_block(p, loop_data.done)
	}

	return lb_addr_load(p, res)
}

// 875–959
lb_emit_matrix_transpose :: proc(
	p: ^lbProcedure,
	m: lbValue,
	type: ^Type,
) -> lbValue {
	m := m
	mt := checker.base_type(m.type)
	rt := checker.base_type(type)
	if mt.kind == .Type_Array {
		if checker.type_math_rank(mt) != 2 {
			// no-op
			m.type = type
			return m
		}

		res := lb_add_local_generated(p, type, false)
		dst := lb_addr_get_ptr(p, res)
		for j in 0 ..< int(rt.Array.count) {
			dst_col := lb_emit_array_epi(p, dst, j)
			for i in 0 ..< int(mt.Array.count) {
				dst_row := lb_emit_array_epi(p, dst_col, i)
				src_col := lb_emit_struct_ev(p, m, i32(i))
				src_row := lb_emit_struct_ev(p, src_col, i32(j))
				lb_addr_store(
					p,
					{node = dst_row.node, type = checker.type_deref(dst_row.type)},
					src_row,
				)
			}
		}
		return lb_addr_load(p, res)
	}

	assert(mt.kind == .Type_Matrix)
	if rt.kind == .Type_Matrix {
		assert(
			rt.Matrix.row_count == mt.Matrix.column_count &&
			rt.Matrix.column_count == mt.Matrix.row_count,
		)
		if rt.Matrix.is_row_major != mt.Matrix.is_row_major {
			// Transposing and switching the major dimension preserves storage order.
			m.type = type
			return m
		}
	}

	res := lb_add_local_generated(p, type, true)
	dst := lb_addr_get_ptr(p, res)
	for j in 0 ..< int(mt.Matrix.column_count) {
		for i in 0 ..< int(mt.Matrix.row_count) {
			src := lb_emit_matrix_ev(p, m, i, j)
			slot := lb_emit_matrix_epi(p, dst, j, i)
			lb_addr_store(
				p,
				{node = slot.node, type = checker.type_deref(slot.type)},
				src,
			)
		}
	}
	return lb_addr_load(p, res)
}

// 982–1000
lb_emit_matrix_flatten :: proc(
	p: ^lbProcedure,
	m: lbValue,
	type: ^Type,
) -> lbValue {
	m := m
	if checker.is_type_array(m.type) {
		// no-op
		m.type = type
		return m
	}
	mt := checker.base_type(m.type)
	assert(mt.kind == .Type_Matrix)

	res := lb_add_local_generated(p, type, true)
	assert(checker.type_size_of(type) == checker.type_size_of(m.type))

	m_ptr := lb_address_from_load_or_generate_local(p, m)
	n := lb_const_int(p, checker.t_int, checker.type_size_of(type))
	lb_mem_copy_non_overlapping(p, lb_addr_get_ptr(p, res), m_ptr, n)
	return lb_addr_load(p, res)
}

// 1003–1032
lb_emit_outer_product :: proc(
	p: ^lbProcedure,
	a, b: lbValue,
	type: ^Type,
) -> lbValue {
	at := checker.base_type(a.type)
	bt := checker.base_type(b.type)
	assert(at.kind == .Type_Array && bt.kind == .Type_Array)
	elem := at.Array.elem
	assert(checker.are_types_identical(elem, bt.Array.elem))

	res := lb_add_local_generated(p, type, true)
	dst := lb_addr_get_ptr(p, res)
	for j in 0 ..< int(bt.Array.count) {
		for i in 0 ..< int(at.Array.count) {
			x := lb_emit_struct_ev(p, a, i32(i))
			y := lb_emit_struct_ev(p, b, i32(j))
			value := lb_emit_arith(p, .Token_Mul, x, y, elem)
			if p.current == nil || p.current.terminated do return {type = type}
			slot := lb_emit_matrix_epi(p, dst, i, j)
			lb_addr_store(
				p,
				{node = slot.node, type = checker.type_deref(slot.type)},
				value,
			)
		}
	}
	return lb_addr_load(p, res)
}

// 1034–1275
lb_emit_matrix_mul :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	xt := checker.base_type(lhs.type)
	yt := checker.base_type(rhs.type)
	assert(xt.kind == .Type_Matrix && yt.kind == .Type_Matrix)
	assert(xt.Matrix.column_count == yt.Matrix.row_count)
	elem := xt.Matrix.elem
	assert(checker.are_types_identical(elem, yt.Matrix.elem))
	assert(xt.Matrix.is_row_major == yt.Matrix.is_row_major)

	res := lb_add_local_generated(p, type, false)
	dst := lb_addr_get_ptr(p, res)
	zero := lb_emit_const_nil(p, elem)
	rows, columns := int(xt.Matrix.row_count), int(yt.Matrix.column_count)
	major_count, minor_count := columns, rows
	if xt.Matrix.is_row_major do major_count, minor_count = rows, columns
	for major in 0 ..< major_count {
		for minor in 0 ..< minor_count {
			i, j := minor, major
			if xt.Matrix.is_row_major do i, j = major, minor

			sum := zero
			for k in 0 ..< int(xt.Matrix.column_count) {
				a := lb_emit_matrix_ev(p, lhs, i, k)
				b := lb_emit_matrix_ev(p, rhs, k, j)
				sum = lb_emit_mul_add(p, a, b, sum, elem)
				if p.current == nil || p.current.terminated do return {type = type}
			}
			slot := lb_emit_matrix_epi(p, dst, i, j)
			lb_addr_store(
				p,
				{node = slot.node, type = checker.type_deref(slot.type)},
				sum,
			)
		}
	}
	return lb_addr_load(p, res)
}

// 1277–1353
lb_emit_matrix_mul_vector :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	mt := checker.base_type(lhs.type)
	assert(mt.kind == .Type_Matrix && checker.is_type_array_like(rhs.type))
	elem := mt.Matrix.elem
	assert(checker.are_types_identical(elem, checker.base_array_type(rhs.type)))
	assert(mt.Matrix.column_count == checker.get_array_type_count(rhs.type))

	res := lb_add_local_generated(p, type, true)
	dst := lb_addr_get_ptr(p, res)
	zero := lb_emit_const_nil(p, elem)
	for i in 0 ..< int(mt.Matrix.row_count) {
		sum := zero
		for j in 0 ..< int(mt.Matrix.column_count) {
			a := lb_emit_matrix_ev(p, lhs, i, j)
			b := lb_emit_array_ev(p, rhs, j)
			sum = lb_emit_mul_add(p, a, b, sum, elem)
			if p.current == nil || p.current.terminated do return {type = type}
		}
		slot := lb_emit_matrix_epi(p, dst, i, 0)
		lb_addr_store(
			p,
			{node = slot.node, type = checker.type_deref(slot.type)},
			sum,
		)
	}
	return lb_addr_load(p, res)
}

// 1355–1425
lb_emit_vector_mul_matrix :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	mt := checker.base_type(rhs.type)
	assert(mt.kind == .Type_Matrix && checker.is_type_array_like(lhs.type))
	elem := mt.Matrix.elem
	assert(checker.are_types_identical(elem, checker.base_array_type(lhs.type)))
	assert(mt.Matrix.row_count == checker.get_array_type_count(lhs.type))

	res := lb_add_local_generated(p, type, true)
	dst := lb_addr_get_ptr(p, res)
	zero := lb_emit_const_nil(p, elem)
	for j in 0 ..< int(mt.Matrix.column_count) {
		sum := zero
		for i in 0 ..< int(mt.Matrix.row_count) {
			a := lb_emit_array_ev(p, lhs, i)
			b := lb_emit_matrix_ev(p, rhs, i, j)
			sum = lb_emit_mul_add(p, a, b, sum, elem)
			if p.current == nil || p.current.terminated do return {type = type}
		}
		slot := lb_emit_matrix_epi(p, dst, 0, j)
		lb_addr_store(
			p,
			{node = slot.node, type = checker.type_deref(slot.type)},
			sum,
		)
	}
	return lb_addr_load(p, res)
}

// 1430–1505
lb_emit_arith_matrix :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
	type: ^Type,
	component_wise: bool,
) -> lbValue {
	if p.current == nil || p.current.terminated do return {type = type}
	lhs, rhs := lhs, rhs
	x_matrix := checker.is_type_matrix(lhs.type)
	y_matrix := checker.is_type_matrix(rhs.type)
	assert(x_matrix || y_matrix)
	if checker.is_type_simd_vector(lhs.type) ||
	   checker.is_type_simd_vector(rhs.type) {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			type,
			"matrix arithmetic with a SIMD vector",
		)
	}

	// NOTE: Only an array of the matrix's element type is a vector. Any other array is array programming. (See #6302)
	mt := checker.base_type(lhs.type if x_matrix else rhs.type)
	elem := mt.Matrix.elem
	x_array := checker.is_type_array_like(lhs.type)
	y_array := checker.is_type_array_like(rhs.type)
	if x_array &&
	   !checker.are_types_identical(checker.base_array_type(lhs.type), elem) {
		return lb_emit_arith_array(p, op, lhs, rhs, type)
	}
	if y_array &&
	   !checker.are_types_identical(checker.base_array_type(rhs.type), elem) {
		return lb_emit_arith_array(p, op, lhs, rhs, type)
	}

	scale := op == .Token_Mul && !component_wise && !x_matrix && !x_array
	if op == .Token_Mul && !component_wise {
		if x_matrix && y_matrix do return lb_emit_matrix_mul(p, lhs, rhs, type)
		if x_matrix && y_array do return lb_emit_matrix_mul_vector(p, lhs, rhs, type)
		if x_array do return lb_emit_vector_mul_matrix(p, lhs, rhs, type)

		assert(scale && checker.base_type(lhs.type).kind == .Type_Basic)
		lhs = lb_emit_conv(p, lhs, elem)
	} else {
		if x_matrix {
			rhs = lb_emit_conv(p, rhs, lhs.type)
		} else {
			lhs = lb_emit_conv(p, lhs, rhs.type)
		}
		assert(
			checker.are_types_identical(
				checker.base_type(lhs.type),
				checker.base_type(rhs.type),
			),
		)
	}
	if p.current == nil || p.current.terminated do return {type = type}

	count := checker.matrix_type_total_internal_elems(mt)
	if checker.token_is_comparison(op) {
		array_type := checker.alloc_type_array(elem, count)
		assert(lhs.is_address && rhs.is_address)
		assert(checker.type_size_of(array_type) == checker.type_size_of(mt))
		lhs.type, rhs.type = array_type, array_type
		result := lb_emit_comp(p, op, lhs, rhs)
		if p.current == nil || p.current.terminated do return {type = type}
		return lb_emit_conv(p, result, type)
	}

	// The arithmetic is element-wise; allocate it with the result type's alignment.
	assert(checker.type_size_of(type) == checker.type_size_of(mt))
	res := lb_add_local_generated(p, type, false)
	dst := lb_addr_get_ptr(p, res)
	loop := lb_loop_start(p, int(count), checker.t_int)
	x := lhs
	if !scale {
		assert(lhs.is_address)
		ptr := lb_addr_get_ptr(p, {node = lhs.node, type = lhs.type})
		x = lb_emit_load_ptr(p, lb_emit_array_ep(p, ptr, loop.idx))
	}
	assert(rhs.is_address)
	ptr := lb_addr_get_ptr(p, {node = rhs.node, type = rhs.type})
	y := lb_emit_load_ptr(p, lb_emit_array_ep(p, ptr, loop.idx))
	result := lb_emit_arith(p, op, x, y, elem)
	if p.current != nil && !p.current.terminated {
		slot := lb_emit_array_ep(p, dst, loop.idx)
		lb_addr_store(p, {node = slot.node, type = elem}, result)
		lb_loop_end(p, loop)
	} else {
		lb_start_block(p, loop.done)
	}
	return lb_addr_load(p, res)
}

// 1507–1608
lb_integer_division :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	is_signed: bool,
) -> lbValue {
	type := rhs.type
	assert(lhs.type == type)

	zero := lb_const_int(p, type, 0)
	all_bits := lb_const_int(p, type, -1)
	behaviour := lb_check_for_integer_division_by_zero_behaviour(p)

	rhs_bits, is_constant := lb_immediate_integer(p, rhs)
	if is_constant {
		size := checker.type_size_of(type)
		v := u64(rhs_bits) & (max(u64) >> uint(64 - 8 * size))
		if v == 0 {
			switch behaviour {
			case .IntegerDivisionByZero_Trap:
			case .IntegerDivisionByZero_Self:
				return lhs
			case .IntegerDivisionByZero_Zero:
				return zero
			case .IntegerDivisionByZero_AllBits:
				return all_bits
			}
		} else {
			if !is_signed && size <= 8 {
				if v == 1 {
					return lhs
				} else if checker.is_power_of_two_u64(v) {
					n := math_bits.trailing_zeros(v)
					bits := lb_const_int(p, type, i64(n))
					return lb_emit_binop(p, .U_Shr, lhs, bits)
				}
			}

			return do_div(p, lhs, rhs, is_signed)
		}
	}

	incoming_values: [2]lbValue
	incoming_edges: [2]^lbEdge

	safe_block := lb_create_block(p, "div.safe")
	edge_case_block := lb_create_block(p, "div.edge")
	done_block := lb_create_block(p, "div.done")

	dem_check := lb_emit_compare(p, .Ne, rhs, zero)
	branch := lb_emit_if(p, dem_check, safe_block, edge_case_block)
	if is_constant do lb_keep_if_arm(branch, false)

	lb_start_block(p, safe_block)
	// bac's integer division nodes have no control input and may be hoisted.
	safe_rhs := lb_const_int(p, type, 1)
	if !is_constant do safe_rhs = lb_emit_select(p, dem_check, rhs, safe_rhs)
	incoming_values[0] = do_div(p, lhs, safe_rhs, is_signed)
	incoming_edges[0] = lb_emit_jump(p, done_block)

	lb_start_block(p, edge_case_block)

	switch behaviour {
	case .IntegerDivisionByZero_Trap:
		lb_emit_unreachable(p)
	case .IntegerDivisionByZero_Zero:
		incoming_values[1] = zero
	case .IntegerDivisionByZero_Self:
		incoming_values[1] = lhs
	case .IntegerDivisionByZero_AllBits:
		incoming_values[1] = all_bits
	}
	res: lbValue

	incoming_edges[1] = lb_emit_jump(p, done_block)
	lb_start_block(p, done_block)

	switch behaviour {
	case .IntegerDivisionByZero_Trap:
		assert(incoming_edges[1] == nil)
		res = incoming_values[0]
	case .IntegerDivisionByZero_Self,
	     .IntegerDivisionByZero_Zero,
	     .IntegerDivisionByZero_AllBits:
		phi := lb_create_phi(p, "div.result", type)

		assert(len(done_block.incoming) >= 2)
		assert(incoming_edges[0].from == safe_block)
		assert(incoming_edges[1].from == edge_case_block)

		for edge, i in incoming_edges {
			lb_add_phi_incoming(phi, edge, incoming_values[i])
		}
		res = phi.value
	}

	return res

	do_div :: proc(
		p: ^lbProcedure,
		lhs, rhs: lbValue,
		is_signed: bool,
	) -> lbValue {
		if is_signed {
			return lb_sdiv_wrapping(p, lhs, rhs)
		}
		return lb_emit_integer_divrem_raw(p, .U_Div, lhs, rhs)
	}
}

// 1613–1653
// Fixed-point mul and div at twice the width, rather than LLVM's [su]{mul,div}.fix: those can't
// lower a 128-bit division, give wrong saturated results on i386, and leave rounding and overflow
// unspecified. Here every result rounds down and wraps, or clamps for the saturating forms.
lb_fixed_point_wide :: proc(
	p: ^lbProcedure,
	lhs, rhs, scale: lbValue,
	is_signed, is_sat, is_div: bool,
) -> lbValue {
	type := lhs.type
	assert(rhs.type == type)
	width := 8 * checker.type_size_of(type)
	if width > 64 {
		return lb_emit_unsupported_value(
			p,
			.Builtin,
			{},
			type,
			"128-bit fixed-point requires a 256-bit intermediate",
		)
	}
	amount, constant := lb_immediate_integer(p, scale)
	assert(constant && amount >= 0 && amount <= width - i64(is_signed))
	wide := checker.t_i64 if is_signed else checker.t_u64
	if width == 64 do wide = checker.t_i128 if is_signed else checker.t_u128

	x := lb_emit_conv(p, lhs, wide)
	y := lb_emit_conv(p, rhs, wide)
	shift := lb_const_int(p, checker.t_u64, amount)
	q: lbValue
	if !is_div {
		product := lb_emit_arith(p, .Token_Mul, x, y, wide)
		q = lb_emit_arith(p, .Token_Shr, product, shift, wide)
	} else {
		numerator := lb_emit_arith(p, .Token_Shl, x, shift, wide)
		q = lb_emit_arith(p, .Token_Quo, numerator, y, wide)
		if is_signed {
			remainder := lb_emit_arith(p, .Token_Mod, numerator, y, wide)
			sign := lb_emit_arith(p, .Token_Xor, remainder, y, wide)
			zero := lb_emit_conv(p, lb_const_int(p, type, 0), wide)
			negative := lb_emit_comp(p, .Token_Lt, sign, zero)
			nonzero := lb_emit_compare_zero(p, .Ne, remainder)
			down := lb_emit_binop(
				p,
				.And,
				lb_emit_conv(p, negative, nonzero.type),
				nonzero,
			)
			q = lb_emit_arith(p, .Token_Sub, q, lb_emit_conv(p, down, wide), wide)
		}
	}

	if is_sat {
		max_bits := max(u64) >> uint(64 - width + i64(is_signed))
		hi := lb_emit_conv(p, lb_const_int(p, type, i64(max_bits)), wide)
		q = lb_scalar_select(p, lb_emit_comp(p, .Token_Gt, q, hi), hi, q)
		if is_signed {
			lo := lb_emit_conv(p, lb_const_int(p, type, ~i64(max_bits)), wide)
			q = lb_scalar_select(p, lb_emit_comp(p, .Token_Lt, q, lo), lo, q)
		}
	}
	return lb_emit_conv(p, q, type)
}

// 1655–1738
lb_integer_division_fixed_point_intrinsics :: proc(
	p: ^lbProcedure,
	lhs, rhs, scale: lbValue,
	platform_type: ^Type,
	is_sat: bool,
) -> lbValue {
	assert(lhs.type == rhs.type)
	if checker.type_size_of(lhs.type) > 8 {
		return lb_emit_unsupported_value(
			p,
			.Builtin,
			{},
			lhs.type,
			"128-bit fixed-point requires a 256-bit intermediate",
		)
	}
	nonzero := lb_emit_compare_zero(p, .Ne, rhs)
	behaviour := lb_check_for_integer_division_by_zero_behaviour(p)
	if behaviour == .IntegerDivisionByZero_Trap {
		safe := lb_create_block(p, "fixed.div.safe")
		trap := lb_create_block(p, "fixed.div.trap")
		lb_emit_if(p, nonzero, safe, trap)
		lb_start_block(p, trap)
		lb_emit_unreachable(p)
		lb_start_block(p, safe)
	}
	divisor := lb_scalar_select(p, nonzero, rhs, lb_const_int(p, rhs.type, 1))
	result := lb_fixed_point_wide(
		p,
		lhs,
		divisor,
		scale,
		!checker.is_type_unsigned(platform_type),
		is_sat,
		true,
	)
	fallback: lbValue
	switch behaviour {
	case .IntegerDivisionByZero_Trap:
		return result
	case .IntegerDivisionByZero_Self:
		fallback = lhs
	case .IntegerDivisionByZero_Zero:
		fallback = lb_const_int(p, rhs.type, 0)
	case .IntegerDivisionByZero_AllBits:
		fallback = lb_emit_int_all_ones(p, rhs.type)
	}
	return lb_scalar_select(p, nonzero, result, fallback)
}

// 1741–1847
lb_integer_modulo :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	is_unsigned, is_floored: bool,
) -> lbValue {
	type := rhs.type
	assert(lhs.type == type)

	zero := lb_const_int(p, type, 0)
	behaviour := lb_check_for_integer_division_by_zero_behaviour(p)

	rhs_bits, is_constant := lb_immediate_integer(p, rhs)
	if is_constant {
		size := checker.type_size_of(type)
		v := u64(rhs_bits) & (max(u64) >> uint(64 - 8 * size))
		if v == 0 {
			switch behaviour {
			case .IntegerDivisionByZero_Trap:
			case .IntegerDivisionByZero_Self:
				return zero
			case .IntegerDivisionByZero_Zero, .IntegerDivisionByZero_AllBits:
				return lhs
			}
		} else {
			return do_op(p, lhs, rhs, is_unsigned, is_floored)
		}
	}

	incoming_values: [2]lbValue
	incoming_edges: [2]^lbEdge

	safe_block := lb_create_block(p, "mod.safe")
	edge_case_block := lb_create_block(p, "mod.edge")
	done_block := lb_create_block(p, "mod.done")

	dem_check := lb_emit_compare(p, .Ne, rhs, zero)
	branch := lb_emit_if(p, dem_check, safe_block, edge_case_block)
	if is_constant do lb_keep_if_arm(branch, false)

	lb_start_block(p, safe_block)
	// bac's integer remainder nodes have no control input and may be hoisted.
	safe_rhs := lb_const_int(p, type, 1)
	if !is_constant do safe_rhs = lb_emit_select(p, dem_check, rhs, safe_rhs)
	incoming_values[0] = do_op(p, lhs, safe_rhs, is_unsigned, is_floored)
	incoming_edges[0] = lb_emit_jump(p, done_block)

	lb_start_block(p, edge_case_block)

	/*
		NOTE(bill): @integer division by zero rules

		truncated: r = a - b*trunc(a/b)
		floored:   r = a - b*floor(a/b)

		If and only if (⟺) a/0 == 0, then (a%0 == a) or (a%%0 == a)
		If and only if (⟺) a/0 == a, then (a%0 == 0) or (a%%0 == 0)
	*/

	switch behaviour {
	case .IntegerDivisionByZero_Trap:
		lb_emit_unreachable(p)
	case .IntegerDivisionByZero_Zero, .IntegerDivisionByZero_AllBits:
		incoming_values[1] = lhs
	case .IntegerDivisionByZero_Self:
		incoming_values[1] = zero
	}

	incoming_edges[1] = lb_emit_jump(p, done_block)
	lb_start_block(p, done_block)

	res := incoming_values[0]

	switch behaviour {
	case .IntegerDivisionByZero_Trap:
		assert(incoming_edges[1] == nil)
		res = incoming_values[0]
	case .IntegerDivisionByZero_Self,
	     .IntegerDivisionByZero_Zero,
	     .IntegerDivisionByZero_AllBits:
		phi := lb_create_phi(p, "mod.result", type)

		assert(len(done_block.incoming) >= 2)
		assert(incoming_edges[0].from == safe_block)
		assert(incoming_edges[1].from == edge_case_block)

		for edge, i in incoming_edges {
			lb_add_phi_incoming(phi, edge, incoming_values[i])
		}
		res = phi.value
	}

	return res

	do_op :: proc(
		p: ^lbProcedure,
		lhs, rhs: lbValue,
		is_unsigned, is_floored: bool,
	) -> lbValue {
		if is_floored { 	// %%
			if is_unsigned {
				return lb_emit_integer_divrem_raw(p, .U_Rem, lhs, rhs)
			} else {
				return lb_emit_signed_floor_mod(p, lhs, rhs)
			}
		} else { 	// %
			if is_unsigned {
				return lb_emit_integer_divrem_raw(p, .U_Rem, lhs, rhs)
			} else {
				// min(Integer_Type) % -1 is 0, matching the constant folder, and must not trap
				return lb_emit_integer_divrem_raw(
					p,
					.Rem,
					lhs,
					lb_srem_safe_divisor(p, rhs),
				)
			}
		}
	}
}

// 1850–2154
lb_emit_arith :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	op := op
	lhs, rhs := lhs, rhs
	if checker.is_type_array_like(lhs.type) ||
	   checker.is_type_array_like(rhs.type) {
		return lb_emit_arith_array(p, op, lhs, rhs, type)
	} else if checker.is_type_matrix(lhs.type) ||
	   checker.is_type_matrix(rhs.type) {
		return lb_emit_arith_matrix(p, op, lhs, rhs, type, false)
	} else if checker.is_type_complex(type) {
		lhs = lb_emit_conv(p, lhs, type)
		rhs = lb_emit_conv(p, rhs, type)

		ft := checker.base_complex_elem_type(type)

		if op == .Token_Quo {
			args := [2]lbValue{lhs, rhs}
			switch checker.type_size_of(ft) {
			case 2:
				return lb_emit_runtime_call(p, "quo_complex32", args[:])
			case 4:
				return lb_emit_runtime_call(p, "quo_complex64", args[:])
			case 8:
				return lb_emit_runtime_call(p, "quo_complex128", args[:])
			case:
				panic("Unknown float type")
			}
		}

		a := lb_emit_struct_ev(p, lhs, 0)
		b := lb_emit_struct_ev(p, lhs, 1)
		c := lb_emit_struct_ev(p, rhs, 0)
		d := lb_emit_struct_ev(p, rhs, 1)

		real, imag: lbValue

		#partial switch op {
		case .Token_Add, .Token_Sub:
			if checker.type_size_of(ft) == 2 {
				a = lb_emit_conv(p, a, checker.t_f32)
				b = lb_emit_conv(p, b, checker.t_f32)
				c = lb_emit_conv(p, c, checker.t_f32)
				d = lb_emit_conv(p, d, checker.t_f32)
				real = lb_emit_arith(p, op, a, c, checker.t_f32)
				imag = lb_emit_arith(p, op, b, d, checker.t_f32)

				real = lb_emit_conv(p, real, ft)
				imag = lb_emit_conv(p, imag, ft)
			} else {
				real = lb_emit_arith(p, op, a, c, ft)
				imag = lb_emit_arith(p, op, b, d, ft)
			}
		case .Token_Mul:
			x := lb_emit_arith(p, .Token_Mul, a, c, ft)
			y := lb_emit_arith(p, .Token_Mul, b, d, ft)
			real = lb_emit_arith(p, .Token_Sub, x, y, ft)
			z := lb_emit_arith(p, .Token_Mul, b, c, ft)
			w := lb_emit_arith(p, .Token_Mul, a, d, ft)
			imag = lb_emit_arith(p, .Token_Add, z, w, ft)
		}

		fields := [2]lbValue{real, imag}
		return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
	} else if checker.is_type_quaternion(type) {
		lhs = lb_emit_conv(p, lhs, type)
		rhs = lb_emit_conv(p, rhs, type)

		ft := checker.base_complex_elem_type(type)

		if op == .Token_Add || op == .Token_Sub {
			immediate_type := ft
			if checker.type_size_of(ft) == 2 {
				immediate_type = checker.t_f32
			}

			x0 := lb_emit_struct_ev(p, lhs, 0)
			x1 := lb_emit_struct_ev(p, lhs, 1)
			x2 := lb_emit_struct_ev(p, lhs, 2)
			x3 := lb_emit_struct_ev(p, lhs, 3)

			y0 := lb_emit_struct_ev(p, rhs, 0)
			y1 := lb_emit_struct_ev(p, rhs, 1)
			y2 := lb_emit_struct_ev(p, rhs, 2)
			y3 := lb_emit_struct_ev(p, rhs, 3)

			if immediate_type != ft {
				x0 = lb_emit_conv(p, x0, immediate_type)
				x1 = lb_emit_conv(p, x1, immediate_type)
				x2 = lb_emit_conv(p, x2, immediate_type)
				x3 = lb_emit_conv(p, x3, immediate_type)

				y0 = lb_emit_conv(p, y0, immediate_type)
				y1 = lb_emit_conv(p, y1, immediate_type)
				y2 = lb_emit_conv(p, y2, immediate_type)
				y3 = lb_emit_conv(p, y3, immediate_type)
			}

			z0 := lb_emit_arith(p, op, x0, y0, immediate_type)
			z1 := lb_emit_arith(p, op, x1, y1, immediate_type)
			z2 := lb_emit_arith(p, op, x2, y2, immediate_type)
			z3 := lb_emit_arith(p, op, x3, y3, immediate_type)

			if immediate_type != ft {
				z0 = lb_emit_conv(p, z0, ft)
				z1 = lb_emit_conv(p, z1, ft)
				z2 = lb_emit_conv(p, z2, ft)
				z3 = lb_emit_conv(p, z3, ft)
			}

			fields := [4]lbValue{z0, z1, z2, z3}
			return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
		} else if op == .Token_Mul {
			args := [2]lbValue{lhs, rhs}
			switch 8 * checker.type_size_of(ft) {
			case 16:
				return lb_emit_runtime_call(p, "mul_quaternion64", args[:])
			case 32:
				return lb_emit_runtime_call(p, "mul_quaternion128", args[:])
			case 64:
				return lb_emit_runtime_call(p, "mul_quaternion256", args[:])
			case:
				panic("Unknown float type")
			}
		} else if op == .Token_Quo {
			args := [2]lbValue{lhs, rhs}
			switch 8 * checker.type_size_of(ft) {
			case 16:
				return lb_emit_runtime_call(p, "quo_quaternion64", args[:])
			case 32:
				return lb_emit_runtime_call(p, "quo_quaternion128", args[:])
			case 64:
				return lb_emit_runtime_call(p, "quo_quaternion256", args[:])
			case:
				panic("Unknown float type")
			}
		}
	}

	if checker.is_type_simd_vector(type) {
		return lb_emit_simd_arith(p, op, lhs, rhs, type)
	}

	lhs = lb_emit_conv(p, lhs, type)
	if (op == .Token_Shl || op == .Token_Shr) &&
	   checker.type_size_of(rhs.type) > checker.type_size_of(type) {
		// NOTE: Keep a wider shift amount wide until it has been tested against the bit width of `type`
		rhs = lb_emit_conv(
			p,
			rhs,
			checker.integer_endian_type_to_platform_type(rhs.type),
		)
	} else {
		rhs = lb_emit_conv(p, rhs, type)
	}

	handle_op: {
		if checker.is_type_integer(type) &&
		   checker.is_type_different_to_arch_endianness(type) {
			#partial switch op {
			case .Token_AndNot, .Token_And, .Token_Or, .Token_Xor:
				// Upstream jumps to handle_op because bitwise operations commute with swapping.
				break handle_op
			}

			platform_type := checker.integer_endian_type_to_platform_type(type)
			x := lb_emit_byte_swap(
				p,
				lhs,
				checker.integer_endian_type_to_platform_type(lhs.type),
			)
			y := lb_emit_conv(
				p,
				rhs,
				checker.integer_endian_type_to_platform_type(rhs.type),
			)

			res := lb_emit_arith(p, op, x, y, platform_type)

			return lb_emit_byte_swap(p, res, type)
		}

		if checker.is_type_float(type) &&
		   checker.is_type_different_to_arch_endianness(type) {
			platform_type := checker.integer_endian_type_to_platform_type(type)
			x := lb_emit_conv(
				p,
				lhs,
				checker.integer_endian_type_to_platform_type(lhs.type),
			)
			y := lb_emit_conv(
				p,
				rhs,
				checker.integer_endian_type_to_platform_type(rhs.type),
			)

			res := lb_emit_arith(p, op, x, y, platform_type)

			return lb_emit_byte_swap(p, res, type)
		}
	}

	res: lbValue
	res.type = type

	// NOTE(bill): Bit Set Aliases for + and -
	if checker.is_type_bit_set(type) {
		#partial switch op {
		case .Token_Add:
			op = .Token_Or
		case .Token_Sub:
			op = .Token_AndNot
		}
		u := checker.bit_set_to_int(type)
		lhs.type = u
		rhs.type = u
		if checker.is_type_array(u) {
			res = lb_emit_arith(p, op, lhs, rhs, u)
			res.type = type
			return res
		}
	}

	// Scalar nodes carry storage bits; retagging here must not swap them.
	if checker.is_type_endian_specific(lhs.type) {
		lhs.type = checker.integer_endian_type_to_platform_type(lhs.type)
	}
	if checker.is_type_endian_specific(rhs.type) {
		rhs.type = checker.integer_endian_type_to_platform_type(rhs.type)
	}

	integral_type := lhs.type
	if checker.is_type_integer_128bit(checker.core_type(integral_type)) ||
	   checker.is_type_integer_128bit(checker.core_type(rhs.type)) {
		res = lb_emit_wide_arith(p, op, lhs, rhs)
		res.type = type
		return res
	}

	if checker.is_type_float(integral_type) &&
	   checker.type_size_of(integral_type) == 2 {
		x := lb_emit_conv(p, lhs, checker.t_f32)
		y := lb_emit_conv(p, rhs, checker.t_f32)
		half_result := lb_emit_arith(p, op, x, y, checker.t_f32)
		if p.current == nil || p.current.terminated do return {type = type}
		return lb_emit_conv(p, half_result, type)
	}

	#partial switch op {
	// Integer Add/Sub/Mul are fixed-width operations with wrapping results.
	case .Token_Add:
		res.node = lb_emit_binop(p, .Add, lhs, rhs).node
		return res
	case .Token_Sub:
		res.node = lb_emit_binop(p, .Sub, lhs, rhs).node
		return res
	case .Token_Mul:
		res.node = lb_emit_binop(p, .Mul, lhs, rhs).node
		return res
	case .Token_Quo:
		if checker.is_type_float(integral_type) {
			res.node = lb_emit_binop(p, .Div, lhs, rhs).node
			return res
		} else {
			res.node =
				lb_integer_division(p, lhs, rhs, !checker.is_type_unsigned(integral_type)).node
			return res
		}
	case .Token_Mod:
		if checker.is_type_float(integral_type) {
			res.node = lb_emit_float_remainder(p, lhs, rhs).node
			return res
		}
		res.node = lb_integer_modulo(p, lhs, rhs, checker.is_type_unsigned(integral_type), /*is_floored*/ false).node
		return res
	case .Token_ModMod:
		res.node = lb_integer_modulo(p, lhs, rhs, checker.is_type_unsigned(integral_type), /*is_floored*/ true).node
		return res

	case .Token_And:
		res.node = lb_emit_binop(p, .And, lhs, rhs).node
		return res
	case .Token_Or:
		res.node = lb_emit_binop(p, .Or, lhs, rhs).node
		return res
	case .Token_Xor:
		res.node = lb_emit_binop(p, .Xor, lhs, rhs).node
		return res
	case .Token_Shl:
		if lb_shift_count_is_exact(lhs, rhs) {
			rhs = lb_emit_conv(p, rhs, lhs.type)
			res.node = lb_emit_binop(p, .Shl, lhs, rhs).node
			return res
		}
		bit_size := lb_const_int(p, rhs.type, 8 * checker.type_size_of(lhs.type))
		width_test := lb_emit_compare(p, .U_Lt, rhs, bit_size)

		rhs = lb_emit_conv(p, rhs, lhs.type)
		lhsval := lhs
		bits := rhs

		shifted := lb_emit_binop(p, .Shl, lhsval, bits)
		zero := lb_const_int(p, lhs.type, 0)
		res.node = lb_emit_select(p, width_test, shifted, zero).node
		return res
	case .Token_Shr:
		if lb_shift_count_is_exact(lhs, rhs) {
			rhs = lb_emit_conv(p, rhs, lhs.type)
			op: bac.Bin_Op = .U_Shr if checker.is_type_unsigned(integral_type) else .Shr
			res.node = lb_emit_binop(p, op, lhs, rhs).node
			return res
		}
		bit_size := lb_const_int(p, rhs.type, 8 * checker.type_size_of(lhs.type))
		width_test := lb_emit_compare(p, .U_Lt, rhs, bit_size)

		rhs = lb_emit_conv(p, rhs, lhs.type)
		lhsval := lhs
		bits := rhs
		is_unsigned := checker.is_type_unsigned(integral_type)

		// Oversized logical shifts yield zero; signed right shifts replicate the sign bit.
		if is_unsigned {
			shifted := lb_emit_binop(p, .U_Shr, lhsval, bits)

			zero := lb_const_int(p, lhs.type, 0)
			res.node = lb_emit_select(p, width_test, shifted, zero).node
		} else {
			bit_size_minus_one := lb_const_int(
				p,
				rhs.type,
				8 * checker.type_size_of(lhs.type) - 1,
			)
			bits = lb_emit_select(p, width_test, bits, bit_size_minus_one)

			res.node = lb_emit_binop(p, .Shr, lhsval, bits).node
		}
		return res
	case .Token_AndNot:
		new_rhs := lb_emit_unary_arith(p, .Token_Xor, rhs, rhs.type)
		res.node = lb_emit_binop(p, .And, lhs, new_rhs).node
		return res
	}

	panic("unhandled operator of lb_emit_arith")
}

// bac's amd64 lowering already gives an oversized count Odin's result (zero, or
// the sign for an arithmetic shift), comparing the count at its own width. That
// holds only while converting the count to the operand type cannot truncate it.
lb_shift_count_is_exact :: proc(lhs, rhs: lbValue) -> bool {
	if checker.build_context.metrics.arch != checker.TargetArch_amd64 do return false
	count := checker.core_type(rhs.type)
	return(
		checker.is_type_integer(count) &&
		checker.is_type_unsigned(count) &&
		!checker.is_type_different_to_arch_endianness(count) &&
		checker.type_size_of(count) <= checker.type_size_of(lhs.type) \
	)
}

// 2156–2163
lb_is_empty_string_constant :: proc(expr: ^checker.Ast) -> bool {
	value := checker.AstTypeAndValue_value(&expr.tav)
	if value.kind == .ExactValue_String &&
	   checker.is_type_string(expr.tav.type) {
		s := value.value_string
		return len(s) == 0
	}
	return false
}

// 2165–2245
lb_build_binary_in :: proc(
	p: ^lbProcedure,
	left, right: lbValue,
	op: checker.TokenKind,
) -> lbValue {
	left, right := left, right
	rt := checker.base_type(right.type)
	if checker.is_type_pointer(rt) {
		right = lb_emit_load_ptr(p, right)
		rt = checker.base_type(checker.type_deref(rt))
	}

	#partial switch rt.kind {
	case .Type_Map:
		map_ptr := lb_address_from_load_or_generate_local(p, right)
		key := left
		ptr := lb_internal_dynamic_map_get_ptr(p, map_ptr, key)
		if op == .Token_in {
			return lb_emit_conv(
				p,
				lb_emit_comp_against_nil(p, .Token_NotEq, ptr),
				checker.t_bool,
			)
		} else {
			return lb_emit_conv(
				p,
				lb_emit_comp_against_nil(p, .Token_CmpEq, ptr),
				checker.t_bool,
			)
		}
	case .Type_BitSet:
		key_type := rt.BitSet.elem
		assert(checker.are_types_identical(left.type, key_type))

		it := checker.bit_set_to_int(rt)

		if checker.is_type_array(it) {
			elem := checker.base_array_type(it)
			elem_bits := 8 * checker.type_size_of(elem)

			key := lb_emit_conv(p, left, checker.t_int)
			lower_v := lb_const_int(p, checker.t_int, rt.BitSet.lower)
			key = lb_emit_arith(p, .Token_Sub, key, lower_v, checker.t_int)

			ebits := lb_const_int(p, checker.t_int, elem_bits)
			elem_idx := lb_emit_arith(p, .Token_Quo, key, ebits, checker.t_int)
			bit_idx := lb_emit_arith(p, .Token_Mod, key, ebits, checker.t_int)

			arr := lb_emit_transmute(p, right, it)
			arr_ptr := lb_address_from_load_or_generate_local(p, arr)
			arr_ptr.type = checker.alloc_type_pointer(it)

			e_ptr := lb_emit_array_ep(p, arr_ptr, elem_idx)
			e_val := lb_emit_load_ptr(p, e_ptr)

			shifted := lb_emit_arith(
				p,
				.Token_Shr,
				e_val,
				lb_emit_conv(p, bit_idx, elem),
				elem,
			)
			// Upstream lb_const_int materializes raw bits even for an endian-specific element.
			one := lb_emit_const_value(
				p,
				checker.integer_endian_type_to_platform_type(elem),
				checker.exact_value_i64(1),
			)
			one.type = elem
			masked := lb_emit_arith(p, .Token_And, shifted, one, elem)
			zero := lb_emit_const_value(p, elem, checker.exact_value_i64(0))

			if op == .Token_in {
				return lb_emit_conv(
					p,
					lb_emit_comp(p, .Token_NotEq, masked, zero),
					checker.t_bool,
				)
			} else {
				return lb_emit_conv(
					p,
					lb_emit_comp(p, .Token_CmpEq, masked, zero),
					checker.t_bool,
				)
			}
		}

		left = lb_emit_conv(p, left, it)
		if checker.is_type_different_to_arch_endianness(it) {
			left = lb_emit_byte_swap(
				p,
				left,
				checker.integer_endian_type_to_platform_type(it),
			)
		}

		lower := lb_emit_const_value(
			p,
			left.type,
			checker.exact_value_i64(rt.BitSet.lower),
		)
		key := lb_emit_arith(p, .Token_Sub, left, lower, left.type)
		bit := lb_emit_arith(
			p,
			.Token_Shl,
			lb_emit_const_value(p, left.type, checker.exact_value_i64(1)),
			key,
			left.type,
		)
		bit = lb_emit_conv(p, bit, it)

		old_value := lb_emit_transmute(p, right, it)
		new_value := lb_emit_arith(p, .Token_And, old_value, bit, it)

		if op == .Token_in {
			return lb_emit_conv(
				p,
				lb_emit_comp(
					p,
					.Token_NotEq,
					new_value,
					lb_emit_const_value(p, new_value.type, checker.exact_value_i64(0)),
				),
				checker.t_bool,
			)
		} else {
			return lb_emit_conv(
				p,
				lb_emit_comp(
					p,
					.Token_CmpEq,
					new_value,
					lb_emit_const_value(p, new_value.type, checker.exact_value_i64(0)),
				),
				checker.t_bool,
			)
		}
	}
	panic("Invalid 'in' type")
}

// 2247–2369
lb_build_binary_expr :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbValue {
	if expr.kind != checker.Ast_BinaryExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_BinaryExpr],
			checker.ast_strings[expr.kind],
		)
	}
	be := &expr.BinaryExpr

	tv := checker.type_and_value_of_expr(expr)

	if checker.is_type_matrix(be.left.tav.type) ||
	   checker.is_type_matrix(be.right.tav.type) {
		left := lb_build_expr(p, be.left)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		left = lb_snapshot_value(p, left)
		right := lb_build_expr(p, be.right)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		return lb_emit_arith_matrix(
			p,
			be.op.kind,
			left,
			right,
			checker.default_type(tv.type),
			false,
		)
	}

	#partial switch be.op.kind {
	case checker.Token_Add,
	     checker.Token_Sub,
	     checker.Token_Mul,
	     checker.Token_Quo,
	     checker.Token_Mod,
	     checker.Token_ModMod,
	     checker.Token_And,
	     checker.Token_Or,
	     checker.Token_Xor,
	     checker.Token_AndNot:
		type := checker.default_type(tv.type)
		left := lb_build_expr(p, be.left)
		if p.current == nil || p.current.terminated do return {type = type}
		left = lb_snapshot_value(p, left)
		right := lb_build_expr(p, be.right)
		if p.current == nil || p.current.terminated do return {type = type}
		return lb_emit_arith(p, be.op.kind, left, right, type)

	case checker.Token_Shl, checker.Token_Shr:
		left, right: lbValue
		type := checker.default_type(tv.type)
		left = lb_build_expr(p, be.left)
		if p.current == nil || p.current.terminated do return {type = type}
		left = lb_snapshot_value(p, left)

		if lb_is_expr_untyped_const(be.right) {
			// NOTE(bill): RHS shift operands can still be untyped
			// Just bypass the standard lb_build_expr
			assert(checker.is_type_typed(type))
			right = lb_emit_const_value(
				p,
				type,
				checker.type_and_value_of_expr(be.right).value,
			)
		} else {
			right = lb_build_expr(p, be.right)
		}
		if p.current == nil || p.current.terminated do return {type = type}
		return lb_emit_arith(p, be.op.kind, left, right, type)

	case checker.Token_CmpEq, checker.Token_NotEq:
		if checker.is_type_untyped_nil(be.right.tav.type) {
			// `x == nil` or `x != nil`
			left := lb_build_expr(p, be.left)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			cmp := lb_emit_comp_against_nil(p, be.op.kind, left)
			type := checker.default_type(tv.type)
			return lb_emit_conv(p, cmp, type)
		} else if checker.is_type_untyped_nil(be.left.tav.type) {
			// `nil == x` or `nil != x`
			right := lb_build_expr(p, be.right)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			cmp := lb_emit_comp_against_nil(p, be.op.kind, right)
			type := checker.default_type(tv.type)
			return lb_emit_conv(p, cmp, type)
		} else if lb_is_empty_string_constant(be.right) &&
		   !checker.is_type_union(be.left.tav.type) {
			// `x == ""` or `x != ""`
			str_type := checker.t_string
			if checker.is_type_string16(be.left.tav.type) ||
			   checker.is_type_cstring16(be.left.tav.type) {
				str_type = checker.t_string16
			}
			s := lb_build_expr(p, be.left)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			s = lb_emit_conv(p, s, str_type)
			len := lb_string_len(p, s)
			cmp := lb_emit_comp(
				p,
				be.op.kind,
				len,
				lb_const_int(p, checker.t_int, 0),
			)
			type := checker.default_type(tv.type)
			return lb_emit_conv(p, cmp, type)
		} else if lb_is_empty_string_constant(be.left) &&
		   !checker.is_type_union(be.right.tav.type) {
			// `"" == x` or `"" != x`
			str_type := checker.t_string
			if checker.is_type_string16(be.right.tav.type) ||
			   checker.is_type_cstring16(be.right.tav.type) {
				str_type = checker.t_string16
			}
			s := lb_build_expr(p, be.right)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			s = lb_emit_conv(p, s, str_type)
			len := lb_string_len(p, s)
			cmp := lb_emit_comp(
				p,
				be.op.kind,
				len,
				lb_const_int(p, checker.t_int, 0),
			)
			type := checker.default_type(tv.type)
			return lb_emit_conv(p, cmp, type)
		}
		/*fallthrough*/
		fallthrough
	case checker.Token_Lt,
	     checker.Token_LtEq,
	     checker.Token_Gt,
	     checker.Token_GtEq:
		left: lbValue
		right: lbValue

		if be.left.tav.mode == checker.Addressing_Type {
			left = lb_const_int(
				p,
				checker.t_typeid,
				transmute(i64)lb_typeid(be.left.tav.type),
			)
		}
		if be.right.tav.mode == checker.Addressing_Type {
			right = lb_const_int(
				p,
				checker.t_typeid,
				transmute(i64)lb_typeid(be.right.tav.type),
			)
		}
		if left.node == 0 {
			left = lb_build_expr(p, be.left)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			left = lb_snapshot_value(p, left)
		}
		if right.node == 0 do right = lb_build_expr(p, be.right)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		cmp := lb_emit_comp(p, be.op.kind, left, right)
		type := checker.default_type(tv.type)
		return lb_emit_conv(p, cmp, type)

	case checker.Token_CmpAnd, checker.Token_CmpOr:
		return lb_emit_logical_binary_expr(
			p,
			be.op.kind,
			be.left,
			be.right,
			tv.type,
		)

	case checker.Token_in, checker.Token_not_in:
		left := lb_build_expr(p, be.left)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		left = lb_snapshot_value(p, left)
		right := lb_build_expr(p, be.right)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		return lb_build_binary_in(p, left, right, be.op.kind)

	case:
		panic("Invalid binary expression")
	}
	return {}
}

// 2371–2405
lb_emit_soa_array_conv :: proc(
	p: ^lbProcedure,
	value: lbValue,
	t: ^Type,
) -> lbValue {
	src := lb_address_from_load_or_generate_local(p, value)
	res := lb_add_local_generated(p, t, true)

	aos := src
	columns := lb_addr_get_ptr(p, res)
	soa := checker.base_type(t)
	to_soa := checker.is_type_soa_struct(t)
	if !to_soa {
		aos = columns
		columns = src
		soa = checker.base_type(value.type)
	}

	field_count := i32(checker.soa_field_count(soa))
	for f in 0 ..< field_count {
		column := lb_emit_struct_ep(p, columns, f)
		if checker.type_size_of(checker.type_deref(column.type)) == 0 {
			continue
		}

		loop := lb_loop_start(p, int(soa.Struct.soa_count), checker.t_int)

		a := lb_emit_soa_column_elem_ep(p, lb_emit_array_ep(p, aos, loop.idx), f)
		s := lb_emit_array_ep(p, column, loop.idx)
		a_addr := lbAddr {
			node = a.node,
			type = checker.type_deref(a.type),
		}
		s_addr := lbAddr {
			node = s.node,
			type = checker.type_deref(s.type),
		}
		if to_soa {
			lb_addr_store(p, s_addr, lb_addr_load(p, a_addr))
		} else {
			lb_addr_store(p, a_addr, lb_addr_load(p, s_addr))
		}

		lb_loop_end(p, loop)
	}
	return lb_addr_load(p, res)
}

// 3514–3523
lb_emit_c_vararg :: proc(
	p: ^lbProcedure,
	arg: lbValue,
	type: ^Type,
) -> lbValue {
	arg := arg
	core := checker.core_type(type)
	if core.kind == .Type_BitSet {
		core = checker.core_type(checker.bit_set_to_int(core))
		arg = lb_emit_transmute(p, arg, core)
	}

	promoted := checker.c_vararg_promote_type(core)
	return lb_emit_conv(p, arg, promoted)
}

// 3525–3577
lb_compare_records :: proc(
	p: ^lbProcedure,
	op_kind: checker.TokenKind,
	left, right: lbValue,
	type: ^Type,
) -> lbValue {
	assert(
		(checker.is_type_struct(type) ||
			checker.is_type_soa_pointer(type) ||
			checker.is_type_union(type)) &&
		checker.is_type_comparable(type),
	)

	left_ptr := lb_address_from_load_or_generate_local(p, left)
	right_ptr := lb_address_from_load_or_generate_local(p, right)
	size := checker.type_size_of(type)

	res: lbValue
	if size == 0 {
		#partial switch op_kind {
		case .Token_CmpEq:
			return lb_const_int(p, checker.t_bool, 1)
		case .Token_NotEq:
			return lb_const_int(p, checker.t_bool, 0)
		}
		panic("invalid operator")
	}

	if checker.is_type_simple_compare(type) {
		// if (size <= 8) {
		// 	LLVMTypeRef int_type = LLVMIntTypeInContext(p->module->ctx, cast(unsigned)(size*8));
		// 	LLVMValueRef l = OdinLLVMBuildLoad(p, int_type, LLVMBuildPointerCast(p->builder, left_ptr.value,  LLVMPointerType(int_type, 0), ""));
		// 	LLVMValueRef r = OdinLLVMBuildLoad(p, int_type, LLVMBuildPointerCast(p->builder, right_ptr.value, LLVMPointerType(int_type, 0), ""));

		// 	LLVMIntPredicate pred = (op_kind == Token_CmpEq) ? LLVMIntEQ : LLVMIntNE;
		// 	LLVMValueRef cmp = LLVMBuildICmp(p->builder, pred, l, r, "");

		// 	res.value = cmp;
		// 	res.type = t_bool;
		// 	return res;
		// }

		// TODO(bill): Test to see if this is actually faster!!!!
		args := [3]lbValue {
			lb_emit_conv(p, left_ptr, checker.t_rawptr),
			lb_emit_conv(p, right_ptr, checker.t_rawptr),
			lb_const_int(p, checker.t_int, checker.type_size_of(type)),
		}
		res = lb_emit_runtime_call(p, "memory_equal", args[:])
	} else {
		value := lb_emit_symbol_value(p, lb_equal_proc_for_type(p.module, type))
		args := [2]lbValue {
			lb_emit_conv(p, left_ptr, checker.t_rawptr),
			lb_emit_conv(p, right_ptr, checker.t_rawptr),
		}
		res = lb_emit_call_value(p, value, args[:])
	}

	if op_kind == .Token_NotEq {
		res = lb_emit_unary_arith(p, .Token_Not, res, res.type)
	}
	return res
}

// 3581–3602
lb_bit_set_array_is_zero :: proc(p: ^lbProcedure, arr: lbValue) -> lbValue {
	at := checker.base_type(arr.type)
	assert(at.kind == .Type_Array)
	elem := at.Array.elem
	n := at.Array.count

	acc := lb_emit_array_ev(p, arr, 0)
	for i: i64 = 1; i < n; i += 1 {
		e := lb_emit_array_ev(p, arr, int(i))
		acc = lb_emit_arith(p, .Token_Or, acc, e, elem)
	}

	res := lb_emit_compare(p, .Eq, acc, lb_const_int(p, elem, 0))
	res.type = checker.t_llvm_bool
	return res
}

// 3604–4210
lb_emit_comp :: proc(
	p: ^lbProcedure,
	op_kind: checker.TokenKind,
	left, right: lbValue,
) -> lbValue {
	left, right := left, right
	a := checker.core_type(left.type)
	b := checker.core_type(right.type)

	assert(
		op_kind > checker.Token__ComparisonBegin &&
		op_kind < checker.Token__ComparisonEnd,
	)

	nil_check: lbValue

	if checker.is_type_array_like(left.type) ||
	   checker.is_type_array_like(right.type) {
		// don't do `nil` check if it is array-like
	} else if checker.is_type_untyped_nil(left.type) {
		nil_check = lb_emit_comp_against_nil(p, op_kind, right)
	} else if checker.is_type_untyped_nil(right.type) {
		nil_check = lb_emit_comp_against_nil(p, op_kind, left)
	}
	if nil_check.node != 0 {
		return nil_check
	}

	if type := checker.base_type(left.type); type.kind == .Type_BitField {
		backing := type.BitField.backing_type
		return lb_emit_comp(
			p,
			op_kind,
			lb_emit_transmute(p, left, backing),
			lb_emit_transmute(p, right, backing),
		)
	}

	if checker.are_types_identical(a, b) {
		// NOTE(bill): No need for a conversion
	} else if (lb_is_const(left) &&
		   !checker.is_type_array(left.type) &&
		   !checker.is_type_union(left.type)) ||
	   lb_is_const_nil(left) {
		// NOTE(karl): !is_type_array(left.type) is there to avoid lb_emit_conv
		// trying to convert a constant array into a non-array. In that case we
		// want the `else` branch to happen, so it can try to convert the
		// non-array into an array instead.
		// NOTE(korvahkh): We also need !is_type_union(left.type).

		if lb_is_const_nil(left) {
			if checker.internal_check_is_assignable_to(right.type, left.type) {
				right = lb_emit_conv(p, right, left.type)
			}
			if lb_have_same_comparison_representation(p, left, right) {
				return lb_emit_comp_against_nil(p, op_kind, right)
			}
		}
		left = lb_emit_conv(p, left, right.type)
	} else if (lb_is_const(right) &&
		   !checker.is_type_array(right.type) &&
		   !checker.is_type_union(right.type)) ||
	   lb_is_const_nil(right) {

		if lb_is_const_nil(right) {
			if checker.internal_check_is_assignable_to(left.type, right.type) {
				left = lb_emit_conv(p, left, right.type)
			}
			if lb_have_same_comparison_representation(p, left, right) {
				return lb_emit_comp_against_nil(p, op_kind, left)
			}
		}
		right = lb_emit_conv(p, right, left.type)
	} else {
		lt := left.type
		rt := right.type

		lt = left.type
		rt = right.type
		ls := checker.type_size_of(lt)
		rs := checker.type_size_of(rt)

		if checker.check_is_assignable_to_using_subtype(lt, rt) > 0 {
			left = lb_emit_conv(p, left, rt)
		} else if checker.check_is_assignable_to_using_subtype(rt, lt) > 0 {
			right = lb_emit_conv(p, right, lt)
		} else if ls < rs { 	// NOTE(bill): Quick heuristic, larger types are usually the target type
			left = lb_emit_conv(p, left, rt)
		} else if ls > rs {
			right = lb_emit_conv(p, right, lt)
		} else {
			if checker.is_type_union(rt) {
				left = lb_emit_conv(p, left, rt)
			} else {
				right = lb_emit_conv(p, right, lt)
			}
		}
	}

	a = checker.core_type(left.type)
	b = checker.core_type(right.type)

	if checker.is_type_matrix(a) &&
	   (op_kind == checker.Token_CmpEq || op_kind == checker.Token_NotEq) {
		tl := checker.base_type(a)
		lhs := lb_address_from_load_or_generate_local(p, left)
		rhs := lb_address_from_load_or_generate_local(p, right)

		// TODO(bill): Test to see if this is actually faster!!!!
		args := [3]lbValue{}
		args[0] = lb_emit_conv(p, lhs, checker.t_rawptr)
		args[1] = lb_emit_conv(p, rhs, checker.t_rawptr)
		args[2] = lb_const_int(p, checker.t_int, checker.type_size_of(tl))
		val := lb_emit_runtime_call(p, "memory_compare", args[:])
		res := lb_emit_comp(p, op_kind, val, lb_const_int(p, val.type, 0))
		return lb_emit_conv(p, res, checker.t_bool)
	}
	if checker.is_type_array_like(a) {
		tl := checker.base_type(a)
		inline_array_arith :=
			checker.type_size_of(tl) <= checker.build_context.max_simd_align
		if inline_array_arith && checker.is_type_bit_field(left.type) {
			left = lb_emit_transmute(p, left, tl)
			right = lb_emit_transmute(p, right, tl)
		}
		lhs := lb_address_from_load_or_generate_local(p, left)
		rhs := lb_address_from_load_or_generate_local(p, right)

		cmp_op := checker.Token_And
		res := lb_const_int(p, checker.t_llvm_bool, 1)
		if op_kind == checker.Token_NotEq {
			res = lb_const_int(p, checker.t_llvm_bool, 0)
			cmp_op = checker.Token_Or
		} else if op_kind == checker.Token_CmpEq {
			res = lb_const_int(p, checker.t_llvm_bool, 1)
			cmp_op = checker.Token_And
		}

		count: i32
		#partial switch tl.kind {
		case checker.Type_Array:
			count = i32(tl.Array.count)
		case checker.Type_EnumeratedArray:
			count = i32(tl.EnumeratedArray.count)
		}

		if inline_array_arith {
			// inline
			val := lb_add_local_generated(p, checker.t_bool, false)
			lb_addr_store(p, val, lb_emit_conv(p, res, checker.t_bool))
			for i: i32 = 0; i < count; i += 1 {
				x := lb_emit_load_ptr(p, lb_emit_array_epi(p, lhs, int(i)))
				y := lb_emit_load_ptr(p, lb_emit_array_epi(p, rhs, int(i)))
				cmp := lb_emit_comp(p, op_kind, x, y)
				if p.current == nil || p.current.terminated do return cmp
				new_res := lb_emit_arith(
					p,
					cmp_op,
					lb_addr_load(p, val),
					cmp,
					checker.t_bool,
				)
				lb_addr_store(p, val, lb_emit_conv(p, new_res, checker.t_bool))
			}

			return lb_addr_load(p, val)
		} else {
			if checker.is_type_simple_compare(tl) &&
			   (op_kind == checker.Token_CmpEq || op_kind == checker.Token_NotEq) {
				// TODO(bill): Test to see if this is actually faster!!!!
				args := [3]lbValue{}
				args[0] = lb_emit_conv(p, lhs, checker.t_rawptr)
				args[1] = lb_emit_conv(p, rhs, checker.t_rawptr)
				args[2] = lb_const_int(p, checker.t_int, checker.type_size_of(tl))
				val := lb_emit_runtime_call(p, "memory_compare", args[:])
				res := lb_emit_comp(p, op_kind, val, lb_const_int(p, val.type, 0))
				return lb_emit_conv(p, res, checker.t_bool)
			} else {
				val := lb_add_local_generated(p, checker.t_bool, false)
				lb_addr_store(p, val, lb_emit_conv(p, res, checker.t_bool))
				loop_data := lb_loop_start(p, int(count), checker.t_i32)
				{
					i := loop_data.idx
					x := lb_emit_load_ptr(p, lb_emit_array_ep(p, lhs, i))
					y := lb_emit_load_ptr(p, lb_emit_array_ep(p, rhs, i))
					cmp := lb_emit_comp(p, op_kind, x, y)
					if p.current != nil && !p.current.terminated {
						new_res := lb_emit_arith(
							p,
							cmp_op,
							lb_addr_load(p, val),
							cmp,
							checker.t_bool,
						)
						lb_addr_store(p, val, lb_emit_conv(p, new_res, checker.t_bool))
						lb_loop_end(p, loop_data)
					} else {
						lb_start_block(p, loop_data.done)
					}
				}

				return lb_addr_load(p, val)
			}
		}
	}

	if (checker.is_type_struct(a) || checker.is_type_union(a)) &&
	   checker.is_type_comparable(a) {
		return lb_compare_records(p, op_kind, left, right, a)
	}

	if (checker.is_type_struct(b) || checker.is_type_union(b)) &&
	   checker.is_type_comparable(b) {
		return lb_compare_records(p, op_kind, left, right, b)
	}

	if checker.is_type_string16(a) || checker.is_type_cstring16(a) {
		if checker.is_type_cstring16(a) && checker.is_type_cstring16(b) {
			left = lb_emit_conv(p, left, checker.t_cstring16)
			right = lb_emit_conv(p, right, checker.t_cstring16)
			runtime_procedure: cstring
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "cstring16_eq"
			case checker.Token_NotEq:
				runtime_procedure = "cstring16_ne"
			case checker.Token_Lt:
				runtime_procedure = "cstring16_lt"
			case checker.Token_Gt:
				runtime_procedure = "cstring16_gt"
			case checker.Token_LtEq:
				runtime_procedure = "cstring16_le"
			case checker.Token_GtEq:
				runtime_procedure = "cstring16_ge"
			}
			assert(runtime_procedure != nil)

			args := [2]lbValue{}
			args[0] = left
			args[1] = right
			return lb_emit_runtime_call(p, runtime_procedure, args[:])
		}

		if checker.is_type_cstring16(a) != checker.is_type_cstring16(b) {
			left = lb_emit_conv(p, left, checker.t_string16)
			right = lb_emit_conv(p, right, checker.t_string16)
		}

		runtime_procedure: cstring
		#partial switch op_kind {
		case checker.Token_CmpEq:
			runtime_procedure = "string16_eq"
		case checker.Token_NotEq:
			runtime_procedure = "string16_ne"
		case checker.Token_Lt:
			runtime_procedure = "string16_lt"
		case checker.Token_Gt:
			runtime_procedure = "string16_gt"
		case checker.Token_LtEq:
			runtime_procedure = "string16_le"
		case checker.Token_GtEq:
			runtime_procedure = "string16_ge"
		}
		assert(runtime_procedure != nil)

		args := [2]lbValue{}
		args[0] = left
		args[1] = right
		return lb_emit_runtime_call(p, runtime_procedure, args[:])
	}

	if checker.is_type_string(a) {

		if checker.is_type_cstring(a) && checker.is_type_cstring(b) {
			left = lb_emit_conv(p, left, checker.t_cstring)
			right = lb_emit_conv(p, right, checker.t_cstring)
			runtime_procedure: cstring
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "cstring_eq"
			case checker.Token_NotEq:
				runtime_procedure = "cstring_ne"
			case checker.Token_Lt:
				runtime_procedure = "cstring_lt"
			case checker.Token_Gt:
				runtime_procedure = "cstring_gt"
			case checker.Token_LtEq:
				runtime_procedure = "cstring_le"
			case checker.Token_GtEq:
				runtime_procedure = "cstring_ge"
			}
			assert(runtime_procedure != nil)

			args := [2]lbValue{}
			args[0] = left
			args[1] = right
			return lb_emit_runtime_call(p, runtime_procedure, args[:])
		}

		if checker.is_type_cstring(a) != checker.is_type_cstring(b) {
			left = lb_emit_conv(p, left, checker.t_string)
			right = lb_emit_conv(p, right, checker.t_string)
		}

		runtime_procedure: cstring
		#partial switch op_kind {
		case checker.Token_CmpEq:
			runtime_procedure = "string_eq"
		case checker.Token_NotEq:
			runtime_procedure = "string_ne"
		case checker.Token_Lt:
			runtime_procedure = "string_lt"
		case checker.Token_Gt:
			runtime_procedure = "string_gt"
		case checker.Token_LtEq:
			runtime_procedure = "string_le"
		case checker.Token_GtEq:
			runtime_procedure = "string_ge"
		}
		assert(runtime_procedure != nil)

		args := [2]lbValue{}
		args[0] = left
		args[1] = right
		return lb_emit_runtime_call(p, runtime_procedure, args[:])
	}

	if checker.is_type_complex(a) {
		runtime_procedure: cstring = ""
		sz := 8 * checker.type_size_of(a)
		switch sz {
		case 32:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "complex32_eq"
			case checker.Token_NotEq:
				runtime_procedure = "complex32_ne"
			}

		case 64:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "complex64_eq"
			case checker.Token_NotEq:
				runtime_procedure = "complex64_ne"
			}

		case 128:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "complex128_eq"
			case checker.Token_NotEq:
				runtime_procedure = "complex128_ne"
			}

		}
		assert(runtime_procedure != nil)

		args := [2]lbValue{}
		args[0] = left
		args[1] = right
		return lb_emit_runtime_call(p, runtime_procedure, args[:])
	}

	if checker.is_type_quaternion(a) {
		runtime_procedure: cstring = ""
		sz := 8 * checker.type_size_of(a)
		switch sz {
		case 64:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "quaternion64_eq"
			case checker.Token_NotEq:
				runtime_procedure = "quaternion64_ne"
			}

		case 128:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "quaternion128_eq"
			case checker.Token_NotEq:
				runtime_procedure = "quaternion128_ne"
			}

		case 256:
			#partial switch op_kind {
			case checker.Token_CmpEq:
				runtime_procedure = "quaternion256_eq"
			case checker.Token_NotEq:
				runtime_procedure = "quaternion256_ne"
			}

		}
		assert(runtime_procedure != nil)

		args := [2]lbValue{}
		args[0] = left
		args[1] = right
		return lb_emit_runtime_call(p, runtime_procedure, args[:])
	}

	if checker.is_type_bit_set(a) {
		it_backing := checker.bit_set_to_int(a)
		if checker.is_type_array(it_backing) {
			lhs := lb_emit_transmute(p, left, it_backing)
			rhs := lb_emit_transmute(p, right, it_backing)
			#partial switch op_kind {
			case checker.Token_CmpEq, checker.Token_NotEq:
				diff := lb_emit_arith(p, checker.Token_Xor, lhs, rhs, it_backing)
				equal := lb_bit_set_array_is_zero(p, diff)
				if op_kind == checker.Token_NotEq {
					return compare_integer(p, .Eq, equal, lb_const_int(p, equal.type, 0))
				}
				return equal
			case checker.Token_Lt, checker.Token_LtEq:
				// subset: (lhs &~ rhs) == {}; strict also requires lhs != rhs
				d := lb_emit_arith(p, checker.Token_AndNot, lhs, rhs, it_backing)
				res := lb_bit_set_array_is_zero(p, d)
				if op_kind == checker.Token_Lt {
					diff := lb_emit_arith(p, checker.Token_Xor, lhs, rhs, it_backing)
					equal := lb_bit_set_array_is_zero(p, diff)
					res = lb_emit_arith(
						p,
						checker.Token_AndNot,
						res,
						equal,
						checker.t_llvm_bool,
					)
				}
				return res
			case checker.Token_Gt, checker.Token_GtEq:
				// superset: (rhs &~ lhs) == {}; strict also requires lhs != rhs
				d := lb_emit_arith(p, checker.Token_AndNot, rhs, lhs, it_backing)
				res := lb_bit_set_array_is_zero(p, d)
				if op_kind == checker.Token_Gt {
					diff := lb_emit_arith(p, checker.Token_Xor, lhs, rhs, it_backing)
					equal := lb_bit_set_array_is_zero(p, diff)
					res = lb_emit_arith(
						p,
						checker.Token_AndNot,
						res,
						equal,
						checker.t_llvm_bool,
					)
				}
				return res
			}
		}
		#partial switch op_kind {
		case checker.Token_Lt,
		     checker.Token_LtEq,
		     checker.Token_Gt,
		     checker.Token_GtEq:
			it := it_backing
			lhs := lb_emit_transmute(p, left, it)
			rhs := lb_emit_transmute(p, right, it)
			if checker.is_type_different_to_arch_endianness(it) {
				it = checker.integer_endian_type_to_platform_type(it)
				lhs = lb_emit_byte_swap(p, lhs, it)
				rhs = lb_emit_byte_swap(p, rhs, it)
			}

			res := lb_emit_arith(p, checker.Token_And, lhs, rhs, it)

			if op_kind == checker.Token_Lt || op_kind == checker.Token_LtEq {
				// (lhs & rhs) == lhs
				res = compare_integer(p, .Eq, res, lhs)
			} else if op_kind == checker.Token_Gt || op_kind == checker.Token_GtEq {
				// (lhs & rhs) == rhs
				res = compare_integer(p, .Eq, res, rhs)
			}

			// NOTE(bill): Strict subsets
			if op_kind == checker.Token_Lt || op_kind == checker.Token_Gt {
				// res &~ (lhs == rhs)
				eq := compare_integer(p, .Eq, lhs, rhs)
				res = lb_emit_arith(
					p,
					checker.Token_AndNot,
					res,
					eq,
					checker.t_llvm_bool,
				)
			}

			return res
		case checker.Token_CmpEq, checker.Token_NotEq:
			pred: bac.Bin_Op = .Eq if op_kind == checker.Token_CmpEq else .Ne
			left.type = it_backing
			right.type = it_backing
			return compare_integer(p, pred, left, right)
		}
	}

	if op_kind != checker.Token_CmpEq && op_kind != checker.Token_NotEq {
		t := left.type
		if checker.is_type_integer(t) &&
		   checker.is_type_different_to_arch_endianness(t) {
			platform_type := checker.integer_endian_type_to_platform_type(t)
			x := lb_emit_byte_swap(p, left, platform_type)
			y := lb_emit_byte_swap(p, right, platform_type)
			left = x
			right = y
		} else if checker.is_type_float(t) &&
		   checker.is_type_different_to_arch_endianness(t) {
			platform_type := checker.integer_endian_type_to_platform_type(t)
			x := lb_emit_conv(p, left, platform_type)
			y := lb_emit_conv(p, right, platform_type)
			left = x
			right = y
		}
	}

	a = checker.core_type(left.type)
	b = checker.core_type(right.type)

	@(static, rodata)
	predicates := #partial [checker.TokenKind][2]bac.Bin_Op {
		.Token_CmpEq = {.Eq, .Eq},
		.Token_NotEq = {.Ne, .Ne},
		.Token_Gt    = {.Gt, .U_Gt},
		.Token_GtEq  = {.Ge, .U_Ge},
		.Token_Lt    = {.Lt, .U_Lt},
		.Token_LtEq  = {.Le, .U_Le},
	}
	if checker.is_type_integer(a) ||
	   checker.is_type_boolean(a) ||
	   checker.is_type_pointer(a) ||
	   checker.is_type_multi_pointer(a) ||
	   checker.is_type_proc(a) ||
	   checker.is_type_enum(a) {
		pred := predicates[op_kind][int(checker.is_type_unsigned(left.type))]
		lhs := left
		rhs := right
		if !checker.are_types_identical(a, b) {
			assert(
				checker.is_type_internally_pointer_like(a) &&
				checker.is_type_internally_pointer_like(b),
			)
		}
		lhs.type = a
		rhs.type = a

		if checker.is_type_different_to_arch_endianness(a) {
			pt := checker.integer_endian_type_to_platform_type(left.type)
			lhs = lb_emit_byte_swap(p, lhs, pt)
			rhs = lb_emit_byte_swap(p, rhs, pt)
		}

		if checker.is_type_boolean(a) &&
		   checker.is_type_boolean(b) &&
		   (op_kind == checker.Token_CmpEq || op_kind == checker.Token_NotEq) {
			// anything not 0 is true, which is what control flow already tests for
			lhs_bits, lhs_is_const := lb_immediate_integer(p, lhs)
			rhs_bits, rhs_is_const := lb_immediate_integer(p, rhs)
			if lhs_is_const != rhs_is_const {
				// against a literal, the truthiness test is the whole comparison
				v := lhs if rhs_is_const else rhs
				c := rhs_bits if rhs_is_const else lhs_bits
				is_true := c != 0
				pred = .Ne if (op_kind == checker.Token_CmpEq) == is_true else .Eq
				lhs = v
				rhs = lb_const_int(p, v.type, 0)
			} else {
				lhs = compare_integer(p, .Ne, lhs, lb_const_int(p, lhs.type, 0))
				rhs = compare_integer(p, .Ne, rhs, lb_const_int(p, rhs.type, 0))
			}
		}

		return compare_integer(p, pred, lhs, rhs)
	} else if checker.is_type_float(a) {
		pred := predicates[op_kind][0]
		if checker.is_type_different_to_arch_endianness(left.type) {
			pt := checker.integer_endian_type_to_platform_type(left.type)
			left = lb_emit_byte_swap(p, left, pt)
			right = lb_emit_byte_swap(p, right, pt)
		}
		if checker.type_size_of(a) == 2 {
			left = lb_emit_conv(p, left, checker.t_f32)
			right = lb_emit_conv(p, right, checker.t_f32)
		} else {
			left.type = checker.integer_endian_type_to_platform_type(left.type)
			right.type = left.type
		}

		res := lb_emit_compare(p, pred, left, right)
		res.type = checker.t_llvm_bool
		return res
	} else if checker.is_type_typeid(a) {
		left.type = checker.t_typeid
		right.type = checker.t_typeid
		return compare_integer(p, predicates[op_kind][1], left, right)
	} else if checker.is_type_simd_vector(a) {
		if op_kind != checker.Token_CmpEq && op_kind != checker.Token_NotEq {
			fmt.panicf(
				"Unhandled comparison kind %s (%s) %s %s (%s)",
				strings.to_string(checker.type_to_string(left.type)),
				strings.to_string(
					checker.type_to_string(checker.base_type(left.type)),
				),
				checker.token_strings[op_kind],
				strings.to_string(checker.type_to_string(right.type)),
				strings.to_string(
					checker.type_to_string(checker.base_type(right.type)),
				),
			)
		}

		/* NOTE(bill, 2022-05-28):
			Thanks to Per Vognsen, sign extending <N x i1> to
			a vector of the same width as the input vector, bit casting to an integer,
			and then comparing against zero is the better option
			See: https://lists.llvm.org/pipermail/llvm-dev/2012-September/053046.html

			// Example assuming 128-bit vector

			%1 = <4 x float> ...
			%2 = <4 x float> ...
			%3 = fcmp oeq <4 x float> %1, %2
			%4 = sext <4 x i1> %3 to <4 x i32>
			%5 = bitcast <4 x i32> %4 to i128
			%6 = icmp ne i128 %5, 0
			br i1 %6, label %true1, label %false2

			This will result in 1 cmpps + 1 ptest + 1 br
			(even without SSE4.1, contrary to what the mail list states, because of pmovmskb)

		*/

		res := lb_emit_reduce_simd_compare(p, predicates[op_kind][0], left, right)
		if p.current != nil && !p.current.terminated {
			assert(res.node != 0)
		}
		return res
	} else if checker.is_type_soa_pointer(a) {
		// NOTE(Jeroen): Compare data pointer and index tag as if it were a simple struct.
		return lb_compare_records(p, op_kind, left, right, a)
	} else {
		fmt.panicf(
			"Unhandled comparison kind %s (%s) %s %s (%s)",
			strings.to_string(checker.type_to_string(left.type)),
			strings.to_string(checker.type_to_string(checker.base_type(left.type))),
			checker.token_strings[op_kind],
			strings.to_string(checker.type_to_string(right.type)),
			strings.to_string(checker.type_to_string(checker.base_type(right.type))),
		)
	}

	compare_integer :: proc(
		p: ^lbProcedure,
		pred: bac.Bin_Op,
		lhs, rhs: lbValue,
	) -> lbValue {
		if checker.is_type_integer_128bit(checker.core_type(lhs.type)) {
			return lb_emit_compare_integer_128(p, pred, lhs, rhs)
		}
		res := lb_emit_compare(p, pred, lhs, rhs)
		res.type = checker.t_llvm_bool
		return res
	}
}

// 4214–4411
lb_emit_comp_against_nil :: proc(
	p: ^lbProcedure,
	op_kind: checker.TokenKind,
	x: lbValue,
) -> lbValue {
	res := lbValue {
		type = checker.t_llvm_bool,
	}
	t := x.type
	bt := checker.base_type(t)
	type_kind := bt.kind

	#partial switch type_kind {
	case checker.Type_Basic:
		#partial switch bt.Basic.kind {
		case checker.Basic_rawptr, checker.Basic_cstring:
			if op_kind == checker.Token_CmpEq {
				res = lb_emit_compare_zero(p, .Eq, x)
			} else if op_kind == checker.Token_NotEq {
				res = lb_emit_compare_zero(p, .Ne, x)
			}
			return res
		case checker.Basic_cstring16:
			if op_kind == checker.Token_CmpEq {
				res = lb_emit_compare_zero(p, .Eq, x)
			} else if op_kind == checker.Token_NotEq {
				res = lb_emit_compare_zero(p, .Ne, x)
			}
			return res
		case checker.Basic_any:
			// TODO(bill): is this correct behaviour for nil comparison for any?
			data := lb_emit_struct_ev(p, x, 0)
			ti := lb_emit_struct_ev(p, x, 1)
			if op_kind == checker.Token_CmpEq {
				a := lb_emit_compare_zero(p, .Eq, data)
				b := lb_emit_compare_zero(p, .Eq, ti)
				res = lb_emit_binop(p, .Or, a, b)
				return res
			} else if op_kind == checker.Token_NotEq {
				a := lb_emit_compare_zero(p, .Ne, data)
				b := lb_emit_compare_zero(p, .Ne, ti)
				res = lb_emit_binop(p, .And, a, b)
				return res
			}
		case checker.Basic_typeid:
			invalid_typeid := lb_const_int(p, checker.t_typeid, 0)
			return lb_emit_comp(p, op_kind, x, invalid_typeid)
		}

	case checker.Type_Enum,
	     checker.Type_Pointer,
	     checker.Type_MultiPointer,
	     checker.Type_Proc:
		if op_kind == checker.Token_CmpEq {
			res = lb_emit_compare_zero(p, .Eq, x)
		} else if op_kind == checker.Token_NotEq {
			res = lb_emit_compare_zero(p, .Ne, x)
		}
		return res
	case checker.Type_BitSet:
		u := checker.bit_set_to_int(bt)
		if checker.is_type_array(u) {
			args := make([]lbValue, 2, checker.permanent_allocator())
			lhs := lb_address_from_load_or_generate_local(p, x)
			args[0] = lb_emit_conv(p, lhs, checker.t_rawptr)
			args[1] = lb_const_int(p, checker.t_int, checker.type_size_of(t))
			val := lb_emit_runtime_call(p, "memory_compare_zero", args)
			res := lb_emit_comp(p, op_kind, val, lb_const_int(p, checker.t_int, 0))
			return res
		} else {
			if op_kind == checker.Token_CmpEq {
				res = lb_emit_compare_zero(p, .Eq, x)
			} else if op_kind == checker.Token_NotEq {
				res = lb_emit_compare_zero(p, .Ne, x)
			}
		}
		return res

	case checker.Type_Slice:
		data := lb_emit_struct_ev(p, x, 0)
		if op_kind == checker.Token_CmpEq {
			res = lb_emit_compare_zero(p, .Eq, data)
			return res
		} else if op_kind == checker.Token_NotEq {
			res = lb_emit_compare_zero(p, .Ne, data)
			return res
		}

	case checker.Type_DynamicArray:
		data := lb_emit_struct_ev(p, x, 0)
		if op_kind == checker.Token_CmpEq {
			res = lb_emit_compare_zero(p, .Eq, data)
			return res
		} else if op_kind == checker.Token_NotEq {
			res = lb_emit_compare_zero(p, .Ne, data)
			return res
		}

	case checker.Type_Map:
		data_ptr := lb_emit_struct_ev(p, x, 0)

		if op_kind == checker.Token_CmpEq {
			res = lb_emit_compare_zero(p, .Eq, data_ptr)
			return res
		} else {
			res = lb_emit_compare_zero(p, .Ne, data_ptr)
			return res
		}

	case checker.Type_SoaPointer:
		// NOTE(bill): An SoaPointer is essentially just a pointer for nil comparison
		ptr := lb_emit_struct_ev(p, x, 0) // Extract the base pointer component (field 0)
		if op_kind == checker.Token_CmpEq {
			res = lb_emit_compare_zero(p, .Eq, ptr)
		} else if op_kind == checker.Token_NotEq {
			res = lb_emit_compare_zero(p, .Ne, ptr)
		}
		return res

	case checker.Type_Union:
		if checker.type_size_of(t) == 0 {
			if op_kind == checker.Token_CmpEq {
				return lb_const_int(p, checker.t_llvm_bool, 1)
			} else if op_kind == checker.Token_NotEq {
				return lb_const_int(p, checker.t_llvm_bool, 0)
			}
		} else if checker.is_type_union_maybe_pointer(t) {
			tag := lb_emit_transmute(p, x, checker.t_rawptr)
			return lb_emit_comp_against_nil(p, op_kind, tag)
		} else {
			tag := lb_emit_union_tag_value(p, x)
			return lb_emit_comp(p, op_kind, tag, lb_const_int(p, tag.type, 0))
		}
		fallthrough
	case checker.Type_Struct:
		if checker.is_type_soa_struct(t) {
			bt := checker.base_type(t)
			if bt.Struct.soa_kind == checker.StructSoa_Slice {
				the_value: lbValue
				if len(bt.Struct.fields) == 0 {
					len := lb_soa_struct_len(p, x)
					the_value = len
				} else {
					first_field := lb_emit_struct_ev(p, x, 0)
					the_value = first_field
				}
				if op_kind == checker.Token_CmpEq {
					res = lb_emit_compare_zero(p, .Eq, the_value)
					return res
				} else if op_kind == checker.Token_NotEq {
					res = lb_emit_compare_zero(p, .Ne, the_value)
					return res
				}
			} else if bt.Struct.soa_kind == checker.StructSoa_Dynamic {
				the_value: lbValue
				if len(bt.Struct.fields) == 0 {
					cap := lb_soa_struct_cap(p, x)
					the_value = cap
				} else {
					first_field := lb_emit_struct_ev(p, x, 0)
					the_value = first_field
				}
				if op_kind == checker.Token_CmpEq {
					res = lb_emit_compare_zero(p, .Eq, the_value)
					return res
				} else if op_kind == checker.Token_NotEq {
					res = lb_emit_compare_zero(p, .Ne, the_value)
					return res
				}
			}
		} else if checker.is_type_struct(t) {
			args := make([]lbValue, 2, checker.permanent_allocator())
			lhs := lb_address_from_load_or_generate_local(p, x)
			args[0] = lb_emit_conv(p, lhs, checker.t_rawptr)
			args[1] = lb_const_int(p, checker.t_int, checker.type_size_of(t))
			val := lb_emit_runtime_call(p, "memory_compare_zero", args)
			res := lb_emit_comp(p, op_kind, val, lb_const_int(p, checker.t_int, 0))
			return res
		}
	}
	fmt.panicf(
		"Unknown handled type: %s -> %s",
		strings.to_string(checker.type_to_string(t)),
		strings.to_string(checker.type_to_string(bt)),
	)
}

// 4414–4667
lb_build_unary_and :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbValue {
	if expr.kind != checker.Ast_UnaryExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_UnaryExpr],
			checker.ast_strings[expr.kind],
		)
	}
	ue := &expr.UnaryExpr
	tv := checker.type_and_value_of_expr(expr)

	ue_expr := checker.unparen_expr(ue.expr)
	if ue_expr.kind == checker.Ast_IndexExpr &&
	   tv.mode == checker.Addressing_OptionalOkPtr &&
	   checker.is_type_tuple(tv.type) {
		tuple := tv.type

		map_type := checker.type_of_expr(ue_expr.IndexExpr.expr)
		ot := checker.base_type(map_type)
		t := checker.base_type(checker.type_deref(ot))
		deref := t != ot
		assert(t.kind == checker.Type_Map)
		ie := &ue_expr.IndexExpr

		map_val := lb_build_addr_ptr(p, ie.expr)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		if deref {
			map_val = lb_emit_load_ptr(p, map_val)
		}

		key := lb_build_expr(p, ie.index)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		key = lb_emit_conv(p, key, t.Map.key)

		addr := lb_addr_map(
			map_val,
			key,
			t,
			checker.alloc_type_pointer(t.Map.value),
		)
		ptr := lb_addr_get_ptr(p, addr)

		ok := lb_emit_comp_against_nil(p, checker.Token_NotEq, ptr)
		ok = lb_emit_conv(p, ok, tuple.Tuple.variables[1].type)

		res := lb_add_local_generated(p, tuple, false)
		res_ptr := lb_addr_get_ptr(p, res)
		gep0 := lb_emit_struct_ep(p, res_ptr, 0)
		gep1 := lb_emit_struct_ep(p, res_ptr, 1)
		lb_addr_store(
			p,
			{node = gep0.node, type = checker.type_deref(gep0.type)},
			ptr,
		)
		lb_addr_store(
			p,
			{node = gep1.node, type = checker.type_deref(gep1.type)},
			ok,
		)
		return lb_addr_load(p, res)

	} else if checker.is_type_soa_pointer(tv.type) {
		e := checker.entity_of_node(ue_expr)
		if e != nil && (sync.atomic_load(&e.flags) & checker.EntityFlag_SoaPtrField) != 0 {
			// &v in a for-in loop over an #soa container;
			// the loop already holds the element's lbAddr_SoaVariable;
			// no bounds check needed, the index is in range by construction
			return lb_soa_variable_make_pointer(p, lb_get_soa_variable_addr(p, e))
		}
		if ue_expr.kind != checker.Ast_IndexExpr {
			fmt.panicf(
				"expected '%s' got '%s'",
				checker.ast_strings[checker.Ast_IndexExpr],
				checker.ast_strings[ue_expr.kind],
			)
		}
		ie := &ue_expr.IndexExpr
		addr := lb_build_addr_ptr(p, ie.expr)
		if p.current == nil || p.current.terminated do return {type = tv.type}

		if checker.is_type_pointer(checker.type_deref(addr.type)) {
			addr = lb_emit_load_ptr(p, addr)
		}
		assert(checker.is_type_pointer(addr.type))

		index := lb_build_expr(p, ie.index)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		lb_emit_soa_index_bounds_check(p, addr, index, ie.index)

		return lb_make_soa_pointer(p, tv.type, addr, index)
	} else if ue_expr.kind == checker.Ast_CompoundLit {
		v := lb_build_expr(p, ue.expr)
		if p.current == nil || p.current.terminated do return {type = tv.type}

		type := v.type
		addr: lbAddr
		if p.is_startup {
			// NOTE: only a constant can be the global's initializer, any other value is written by the store below
			initializer := v if lb_value_has_static_initializer(p, v) else lbValue{}
			addr = lb_add_global_generated_from_procedure(p, type, initializer)
		} else {
			addr = lb_add_local_generated(p, type, false)
		}
		lb_addr_store(p, addr, v)
		return lb_addr_get_ptr(p, addr)

	} else if ue_expr.kind == checker.Ast_TypeAssertion {
		if checker.is_type_tuple(tv.type) {
			tuple := tv.type
			ptr_type := tuple.Tuple.variables[0].type
			ok_type := tuple.Tuple.variables[1].type

			ta := &ue_expr.TypeAssertion
			type := checker.type_of_expr(ue_expr)
			assert(!checker.is_type_tuple(type))

			e := lb_build_expr(p, ta.expr)
			if p.current == nil || p.current.terminated do return {type = tv.type}
			t := checker.type_deref(e.type)
			if checker.is_type_union(t) {
				v := e
				if !checker.is_type_pointer(v.type) {
					v = lb_address_from_load_or_generate_local(p, v)
				}
				src_type := checker.type_deref(v.type)
				dst_type := type
				vt := checker.type_info_variant_shim_type(src_type, dst_type)

				src_tag, dst_tag: lbValue
				if checker.is_type_union_maybe_pointer(src_type) {
					src_tag = lb_emit_comp_against_nil(p, checker.Token_NotEq, v)
					dst_tag = lb_const_int(p, checker.t_bool, 1)
				} else {
					src_tag = lb_emit_load_ptr(p, lb_emit_union_tag_ptr(p, v))
					index := checker.union_variant_index_checked(
						src_type,
						vt if vt != nil else dst_type,
					)
					dst_tag = lb_const_int(p, checker.union_tag_type(src_type), index)
				}

				ok := lb_emit_comp(p, checker.Token_CmpEq, src_tag, dst_tag)

				data_ptr: lbValue
				if vt != nil {
					data_ptr = lb_emit_conv(
						p,
						lb_emit_load_ptr(p, lb_emit_union_variant_ptr(p, v, vt)),
						ptr_type,
					)
				} else {
					data_ptr = lb_emit_conv(p, v, ptr_type)
				}
				res := lb_add_local_generated(p, tuple, true)
				res_ptr := lb_addr_get_ptr(p, res)
				gep0 := lb_emit_struct_ep(p, res_ptr, 0)
				gep1 := lb_emit_struct_ep(p, res_ptr, 1)
				lb_addr_store(
					p,
					{node = gep0.node, type = checker.type_deref(gep0.type)},
					lb_emit_select(p, ok, data_ptr, lb_emit_const_nil(p, ptr_type)),
				)
				lb_addr_store(
					p,
					{node = gep1.node, type = checker.type_deref(gep1.type)},
					lb_emit_conv(p, ok, ok_type),
				)
				return lb_addr_load(p, res)
			} else if checker.is_type_any(t) {
				v := e
				if checker.is_type_pointer(v.type) {
					v = lb_addr_load(p, {node = v.node, type = t})
				}

				data_ptr := lb_emit_conv(p, lb_emit_struct_ev(p, v, 0), ptr_type)
				any_id := lb_emit_struct_ev(p, v, 1)
				id := lb_const_int(p, checker.t_typeid, transmute(i64)lb_typeid(type))

				ok := lb_emit_comp(p, checker.Token_CmpEq, any_id, id)

				res := lb_add_local_generated(p, tuple, false)
				res_ptr := lb_addr_get_ptr(p, res)
				gep0 := lb_emit_struct_ep(p, res_ptr, 0)
				gep1 := lb_emit_struct_ep(p, res_ptr, 1)
				lb_addr_store(
					p,
					{node = gep0.node, type = checker.type_deref(gep0.type)},
					lb_emit_select(p, ok, data_ptr, lb_emit_const_nil(p, ptr_type)),
				)
				lb_addr_store(
					p,
					{node = gep1.node, type = checker.type_deref(gep1.type)},
					lb_emit_conv(p, ok, ok_type),
				)
				return lb_addr_load(p, res)
			} else {
				fmt.panicf(
					"TODO(bill): type assertion %s",
					strings.to_string(checker.type_to_string(type)),
				)
			}

		} else {
			assert(checker.is_type_pointer(tv.type))

			ta := &ue_expr.TypeAssertion
			pos := checker.ast_token(expr).pos
			type := checker.type_of_expr(ue_expr)
			assert(!checker.is_type_tuple(type))

			do_type_check := true
			if checker.build_context.no_type_assert {
				feature_flags := lb_get_file_feature_flags(p, ue_expr)
				if (feature_flags & checker.OptInFeatureFlag_ForceTypeAssert) == 0 {
					do_type_check = false
				}

			} else if (p.state_flags & checker.StateFlag_no_type_assert) != 0 {
				do_type_check = false
			}

			e := lb_build_expr(p, ta.expr)
			t := checker.type_deref(e.type)
			if checker.is_type_union(t) {
				v := e
				if !checker.is_type_pointer(v.type) {
					v = lb_address_from_load_or_generate_local(p, v)
				}
				src_type := checker.type_deref(v.type)
				dst_type := type
				vt := checker.type_info_variant_shim_type(src_type, dst_type)

				if do_type_check {
					src_tag, dst_tag: lbValue
					if checker.is_type_union_maybe_pointer(src_type) {
						src_tag = lb_emit_comp_against_nil(p, checker.Token_NotEq, v)
						dst_tag = lb_const_int(p, checker.t_bool, 1)
					} else {
						src_tag = lb_emit_load_ptr(p, lb_emit_union_tag_ptr(p, v))
						index := checker.union_variant_index_checked(
							src_type,
							vt if vt != nil else dst_type,
						)
						dst_tag = lb_const_int(p, checker.union_tag_type(src_type), index)
					}

					arg_count := 6
					if checker.build_context.no_rtti {
						arg_count = 4
					}

					ok := lb_emit_comp(p, checker.Token_CmpEq, src_tag, dst_tag)
					args := make(
						[dynamic]lbValue,
						arg_count,
						allocator = checker.permanent_allocator(),
					)
					args[0] = ok

					pos_args := slice.into_dynamic(args[1:])
					resize(&pos_args, len(args) - 1)
					lb_set_file_line_col(p, pos_args, pos)

					if !checker.build_context.no_rtti {
						args[4] = lb_const_int(
							p,
							checker.t_typeid,
							transmute(i64)lb_typeid(src_type),
						)
						args[5] = lb_const_int(
							p,
							checker.t_typeid,
							transmute(i64)lb_typeid(vt if vt != nil else dst_type),
						)
					}

					name: cstring = "type_assertion_check_contextless"
					if len(p.context_stack) > 0 {
						name = "type_assertion_check_with_context"
					}
					lb_emit_runtime_call(p, name, args[:])
				}

				data_ptr := v
				if vt != nil {
					data_ptr = lb_emit_load_ptr(p, lb_emit_union_variant_ptr(p, v, vt))
				}
				return lb_emit_conv(p, data_ptr, tv.type)
			} else if checker.is_type_any(t) {
				v := e
				if checker.is_type_pointer(v.type) {
					v = lb_addr_load(p, {node = v.node, type = t})
				}
				data_ptr := lb_emit_struct_ev(p, v, 0)
				if do_type_check {
					assert(!checker.build_context.no_rtti)

					any_id := lb_emit_struct_ev(p, v, 1)

					arg_count := 6
					if checker.build_context.no_rtti {
						arg_count = 4
					}

					id := lb_const_int(
						p,
						checker.t_typeid,
						transmute(i64)lb_typeid(type),
					)
					ok := lb_emit_comp(p, checker.Token_CmpEq, any_id, id)
					args := make(
						[dynamic]lbValue,
						arg_count,
						allocator = checker.permanent_allocator(),
					)
					args[0] = ok

					pos_args := slice.into_dynamic(args[1:])
					resize(&pos_args, len(args) - 1)
					lb_set_file_line_col(p, pos_args, pos)

					if !checker.build_context.no_rtti {
						args[4] = any_id
						args[5] = id
					}

					name: cstring = "type_assertion_check_contextless"
					if len(p.context_stack) > 0 {
						name = "type_assertion_check_with_context"
					}
					lb_emit_runtime_call(p, name, args[:])
				}

				return lb_emit_conv(p, data_ptr, tv.type)
			} else {
				fmt.panicf(
					"TODO(bill): type assertion %s",
					strings.to_string(checker.type_to_string(type)),
				)
			}
		}
	}

	return lb_build_addr_ptr(p, ue.expr)
}

// 4673–4731
lb_build_expr :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbValue {
	if p.current == nil || p.current.terminated do return {type = checker.type_of_expr(expr)}

	prev_expr := p.curr_expr
	p.curr_expr = expr
	defer p.curr_expr = prev_expr

	prev_state_flags := p.state_flags
	defer p.state_flags = prev_state_flags

	if expr.state_flags != 0 {
		in_ := expr.state_flags
		out := p.state_flags

		if (in_ & checker.StateFlag_bounds_check) != 0 {
			out |= checker.StateFlag_bounds_check
			out &~= checker.StateFlag_no_bounds_check
		} else if (in_ & checker.StateFlag_no_bounds_check) != 0 {
			out |= checker.StateFlag_no_bounds_check
			out &~= checker.StateFlag_bounds_check
		}

		if (in_ & checker.StateFlag_type_assert) != 0 {
			out |= checker.StateFlag_type_assert
			out &~= checker.StateFlag_no_type_assert
		} else if (in_ & checker.StateFlag_no_type_assert) != 0 {
			out |= checker.StateFlag_no_type_assert
			out &~= checker.StateFlag_type_assert
		}

		p.state_flags = out
	}

	copy_ := checker.map_get(&p.range_snapshot_bases, expr)
	if copy_ != nil {
		return lb_addr_load(p, copy_^)
	}

	// IMPORTANT NOTE(bill):
	// Selector Call Expressions (foo->bar(...))
	// must only evaluate `foo` once as it gets transformed into
	// `foo.bar(foo, ...)`
	// And if `foo` is a procedure call or something more complex, storing the value
	// once is a very good idea
	// If a stored value is found, it must be removed from the cache
	if (expr.state_flags & checker.StateFlag_SelectorCallExpr) != 0 {
		pp := checker.map_get(&p.selector_values, expr)
		if pp != nil {
			res := pp^
			checker.map_remove(&p.selector_values, expr)
			return res
		}
		pa := checker.map_get(&p.selector_addr, expr)
		if pa != nil {
			res := pa^
			checker.map_remove(&p.selector_addr, expr)
			return lb_addr_load(p, res)
		}
	}
	res := lb_build_expr_internal(p, expr)
	if p.current == nil || p.current.terminated do return {type = checker.type_of_expr(expr)}
	if res.node == 0 && res.static_value != nil {
		res = lb_materialize_static_value(p, res)
	}
	if (expr.state_flags & checker.StateFlag_SelectorCallExpr) != 0 {
		if res.is_address {
			res = lb_snapshot_value(p, res)
		}
		context.allocator = p.allocator
		checker.map_set(&p.selector_values, expr, res)
	}
	return res
}

// 4733–5090
lb_build_expr_internal :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbValue {
	m := p.module

	expr := checker.unparen_expr(expr)

	expr_pos := checker.ast_token(expr).pos
	tv := checker.type_and_value_of_expr(expr)
	type := checker.type_of_expr(expr)
	if tv.mode == checker.Addressing_Invalid {
		fmt.panicf(
			"invalid expression '%s' (tv.mode = %d, tv.type = %s) @ %s\n Current Proc: %s : %s",
			strings.to_string(checker.expr_to_string(expr)),
			i32(tv.mode),
			strings.to_string(checker.type_to_string(tv.type)),
			checker.token_pos_to_string(expr_pos),
			p.name,
			strings.to_string(checker.type_to_string(p.type)),
		)
	}

	if tv.value.kind != checker.ExactValue_Invalid {
		// NOTE(bill): Short on constant values
		return lb_emit_const_value(
			p,
			type,
			tv.value,
			LB_CONST_CONTEXT_DEFAULT_ALLOW_LOCAL,
		)
	} else if tv.mode == checker.Addressing_Type {
		// NOTE(bill, 2023-01-16): is this correct? I hope so at least
		return lb_const_int(p, checker.t_typeid, transmute(i64)lb_typeid(tv.type))
	}

	#partial switch expr.kind {
	case checker.Ast_BasicLit:
		bl := &expr.BasicLit
		if type != nil &&
		   type.kind == checker.Type_Named &&
		   type.Named.name == "Error" {
			e := type.Named.type_name
			if e.pkg != nil && e.pkg.name == "os" {
				return lb_emit_const_nil(p, type)
			}
		}
		pos := bl.token.pos
		fmt.panicf(
			"Non-constant basic literal %s - %s (%s)",
			checker.token_pos_to_string(pos),
			checker.token_strings[bl.token.kind],
			strings.to_string(checker.type_to_string(type)),
		)

	case checker.Ast_BasicDirective:
		bd := &expr.BasicDirective
		pos := bd.token.pos
		name := bd.name.string
		if name == "branch_location" {
			assert(p.uses_branch_location)
			proc_name := p.entity.token.string
			return lb_emit_source_code_location_as_global(
				p,
				proc_name,
				p.branch_location_pos,
			)
		}
		fmt.panicf(
			"Non-constant basic literal %s - %s",
			checker.token_pos_to_string(pos),
			name,
		)

	case checker.Ast_Implicit:
		return lb_addr_load(p, lb_build_addr(p, expr))

	case checker.Ast_Uninit:
		res: lbValue
		if checker.is_type_untyped(type) {
			res.node = 0
			res.type = checker.t_untyped_uninit
		} else {
			res = lb_emit_const_undef(p, type)
		}
		return res

	case checker.Ast_Ident:
		e := checker.entity_from_expr(expr)
		e = checker.strip_entity_wrapping(e)

		if e == nil {
			fmt.panicf(
				"%s in %s %p",
				strings.to_string(checker.expr_to_string(expr)),
				p.name,
				expr,
			)
		}
		if e.kind == checker.Entity_Builtin {
			token := checker.ast_token(expr)
			fmt.panicf(
				"TODO(bill): lb_build_expr Entity_Builtin '%s'\n\t at %s",
				checker.builtin_procs[e.Builtin.id].name,
				checker.token_pos_to_string(token.pos),
			)
		} else if e.kind == checker.Entity_Nil {
			res: lbValue
			res.node = 0
			res.type = e.type
			return res
		}
		assert(e.kind != checker.Entity_ProcGroup)

		return lb_find_ident(p, m, e, expr)

	case checker.Ast_DerefExpr:
		return lb_addr_load(p, lb_build_addr(p, expr))

	case checker.Ast_SelectorExpr:
		se := &expr.SelectorExpr
		tav := checker.type_and_value_of_expr(expr)
		assert(tav.mode != checker.Addressing_Invalid)
		if se.is_soa_column {
			return lb_build_soa_column(p, expr)
		}
		if se.is_soa_split_view {
			return lb_build_soa_split_view(p, expr)
		}
		return lb_addr_load(p, lb_build_addr(p, expr))

	case checker.Ast_ImplicitSelectorExpr:
		tav := checker.type_and_value_of_expr(expr)
		assert(tav.mode == checker.Addressing_Constant)

		return lb_emit_const_value(
			p,
			type,
			tv.value,
			LB_CONST_CONTEXT_DEFAULT_ALLOW_LOCAL,
		)

	case checker.Ast_SelectorCallExpr:
		se := &expr.SelectorCallExpr
		assert(se.modified_call)
		return lb_build_call_expr(p, se.call)

	case checker.Ast_TernaryIfExpr:
		te := &expr.TernaryIfExpr
		assert(te.y != nil)
		type := checker.default_type(checker.type_of_expr(expr))
		if lb_type_is_address(type) {
			// NOTE(bill): A large aggregate needs to be selected through memory
			// as instruction selection splits a `phi` or `select` of it per field
			res := lb_add_local_generated(p, type, false)

			then := lb_create_block(p, "if.then")
			done := lb_create_block(p, "if.done")
			else_ := lb_create_block(p, "if.else")

			lb_build_cond(p, te.cond, then, else_)
			if len(then.incoming) == 0 && len(else_.incoming) == 0 do return {type = type}
			lb_start_block(p, then)
			x := lb_build_expr(p, te.x)
			if p.current != nil && !p.current.terminated {
				lb_addr_store(p, res, lb_emit_conv(p, x, type))
				lb_emit_jump(p, done)
			}

			lb_start_block(p, else_)
			y := lb_build_expr(p, te.y)
			if p.current != nil && !p.current.terminated {
				lb_addr_store(p, res, lb_emit_conv(p, y, type))
				lb_emit_jump(p, done)
			}

			if len(done.incoming) == 0 do return {type = type}
			lb_start_block(p, done)
			return lb_addr_load(p, res)
		}
		if lb_is_expr_trivial(te.x) && lb_is_expr_trivial(te.y) {
			cond := lb_build_expr(p, te.cond)
			if p.current == nil || p.current.terminated do return {type = type}
			x := lb_build_expr(p, te.x)
			if p.current == nil || p.current.terminated do return {type = type}
			x = lb_emit_conv(p, x, type)
			y := lb_build_expr(p, te.y)
			if p.current == nil || p.current.terminated do return {type = type}
			y = lb_emit_conv(p, y, type)
			return lb_emit_select(p, cond, x, y)
		}

		incoming_values: [2]lbValue
		incoming_edges: [2]^lbEdge

		then := lb_create_block(p, "if.then")
		done := lb_create_block(p, "if.done") // NOTE(bill): Append later
		else_ := lb_create_block(p, "if.else")

		lb_build_cond(p, te.cond, then, else_)
		if len(then.incoming) == 0 && len(else_.incoming) == 0 do return {type = type}
		lb_start_block(p, then)

		x := lb_build_expr(p, te.x)
		if p.current != nil && !p.current.terminated {
			incoming_values[0] = lb_emit_conv(p, x, type)
			// A union constant is built as an anonymous packed struct, which a phi cannot accept
			// alongside the named type it results in, even though the two are laid out identically
			// E2 carries unions through the shared storage above.
			incoming_edges[0] = lb_emit_jump(p, done)
		}
		lb_start_block(p, else_)

		y := lb_build_expr(p, te.y)
		if p.current != nil && !p.current.terminated {
			incoming_values[1] = lb_emit_conv(p, y, type)
			incoming_edges[1] = lb_emit_jump(p, done)
		}
		if len(done.incoming) == 0 do return {type = type}
		lb_start_block(p, done)

		res := lb_create_phi(p, "", type)
		for edge, i in incoming_edges {
			if edge != nil {
				lb_add_phi_incoming(res, edge, incoming_values[i])
			}
		}

		return res.value

	case checker.Ast_TernaryWhenExpr:
		te := &expr.TernaryWhenExpr
		tav := checker.type_and_value_of_expr(te.cond)
		assert(tav.mode == checker.Addressing_Constant)
		assert(tav.value.kind == checker.ExactValue_Bool)
		if tav.value.value_bool {
			return lb_build_expr(p, te.x)
		} else {
			return lb_build_expr(p, te.y)
		}

	case checker.Ast_OrElseExpr:
		oe := &expr.OrElseExpr
		return lb_emit_or_else(p, oe.x, oe.y, tv)

	case checker.Ast_OrReturnExpr:
		oe := &expr.OrReturnExpr
		return lb_emit_or_return(p, oe.expr, tv)

	case checker.Ast_OrBranchExpr:
		be := &expr.OrBranchExpr
		block: ^lbBlock

		if be.label != nil {
			bb := lb_lookup_branch_blocks(p, be.label)
			#partial switch be.token.kind {
			case checker.Token_or_break:
				block = bb.break_
			case checker.Token_or_continue:
				block = bb.continue_
			}
		} else {
			for t := p.target_list; t != nil && block == nil; t = t.prev {
				if t.is_block {
					continue
				}

				#partial switch be.token.kind {
				case checker.Token_or_break:
					block = t.break_
				case checker.Token_or_continue:
					block = t.continue_
				}
			}
		}

		assert(block != nil)

		lhs, rhs: lbValue
		lb_emit_try_lhs_rhs(p, be.expr, tv, &lhs, &rhs)
		type := checker.default_type(tv.type)
		if p.current == nil || p.current.terminated do return {type = type}
		if lhs.node != 0 {
			lhs = lb_emit_conv(p, lhs, type)
		} else if type != nil && type != checker.t_invalid {
			lhs = lb_emit_const_nil(p, type)
		}

		then := lb_create_block(p, "or_branch.then")
		else_ := lb_create_block(p, "or_branch.else")

		lb_emit_if(p, lb_emit_try_has_value(p, rhs), then, else_)
		lb_start_block(p, else_)
		lb_emit_defer_stmts(p, lbDeferExit_Branch, block, expr)
		lb_emit_jump(p, block)
		lb_start_block(p, then)

		return lhs

	case checker.Ast_TypeAssertion:
		ta := &expr.TypeAssertion
		pos := checker.ast_token(expr).pos
		e := lb_build_expr(p, ta.expr)
		if p.current == nil || p.current.terminated do return {type = type}
		t := checker.type_deref(e.type)
		if checker.is_type_union(t) {
			if ta.ignores[0] {
				// NOTE(bill): This is not needed for optimization levels other than 0
				return lb_emit_union_cast_only_ok_check(p, e, type, pos)
			}
			return lb_emit_union_cast(p, e, type, pos)
		} else if checker.is_type_any(t) {
			return lb_emit_any_cast(p, e, type, pos)
		} else {
			fmt.panicf(
				"TODO(bill): type assertion %s",
				strings.to_string(checker.type_to_string(e.type)),
			)
		}

	case checker.Ast_TypeCast:
		tc := &expr.TypeCast
		e := lb_build_expr(p, tc.expr)
		if p.current == nil || p.current.terminated do return {type = type}
		#partial switch tc.token.kind {
		case checker.Token_cast:
			return lb_emit_conv(p, e, type)
		case checker.Token_transmute:
			return lb_emit_transmute(p, e, type)
		}
		panic("Invalid AST TypeCast")

	case checker.Ast_AutoCast:
		ac := &expr.AutoCast
		value := lb_build_expr(p, ac.expr)
		if p.current == nil || p.current.terminated do return {type = type}
		return lb_emit_conv(p, value, type)

	case checker.Ast_UnaryExpr:
		ue := &expr.UnaryExpr
		#partial switch ue.op.kind {
		case checker.Token_And:
			return lb_build_unary_and(p, expr)
		case checker.Token_MulMul:
			val := lb_build_expr(p, ue.expr)
			if p.current == nil || p.current.terminated do return {type = type}
			return lb_expand_values(p, val, type)
		case:
			v := lb_build_expr(p, ue.expr)
			if p.current == nil || p.current.terminated do return {type = type}
			return lb_emit_unary_arith(p, ue.op.kind, v, type)
		}

	case checker.Ast_BinaryExpr:
		return lb_build_binary_expr(p, expr)

	case checker.Ast_ProcLit:
		return lb_generate_anonymous_proc_lit(m, expr, p)

	case checker.Ast_CompoundLit:
		addr := lb_build_addr(p, expr)
		if lb_is_alloca_addr(p, addr) {
			context.allocator = p.allocator
			p.compound_locals[expr] = addr
		}
		return lb_addr_load(p, addr)

	case checker.Ast_CallExpr:
		return lb_build_call_expr(p, expr)

	case checker.Ast_SliceExpr:
		se := &expr.SliceExpr
		if checker.is_type_slice(checker.type_of_expr(se.expr)) {
			// NOTE(bill): Quick optimization
			if se.high == nil &&
			   (se.low == nil || lb_is_expr_constant_zero(se.low)) {
				return lb_build_expr(p, se.expr)
			}
		}
		{
			src_type := checker.base_type(checker.type_of_expr(se.expr))
			if checker.is_type_pointer(src_type) {
				src_type = checker.base_type(checker.type_deref(src_type))
			}

			if checker.is_type_slice(src_type) ||
			   checker.is_type_dynamic_array(src_type) ||
			   checker.is_type_string(src_type) ||
			   checker.is_type_string16(src_type) {
				return lb_build_slice_expr_value(p, expr)
			}

			if checker.is_type_multi_pointer(src_type) && se.high != nil {
				return lb_build_slice_expr_value(p, expr)
			}
		}

		return lb_addr_load(p, lb_build_addr(p, expr))

	case checker.Ast_IndexExpr:
		return lb_addr_load(p, lb_build_addr(p, expr))

	case checker.Ast_MatrixIndexExpr:
		return lb_addr_load(p, lb_build_addr(p, expr))
	}

	fmt.panicf("lb_build_expr: %s", checker.ast_strings[expr.kind])
}

// 5092–5094
lb_get_soa_variable_addr :: proc(
	p: ^lbProcedure,
	e: ^checker.Entity,
) -> lbAddr {
	return checker.map_must_get(&p.soa_values, e)^
}

// 5097–5133
// The field along `sel` of the #soa element `addr`, an lbAddr_SoaVariable again for a `#soa_split` field's value
lb_addr_soa_variable_select :: proc(
	p: ^lbProcedure,
	addr: lbAddr,
	sel: ^checker.Selection,
) -> lbAddr {
	assert(addr.kind == lbAddr_SoaVariable)
	addr := addr
	column := addr.soa.column
	depth: int
	if split := checker.soa_split_select(
		lb_soa_variable_elem_type(addr),
		sel^,
		&depth,
		&column,
	); split != nil {
		addr.soa.column = column
		addr.soa.elem = split
		return addr
	}
	sub_sel := sel^
	sub_sel.index = checker.sub_selection(sel^, depth).index

	container := lbValue {
		node = addr.node,
		type = checker.alloc_type_pointer(lb_addr_type(addr)),
	}
	arr := lb_emit_struct_ep(p, container, column)

	t := checker.base_type(checker.type_deref(container.type))
	assert(checker.is_type_soa_struct(t))

	if addr.soa.index_expr != nil &&
	   (!lb_is_const(addr.soa.index) ||
			   t.Struct.soa_kind != checker.StructSoa_Fixed) {
		len := lb_soa_struct_len(p, container)
		lb_emit_bounds_check(
			p,
			checker.ast_token(addr.soa.index_expr),
			addr.soa.index,
			len,
		)
	}

	item: lbValue
	if checker.soa_has_inline_fields(t) {
		item = lb_emit_array_ep(p, arr, addr.soa.index)
	} else {
		item = lb_emit_ptr_offset(p, lb_emit_load_ptr(p, arr), addr.soa.index)
	}

	// make sure it's ^T and not [^]T
	item.type = checker.alloc_type_multi_pointer_to_pointer(item.type)
	if len(sub_sel.index) > 0 {
		item = lb_emit_deep_field_gep(p, item, sub_sel)
	}
	return {node = item.node, type = checker.type_deref(item.type)}
}

// 5136–5149
// A `#soa_split` field's value reached through `using` on an #soa element
lb_get_soa_split_using_variable :: proc(
	p: ^lbProcedure,
	e: ^checker.Entity,
) -> lbAddr {
	parent := e.using_parent
	sel := checker.lookup_field(
		parent.type,
		checker.entity_interned_name(e),
		false,
	)

	addr: lbAddr
	pv := checker.map_get(&p.values, parent)
	symbol, has_symbol := lb_lookup_entity_symbol(p.module, parent)
	if pv == nil &&
	   !has_symbol &&
	   sync.atomic_load(&parent.flags) & checker.EntityFlag_SoaPtrField != 0 {
		addr = lb_get_soa_variable_addr(p, parent)
	} else {
		ptr: lbValue
		if pv != nil {
			ptr = pv^
		} else if has_symbol {
			ptr = lb_emit_symbol_value(p, symbol)
		} else {
			ptr = lb_build_addr_ptr(p, e.using_expr)
		}
		soa_ptr := lb_addr_load(
			p,
			{node = ptr.node, type = checker.type_deref(ptr.type)},
		)
		addr = lb_addr_soa_variable_from_soa_ptr(p, soa_ptr)
	}
	return lb_addr_soa_variable_select(p, addr, &sel)
}

// 5150–5189
lb_get_using_variable :: proc(p: ^lbProcedure, e: ^checker.Entity) -> lbValue {
	assert(
		e.kind == checker.Entity_Variable &&
		sync.atomic_load(&e.flags) & checker.EntityFlag_Using != 0,
	)
	interned := checker.entity_interned_name(e)
	parent := e.using_parent
	sel := checker.lookup_field(parent.type, interned, false)
	assert(sel.entity != nil)
	pv := checker.map_get(&p.values, parent)
	symbol, has_symbol := lb_lookup_entity_symbol(p.module, parent)

	v: lbValue

	is_soa := false
	if pv == nil &&
	   !has_symbol &&
	   sync.atomic_load(&parent.flags) & checker.EntityFlag_SoaPtrField != 0 {
		is_soa = true
		// NOTE(bill): using SOA value (probably from for-in statement)
		parent_addr := lb_get_soa_variable_addr(p, parent)
		// the element has no single address, so make a soa pointer for lb_emit_deep_field_gep
		v = lb_address_from_load_or_generate_local(
			p,
			lb_soa_variable_make_pointer(p, parent_addr),
		)
	} else if pv != nil {
		v = pv^
	} else if has_symbol {
		v = lb_emit_symbol_value(p, symbol)
	} else {
		assert(e.using_expr != nil, e.token.string)
		v = lb_build_addr_ptr(p, e.using_expr)
	}
	if p.current == nil || p.current.terminated {
		return {type = checker.alloc_type_pointer(e.type)}
	}
	assert(v.node != 0)
	if !is_soa && parent.type != checker.type_deref(v.type) {
		fmt.panicf(
			"%s %s",
			strings.to_string(checker.type_to_string(parent.type)),
			strings.to_string(checker.type_to_string(v.type)),
		)
	}
	ptr: lbValue
	if sync.atomic_load(&sel.entity.flags) & checker.EntityFlag_SoaPtrField != 0 &&
	   checker.is_type_slice(e.type) {
		ptr = lb_address_from_load_or_generate_local(
			p,
			lb_soa_column(p, v, &sel, e.type),
		)
	} else {
		ptr = lb_emit_deep_field_gep(p, v, sel)
	}
	return ptr
}

// 5193–5235
lb_build_addr_from_entity :: proc(
	p: ^lbProcedure,
	e: ^checker.Entity,
	expr: ^checker.Ast,
) -> lbAddr {
	assert(e != nil)
	if e.kind == checker.Entity_Constant {
		t := checker.default_type(checker.type_of_expr(expr))
		return lb_emit_const_address(
			p,
			t,
			e.Constant.value,
			LB_CONST_CONTEXT_DEFAULT_NO_LOCAL,
		)
	}

	v: lbValue
	found := checker.map_get(&p.values, e)
	if found != nil {
		v = found^
	} else if symbol, has_symbol := lb_lookup_entity_symbol(p.module, e); has_symbol {
		v = lb_emit_symbol_value(p, symbol)
	} else if e.kind == checker.Entity_Variable &&
	   sync.atomic_load(&e.flags) & checker.EntityFlag_Using != 0 {
		if checker.is_soa_split_using_variable(e) {
			return lb_get_soa_split_using_variable(p, e)
		}
		// NOTE(bill): Calculate the using variable every time
		v = lb_get_using_variable(p, e)
	} else if sync.atomic_load(&e.flags) & checker.EntityFlag_SoaPtrField != 0 {
		return lb_get_soa_variable_addr(p, e)
	}

	if p.current == nil || p.current.terminated {
		return {type = e.type}
	}
	if v.node == 0 {
		symbol := lb_find_symbol_from_entity(p.module, e)
		v = lb_emit_symbol_value(p, symbol)

		// error(expr, "%.*s Unknown value: %.*s, entity: %p %.*s",
		//       LIT(p->name),
		//       LIT(e->token.string), e, LIT(entity_strings[e->kind]));
		// GB_PANIC("Unknown value");
	}

	if checker.is_type_proc(v.type) {
		// A text symbol points to code, not to storage containing a procedure value.
		v = lb_address_from_load_or_generate_local(p, v)
	}
	return {node = v.node, type = checker.type_deref(v.type)}
}

// 5237–5278
lb_build_array_swizzle_addr :: proc(
	p: ^lbProcedure,
	ce: ^checker.AstCallExpr,
	tv: ^checker.TypeAndValue,
) -> lbAddr {
	index_count := len(ce.args) - 1
	addr := lb_build_addr(p, ce.args[0])
	if index_count == 0 {
		return addr
	}
	if addr.kind != lbAddr_SoaVariable {
		type := checker.base_type(lb_addr_type(addr))
		assert(type.kind == checker.Type_Array)
		count := type.Array.count
		if count <= 4 && index_count <= 4 {
			indices: [4]u8
			index_count: u8
			for i in 1 ..< len(ce.args) {
				tv := checker.type_and_value_of_expr(ce.args[i])
				assert(checker.is_type_integer(tv.type))
				assert(tv.value.kind == checker.ExactValue_Integer)

				src_index := checker.big_int_to_i64(&tv.value.value_integer)
				indices[index_count] = u8(src_index)
				index_count += 1
			}
			return lb_addr_swizzle(
				lb_addr_get_ptr(p, addr),
				tv.type,
				index_count,
				indices,
			)
		}
	}
	indices := checker.permanent_slice_make(i32, len(ce.args) - 1)
	index_index := 0
	for i in 1 ..< len(ce.args) {
		tv := checker.type_and_value_of_expr(ce.args[i])
		assert(checker.is_type_integer(tv.type))
		assert(tv.value.kind == checker.ExactValue_Integer)

		src_index := checker.big_int_to_i64(&tv.value.value_integer)
		indices[index_index] = i32(src_index)
		index_index += 1
	}
	if addr.kind == lbAddr_SoaVariable {
		for &index in indices {
			index += addr.soa.column
		}
		container := lbValue {
			node = addr.node,
			type = checker.alloc_type_pointer(lb_addr_type(addr)),
		}
		return lb_addr_swizzle_soa(
			container,
			addr.soa.index,
			addr.soa.index_expr,
			tv.type,
			indices,
		)
	}
	return lb_addr_swizzle_large(lb_addr_get_ptr(p, addr), tv.type, indices)
}

// 5282–5310
lb_build_addr :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbAddr {
	expr := checker.unparen_expr(expr)
	if p.current == nil || p.current.terminated do return {type = checker.type_of_expr(expr)}

	prev_expr := p.curr_expr
	p.curr_expr = expr
	defer p.curr_expr = prev_expr

	copy := checker.map_get(&p.range_snapshot_bases, expr)
	if copy != nil {
		return copy^
	}

	// IMPORTANT NOTE(bill):
	// Selector Call Expressions (foo->bar(...))
	// must only evaluate `foo` once as it gets transformed into
	// `foo.bar(foo, ...)`
	// And if `foo` is a procedure call or something more complex, storing the value
	// once is a very good idea
	// If a stored value is found, it must be removed from the cache
	if expr.state_flags & checker.StateFlag_SelectorCallExpr != 0 {
		pp := checker.map_get(&p.selector_addr, expr)
		if pp != nil {
			res := pp^
			checker.map_remove(&p.selector_addr, expr)
			return res
		}
	}
	addr := lb_build_addr_internal(p, expr)
	if p.current == nil || p.current.terminated do return {type = checker.type_of_expr(expr)}
	if expr.state_flags & checker.StateFlag_SelectorCallExpr != 0 {
		checker.map_set(&p.selector_addr, expr, addr)
	}
	return addr
}

// 5312–5443
lb_build_addr_compound_lit_populate :: proc(
	p: ^lbProcedure,
	elems: []^checker.Ast,
	temp_data: ^[dynamic]lbCompoundLitElemTempData,
	compound_type: ^Type,
) {
	bt := checker.base_type(compound_type)
	et: ^Type
	#partial switch bt.kind {
	case checker.Type_Array:
		et = bt.Array.elem
	case checker.Type_EnumeratedArray:
		et = bt.EnumeratedArray.elem
	case checker.Type_Slice:
		et = bt.Slice.elem
	case checker.Type_BitSet:
		et = bt.BitSet.elem
	case checker.Type_DynamicArray:
		et = bt.DynamicArray.elem
	case checker.Type_SimdVector:
		et = bt.SimdVector.elem
	case checker.Type_Matrix:
		et = bt.Matrix.elem
	case checker.Type_FixedCapacityDynamicArray:
		et = bt.FixedCapacityDynamicArray.elem
	case checker.Type_Struct:
		if checker.soa_has_inline_fields(bt) {
			et = bt.Struct.soa_elem
		}
	}
	assert(et != nil)

	// NOTE(bill): Constant elements were already stored with the rest of the constant, except for these
	store_constants :=
		bt.kind == checker.Type_DynamicArray ||
		(bt.kind == checker.Type_Struct &&
				bt.Struct.soa_kind == checker.StructSoa_FixedCapacityDynamic)

	elem_index: i64
	// NOTE(bill): Separate value, gep, store into their own chunks
	for elem in elems {
		if elem.kind == checker.Ast_FieldValue {
			fv := &elem.FieldValue
			if !store_constants && lb_is_elem_const(fv.value, et) {
				continue
			}
			if checker.is_ast_range(fv.field) {
				assert(fv.field.kind == checker.Ast_BinaryExpr)
				ie := &fv.field.BinaryExpr
				lo_tav := checker.type_and_value_of_expr(ie.left)
				hi_tav := checker.type_and_value_of_expr(ie.right)
				assert(lo_tav.mode == checker.Addressing_Constant)
				assert(hi_tav.mode == checker.Addressing_Constant)

				op := ie.op.kind
				lo := checker.exact_value_to_i64(lo_tav.value)
				hi := checker.exact_value_to_i64(hi_tav.value)
				if op != checker.Token_RangeHalf {
					hi += 1
				}

				value := lb_emit_conv(p, lb_build_expr(p, fv.value), et)
				if value.is_address {
					value = lb_snapshot_value(p, value)
				}

				assert(hi - lo > 0)

				if bt.kind == checker.Type_Matrix {
					for k in lo ..< hi {
						data: lbCompoundLitElemTempData
						data.value = value

						data.elem_index = checker.matrix_row_major_index_to_offset(bt, k)
						append(temp_data, data)
					}
				} else {
					MAX_ELEMENT_AMOUNT :: 32
					if hi - lo <= MAX_ELEMENT_AMOUNT {
						for k in lo ..< hi {
							data: lbCompoundLitElemTempData
							data.value = value
							data.elem_index = k
							append(temp_data, data)
						}
					} else {
						data: lbCompoundLitElemTempData
						data.value = value
						data.elem_index = lo
						data.elem_length = hi - lo
						append(temp_data, data)
					}
				}
			} else {
				tav := checker.type_and_value_of_expr(fv.field)
				assert(tav.mode == checker.Addressing_Constant)
				index := checker.exact_value_to_i64(tav.value)

				value := lb_emit_conv(p, lb_build_expr(p, fv.value), et)
				assert(!checker.is_type_tuple(value.type))
				if value.is_address {
					value = lb_snapshot_value(p, value)
				}

				data: lbCompoundLitElemTempData
				data.value = value
				data.expr = fv.value
				if bt.kind == checker.Type_Matrix {
					data.elem_index = checker.matrix_row_major_index_to_offset(bt, index)
				} else {
					data.elem_index = index
				}
				append(temp_data, data)
			}

		} else {
			if !store_constants && lb_is_elem_const(elem, et) {
				elem_index += 1
				continue
			}

			field_expr := lb_build_expr(p, elem)

			if checker.is_type_tuple(field_expr.type) {
				tt := &field_expr.type.Tuple
				for _, jj in tt.variables {
					sub_field_expr := lb_emit_struct_ev(p, field_expr, i32(jj))
					ev := lb_emit_conv(p, sub_field_expr, et)
					if ev.is_address {
						ev = lb_snapshot_value(p, ev)
					}

					data: lbCompoundLitElemTempData
					data.value = ev
					if bt.kind == checker.Type_Matrix {
						data.elem_index = checker.matrix_row_major_index_to_offset(
							bt,
							elem_index,
						)
					} else {
						data.elem_index = elem_index
					}
					elem_index += 1
					append(temp_data, data)
				}
			} else {
				ev := lb_emit_conv(p, field_expr, et)
				if ev.is_address {
					ev = lb_snapshot_value(p, ev)
				}

				data: lbCompoundLitElemTempData
				data.value = ev
				if bt.kind == checker.Type_Matrix {
					data.elem_index = checker.matrix_row_major_index_to_offset(
						bt,
						elem_index,
					)
				} else {
					data.elem_index = elem_index
				}
				elem_index += 1
				append(temp_data, data)
			}
		}
	}
}

// 5444–5459
lb_build_addr_compound_lit_assign_array :: proc(
	p: ^lbProcedure,
	temp_data: [dynamic]lbCompoundLitElemTempData,
) {
	for td in temp_data {
		assert(td.value.node != 0)
		if td.elem_length > 0 {
			loop_data := lb_loop_start(p, int(td.elem_length), checker.t_i32)
			{
				dst := td.gep
				dst = lb_emit_ptr_offset(p, dst, loop_data.idx)
				lb_addr_store(
					p,
					{node = dst.node, type = checker.type_deref(dst.type, true)},
					td.value,
				)
			}
			lb_loop_end(p, loop_data)
		} else {
			lb_addr_store(
				p,
				{node = td.gep.node, type = checker.type_deref(td.gep.type, true)},
				td.value,
			)
		}
	}
}

// 5463–5485
// address of one component of an #soa container's array element, for soa[i][j] and for the
// same element reached through a for-in looping variable, v[j]
lb_build_addr_soa_elem_index :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	soa_addr: ^lbAddr,
	elem_type: ^Type,
) -> lbAddr {
	assert(expr.kind == checker.Ast_IndexExpr)
	ie := &expr.IndexExpr
	assert(soa_addr.kind == lbAddr_SoaVariable)
	if elem_type.kind != checker.Type_Array {
		fmt.panicf("%s", strings.to_string(checker.type_to_string(elem_type)))
	}

	// this is a no-op when the index is in range by construction, like in a for-in loop
	container := lbValue {
		node = soa_addr.node,
		type = checker.alloc_type_pointer(lb_addr_type(soa_addr^)),
	}
	lb_emit_soa_index_bounds_check(
		p,
		container,
		soa_addr.soa.index,
		soa_addr.soa.index_expr,
	)

	component_count := elem_type.Array.count

	index_tv := checker.type_and_value_of_expr(ie.index)
	if index_tv.mode == checker.Addressing_Constant &&
	   index_tv.value.kind == checker.ExactValue_Integer {
		component := checker.big_int_to_i64(&index_tv.value.value_integer)
		if component < 0 || component >= component_count {
			fmt.panicf("%s", strings.to_string(checker.expr_to_string(expr)))
		}
		return lb_addr_soa_field_elem(
			lb_soa_field_elem_ptr(
				p,
				container,
				soa_addr.soa.column + i32(component),
				soa_addr.soa.index,
			),
		)
	}

	// Note: a temp holding the whole element would be simpler but would not be an lvalue,
	// and writes go through here
	index := lb_emit_conv(p, lb_build_expr(p, ie.index), checker.t_int)
	lb_emit_bounds_check(
		p,
		checker.ast_token(ie.index),
		index,
		lb_const_int(p, checker.t_int, component_count),
	)
	return lb_addr_soa_field_elem(
		lb_soa_array_component_elem_ptr(p, soa_addr^, index, component_count),
	)
}

// 5488–5515
// `parent` points to what the column is selected from, along `sel`
lb_soa_column :: proc(
	p: ^lbProcedure,
	parent: lbValue,
	sel: ^checker.Selection,
	slice_type: ^Type,
) -> lbValue {
	assert(len(sel.index) > 0)
	column_index := sel.index[len(sel.index) - 1]

	soa_sel := sel^
	pop(&soa_sel.index)

	soa := parent
	if len(soa_sel.index) > 0 {
		soa = lb_emit_deep_field_gep(p, soa, soa_sel)
	}
	if checker.is_type_pointer(checker.type_deref(soa.type)) {
		soa = lb_emit_load_ptr(p, soa)
	}

	column := lb_emit_struct_ep(p, soa, column_index)
	data: lbValue
	if checker.soa_has_inline_fields(checker.type_deref(soa.type)) {
		data = lb_emit_array_epi(p, column, 0)
	} else {
		data = lb_emit_load_ptr(p, column)
	}
	len_ := lb_soa_struct_len(p, soa)

	slice := lb_add_local_generated(p, slice_type, false)
	lb_fill_slice(p, slice, data, len_)
	return lb_addr_load(p, slice)
}

// 5517–5522
lb_build_soa_column :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbValue {
	if expr.kind != checker.Ast_SelectorExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_SelectorExpr],
			checker.ast_strings[expr.kind],
		)
	}
	se := &expr.SelectorExpr
	sel := checker.lookup_field(
		checker.type_of_expr(se.expr),
		checker.unparen_expr(se.selector).Ident.interned,
		false,
	)
	assert(sel.entity != nil)
	return lb_soa_column(
		p,
		lb_build_addr_ptr(p, se.expr),
		&sel,
		checker.type_of_expr(expr),
	)
}

// 5525–5534
// `s.f`, the `#soa[]` view of the columns of the `#soa_split` field `f` of the elements of `s`
lb_build_soa_split_view :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbValue {
	if expr.kind != checker.Ast_SelectorExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_SelectorExpr],
			checker.ast_strings[expr.kind],
		)
	}
	se := &expr.SelectorExpr
	soa := lb_build_addr_ptr(p, se.expr)
	if checker.is_type_pointer(checker.type_deref(soa.type)) {
		soa = lb_emit_load_ptr(p, soa)
	}
	elem := checker.base_type(checker.type_deref(soa.type)).Struct.soa_elem
	sel := checker.lookup_field(
		elem,
		checker.unparen_expr(se.selector).Ident.interned,
		false,
	)
	return lb_soa_split_view(
		p,
		soa,
		checker.soa_split_column_offset(elem, sel.index[0]),
		checker.type_of_expr(expr),
	)
}

// 5536–5767
lb_build_addr_index_expr :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbAddr {
	if expr.kind != checker.Ast_IndexExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_IndexExpr],
			checker.ast_strings[expr.kind],
		)
	}
	ie := &expr.IndexExpr
	proven := expr.state_flags & checker.StateFlag_bounds_check_proven != 0 // see check_escape.cpp

	t := checker.base_type(checker.type_of_expr(ie.expr))

	deref := checker.is_type_pointer(t)
	t = checker.base_type(checker.type_deref(t))
	if checker.is_type_soa_struct(t) {
		// SOA STRUCTURES!!!!
		val := lb_build_addr_ptr(p, ie.expr)
		if deref {
			val = lb_emit_load_ptr(p, val)
		}

		index := lb_build_expr(p, ie.index)
		return lb_addr_soa_variable(val, index, ie.index)
	}

	if !checker.is_type_indexable(t) {
		fmt.panicf(
			"%s %s",
			strings.to_string(checker.type_to_string(t)),
			strings.to_string(checker.expr_to_string(expr)),
		)
	}

	if checker.is_type_map(t) {
		map_addr := lb_build_addr(p, ie.expr)
		key := lb_build_expr(p, ie.index)
		key = lb_emit_conv(p, key, t.Map.key)

		result_type := checker.type_of_expr(expr)
		map_ptr := lb_addr_get_ptr(p, map_addr)
		if checker.is_type_pointer(checker.type_deref(map_ptr.type)) {
			map_ptr = lb_emit_load_ptr(p, map_ptr)
		}
		return lb_addr_map(map_ptr, key, t, result_type)
	}

	#partial switch t.kind {
	case checker.Type_Array:
		array_addr := lb_build_addr(p, ie.expr)
		// soa[i][j], or v[j] in a for-in loop, with v being the looping var over soa container
		//
		// keyed on the lowered lbAddr kind rather than the addressing mode,
		// because, unlike soa[i], v is seen by the checker as Addressing_Variable
		if array_addr.kind == lbAddr_SoaVariable {
			return lb_build_addr_soa_elem_index(p, expr, &array_addr, t)
		}
		// p[j], where p is an #soa element pointer (e.g. p := &soa[i])
		if checker.is_type_soa_pointer(checker.type_of_expr(ie.expr)) {
			// build a soa variable from the soa ptr to get the address of the component
			soa_ptr := lb_addr_load(p, array_addr)
			soa_addr := lb_addr_soa_variable_from_soa_ptr(p, soa_ptr)
			return lb_build_addr_soa_elem_index(p, expr, &soa_addr, t)
		}
		#partial switch array_addr.kind {
		case lbAddr_Swizzle, lbAddr_SwizzleLarge, lbAddr_SwizzleSoa:
			// v.yx[j], a swizzle has no pointer of its own, and the checker
			// only allows reading its elements, so index a copy of it
			storage := lb_address_from_load_or_generate_local(
				p,
				lb_addr_load(p, array_addr),
			)
			array_addr = {
				node = storage.node,
				type = checker.type_deref(storage.type),
			}
		}
		array := lb_addr_get_ptr(p, array_addr)
		if deref {
			array = lb_emit_load_ptr(p, array)
		}
		index := lb_build_expr(p, ie.index)
		index = lb_emit_conv(p, index, checker.t_int)
		elem := lb_emit_array_ep(p, array, index)

		index_tv := checker.type_and_value_of_expr(ie.index)
		if index_tv.mode != checker.Addressing_Constant && !proven {
			len := lb_const_int(p, checker.t_int, t.Array.count)
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}
		return {node = elem.node, type = checker.type_deref(elem.type)}

	case checker.Type_FixedCapacityDynamicArray:
		array := lb_build_addr_ptr(p, ie.expr)
		if deref {
			array = lb_emit_load_ptr(p, array)
		}
		index := lb_build_expr(p, ie.index)
		index = lb_emit_conv(p, index, checker.t_int)

		array_ptr := lb_emit_struct_ep(p, array, 0)
		elem := lb_emit_array_ep(p, array_ptr, index)

		_ = checker.type_and_value_of_expr(ie.index)
		len := lb_emit_struct_ep(p, array, 1)
		len = lb_emit_load_ptr(p, len)
		lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		return {node = elem.node, type = checker.type_deref(elem.type)}

	case checker.Type_EnumeratedArray:
		array := lb_build_addr_ptr(p, ie.expr)
		if deref {
			array = lb_emit_load_ptr(p, array)
		}

		index_type := t.EnumeratedArray.index

		index_tv := checker.type_and_value_of_expr(ie.index)

		index: lbValue
		if checker.compare_exact_values(
			checker.Token_NotEq,
			t.EnumeratedArray.min_value^,
			checker.exact_value_i64(0),
		) {
			if index_tv.mode == checker.Addressing_Constant {
				idx := checker.exact_value_sub(
					index_tv.value,
					t.EnumeratedArray.min_value^,
				)
				index = lb_emit_const_value(p, index_type, idx)
			} else {
				index = lb_emit_arith(
					p,
					checker.Token_Sub,
					lb_build_expr(p, ie.index),
					lb_emit_const_value(p, index_type, t.EnumeratedArray.min_value^),
					index_type,
				)
				index = lb_emit_conv(p, index, checker.t_int)
			}
		} else {
			index = lb_emit_conv(p, lb_build_expr(p, ie.index), checker.t_int)
		}

		elem := lb_emit_array_ep(p, array, index)

		if index_tv.mode != checker.Addressing_Constant && !proven {
			len := lb_const_int(p, checker.t_int, t.EnumeratedArray.count)
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}
		return {node = elem.node, type = checker.type_deref(elem.type)}

	case checker.Type_Slice:
		slice := lb_build_expr(p, ie.expr)
		if deref {
			slice = lb_addr_load(
				p,
				{node = slice.node, type = checker.type_deref(slice.type)},
			)
		}
		// The index expression can change the original slice header before we read its length.
		slice = lb_snapshot_value(p, slice)
		elem := lb_slice_elem(p, slice)
		index := lb_emit_conv(p, lb_build_expr(p, ie.index), checker.t_int)
		len := lb_slice_len(p, slice)
		if !proven {
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}
		v := lb_emit_ptr_offset(p, elem, index)
		return {node = v.node, type = checker.type_deref(v.type, true)}

	case checker.Type_MultiPointer:
		multi_ptr := lb_build_expr(p, ie.expr)
		if deref {
			multi_ptr = lb_emit_load_ptr(p, multi_ptr)
		}
		index := lb_build_expr(p, ie.index)
		index = lb_emit_conv(p, index, checker.t_int)
		v := lb_emit_ptr_offset(p, multi_ptr, index)
		return {node = v.node, type = t.MultiPointer.elem}

	case checker.Type_DynamicArray:
		dynamic_array := lb_build_expr(p, ie.expr)
		if deref {
			dynamic_array = lb_addr_load(
				p,
				{
					node = dynamic_array.node,
					type = checker.type_deref(dynamic_array.type),
				},
			)
		}
		elem := lb_dynamic_array_elem(p, dynamic_array)
		len := lb_dynamic_array_len(p, dynamic_array)
		index := lb_emit_conv(p, lb_build_expr(p, ie.index), checker.t_int)
		if !proven {
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}
		v := lb_emit_ptr_offset(p, elem, index)
		return {node = v.node, type = checker.type_deref(v.type, true)}

	case checker.Type_Matrix:
		matrix_ := lb_build_addr_ptr(p, ie.expr)
		if deref {
			matrix_ = lb_emit_load_ptr(p, matrix_)
		}
		index := lb_build_expr(p, ie.index)
		index = lb_emit_conv(p, index, checker.t_int)

		bounds_len: i64
		elem: lbValue
		if t.Matrix.is_row_major {
			bounds_len = i64(t.Matrix.row_count)
			elem = lb_emit_matrix_ep(
				p,
				matrix_,
				index,
				lb_const_int(p, checker.t_int, 0),
			)
		} else {
			bounds_len = i64(t.Matrix.column_count)
			elem = lb_emit_matrix_ep(
				p,
				matrix_,
				lb_const_int(p, checker.t_int, 0),
				index,
			)
		}
		elem = lb_emit_conv(
			p,
			elem,
			checker.alloc_type_pointer(checker.type_of_expr(expr)),
		)

		index_tv := checker.type_and_value_of_expr(ie.index)
		if index_tv.mode != checker.Addressing_Constant {
			len := lb_const_int(p, checker.t_int, bounds_len)
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}
		return {node = elem.node, type = checker.type_deref(elem.type)}

	case checker.Type_Basic:
		// Basic_string/Basic_string16
		str: lbValue
		elem: lbValue
		len: lbValue
		index: lbValue

		str = lb_build_expr(p, ie.expr)
		if deref {
			str = lb_addr_load(
				p,
				{node = str.node, type = checker.type_deref(str.type)},
			)
		}
		elem = lb_string_elem(p, str)
		len = lb_string_len(p, str)

		index = lb_emit_conv(p, lb_build_expr(p, ie.index), checker.t_int)
		if !proven {
			lb_emit_bounds_check(p, checker.ast_token(ie.index), index, len)
		}

		v := lb_emit_ptr_offset(p, elem, index)
		return {node = v.node, type = checker.type_deref(v.type, true)}
	}
	return {}
}

// 5770–5981
lb_build_slice_expr_value :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbValue {
	se := &expr.SliceExpr
	fmt.assertf(
		expr.kind == checker.Ast_SliceExpr,
		"expected '%s' got '%s'",
		checker.ast_strings[checker.Ast_SliceExpr],
		checker.ast_strings[expr.kind],
	)
	proven := (expr.state_flags & checker.StateFlag_bounds_check_proven) != 0 // see check_escape.cpp

	if true {
		// NOTE(bill): Fused nested slice chain: src[a:b][c:d][e:f]...
		// Walk a chain of nested SliceExprs down to the root source, then apply
		// each slice's bounds check and offset on raw (ptr, len) SSA values,
		// building a single aggregate at the end.

		inner_ast := checker.unparen_expr(se.expr)
		if inner_ast.kind == checker.Ast_SliceExpr {
			MAX_CHAIN :: 8 // this is more than enough in practice

			// Collect the chain: slices[0] is innermost, slices[n-1] is outer-most `se`.
			chain: [MAX_CHAIN]^checker.Ast // bounded depth
			chain_count := 0
			chain[chain_count] = expr // outer-most
			chain_count += 1

			root := inner_ast
			for root.kind == checker.Ast_SliceExpr && chain_count < MAX_CHAIN {
				chain[chain_count] = root
				chain_count += 1
				root = checker.unparen_expr(root.SliceExpr.expr)
			}

			root_type := checker.base_type(checker.type_of_expr(root))
			if checker.is_type_pointer(root_type) {
				root_type = checker.base_type(checker.type_deref(root_type))
			}
			if checker.is_type_slice(root_type) ||
			   checker.is_type_dynamic_array(root_type) ||
			   checker.is_type_string(root_type) ||
			   checker.is_type_string16(root_type) {
				// Evaluate the root source and extract raw (ptr, len).
				src := lb_build_expr(p, root)
				src_type := checker.base_type(src.type)
				if checker.is_type_pointer(src_type) {
					src_type = checker.base_type(checker.type_deref(src_type))
					src = lb_emit_load_ptr(p, src)
				}

				cur_ptr, cur_len: lbValue
				if checker.is_type_slice(src_type) {
					cur_ptr = lb_slice_elem(p, src)
					cur_len = lb_slice_len(p, src)
				} else if checker.is_type_dynamic_array(src_type) {
					cur_ptr = lb_dynamic_array_elem(p, src)
					cur_len = lb_dynamic_array_len(p, src)
				} else {
					assert(
						checker.is_type_string(src_type) ||
						checker.is_type_string16(src_type),
					)
					cur_ptr = lb_string_elem(p, src)
					cur_len = lb_string_len(p, src)
				}

				// Apply each slice innermost-first (reverse of collection order).
				for i := chain_count - 1; i >= 0; i -= 1 {
					s := &chain[i].SliceExpr

					lo := lb_const_int(p, checker.t_int, 0)
					hi: lbValue
					if s.low != nil {
						lo = lb_correct_endianness(p, lb_build_expr(p, s.low))
					}
					if s.high != nil {
						hi = lb_correct_endianness(p, lb_build_expr(p, s.high))
					}
					if hi.node == 0 {
						hi = cur_len
					}

					no_indices := s.low == nil && s.high == nil
					if !no_indices &&
					   (chain[i].state_flags & checker.StateFlag_bounds_check_proven) ==
						   0 {
						lb_emit_slice_bounds_check(
							p,
							s.open,
							lo,
							hi,
							cur_len,
							s.low != nil,
						)
					}

					cur_ptr =
						cur_ptr if s.low == nil else lb_emit_ptr_offset(p, cur_ptr, lo)
					cur_len =
						lb_emit_conv(p, hi, checker.t_int) if s.low == nil else lb_emit_arith(p, checker.Token_Sub, hi, lo, checker.t_int)
				}

				// Single aggregate construction.
				result_type := checker.type_of_expr(expr)
				if checker.is_type_string(result_type) {
					return lb_make_string_value(p, result_type, cur_ptr, cur_len)
				}
				return lb_make_slice_value(p, result_type, cur_ptr, cur_len)
			}
		}
	}

	base := lb_build_expr(p, se.expr)
	type := checker.base_type(base.type)

	if checker.is_type_pointer(type) {
		type = checker.base_type(checker.type_deref(type))
		base = lb_emit_load_ptr(p, base)
	}
	if base.is_address && (se.low != nil || se.high != nil) {
		base = lb_snapshot_value(p, base)
	}

	low := lb_const_int(p, checker.t_int, 0)
	high: lbValue

	if se.low != nil {
		low = lb_correct_endianness(p, lb_build_expr(p, se.low))
	}
	if se.high != nil {
		high = lb_correct_endianness(p, lb_build_expr(p, se.high))
	}

	no_indices := se.low == nil && se.high == nil

	#partial switch type.kind {
	case checker.Type_Slice:
		slice_type := type
		len := lb_slice_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_slice_elem(p, base), low)
		new_len :=
			lb_emit_conv(p, high, checker.t_int) if se.low == nil else lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		return lb_make_slice_value(p, slice_type, elem, new_len)

	case checker.Type_DynamicArray:
		elem_type := type.DynamicArray.elem
		slice_type := checker.alloc_type_slice(elem_type)

		len := lb_dynamic_array_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_dynamic_array_elem(p, base), low)
		new_len :=
			lb_emit_conv(p, high, checker.t_int) if se.low == nil else lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		return lb_make_slice_value(p, slice_type, elem, new_len)

	case checker.Type_Basic:
		if checker.is_type_string16(type) {
			if !checker.are_types_identical(type, checker.t_string16) {
				fmt.panicf("got %s", strings.to_string(checker.type_to_string(type)))
			}
			len := lb_string_len(p, base)
			if high.node == 0 do high = len

			if !no_indices && !proven {
				lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
			}

			elem := lb_emit_ptr_offset(p, lb_string_elem(p, base), low)
			new_len :=
				lb_emit_conv(p, high, checker.t_int) if se.low == nil else lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

			return lb_make_string_value(p, checker.t_string16, elem, new_len)
		}
		if !checker.are_types_identical(type, checker.t_string) {
			fmt.panicf("got %s", strings.to_string(checker.type_to_string(type)))
		}
		len := lb_string_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_string_elem(p, base), low)
		new_len :=
			lb_emit_conv(p, high, checker.t_int) if se.low == nil else lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		return lb_make_string_value(p, checker.t_string, elem, new_len)

	case checker.Type_MultiPointer:
		assert(se.high != nil)
		elem_type := type.MultiPointer.elem
		slice_type := checker.alloc_type_slice(elem_type)

		low = lb_emit_conv(p, low, checker.t_int)
		high = lb_emit_conv(p, high, checker.t_int)

		if !proven {
			lb_emit_multi_pointer_slice_bounds_check(p, se.open, low, high)
		}

		ptr := lb_emit_ptr_offset(p, base, low)
		ptr.type = checker.alloc_type_pointer(elem_type)

		new_len :=
			lb_emit_conv(p, high, checker.t_int) if se.low == nil else lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		return lb_make_slice_value(p, slice_type, ptr, new_len)

	case:
		fmt.panicf(
			"lb_build_slice_expr_value: unexpected type %s",
			strings.to_string(checker.type_to_string(base.type)),
		)
	}
}

// 5983–6218
lb_build_addr_slice_expr :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbAddr {
	assert(expr.kind == checker.Ast_SliceExpr)
	se := &expr.SliceExpr
	proven := (expr.state_flags & checker.StateFlag_bounds_check_proven) != 0 // see check_escape.cpp

	addr := lb_build_addr(p, se.expr)
	base := lb_addr_load(p, addr)
	type := checker.base_type(base.type)

	if checker.is_type_pointer(type) {
		type = checker.base_type(checker.type_deref(type))
		addr = {
			node = base.node,
			type = checker.type_deref(base.type),
		}
		base = lb_addr_load(p, addr)
	}

	if base.is_address &&
	   (se.low != nil || se.high != nil) &&
	   type.kind != checker.Type_Array &&
	   !(type.kind == checker.Type_Struct &&
			   checker.soa_has_inline_fields(type)) {
		base = lb_snapshot_value(p, base)
	}

	low := lb_const_int(p, checker.t_int, 0)
	high: lbValue

	if se.low != nil {
		low = lb_correct_endianness(p, lb_build_expr(p, se.low))
	}
	if se.high != nil {
		high = lb_correct_endianness(p, lb_build_expr(p, se.high))
	}

	no_indices := se.low == nil && se.high == nil

	#partial switch type.kind {
	case checker.Type_Slice:
		slice_type := type
		len := lb_slice_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_slice_elem(p, base), low)
		new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		slice := lb_add_local_generated(p, slice_type, false)
		lb_fill_slice(p, slice, elem, new_len)
		return slice

	case checker.Type_DynamicArray:
		elem_type := type.DynamicArray.elem
		slice_type := checker.alloc_type_slice(elem_type)

		len := lb_dynamic_array_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_dynamic_array_elem(p, base), low)
		new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		slice := lb_add_local_generated(p, slice_type, false)
		lb_fill_slice(p, slice, elem, new_len)
		return slice

	case checker.Type_MultiPointer:
		res := lb_add_local_generated(p, checker.type_of_expr(expr), false)
		if se.high == nil {
			offset := lb_emit_ptr_offset_raw(p, base, low)
			lb_addr_store(p, res, offset)
		} else {
			low = lb_emit_conv(p, low, checker.t_int)
			high = lb_emit_conv(p, high, checker.t_int)

			if !proven {
				lb_emit_multi_pointer_slice_bounds_check(p, se.open, low, high)
			}

			ptr := lb_emit_ptr_offset(p, base, low)
			len := lb_emit_binop(p, .Sub, high, low)

			res_ptr := lb_addr_get_ptr(p, res)
			gep0 := lb_emit_struct_ep(p, res_ptr, 0)
			gep1 := lb_emit_struct_ep(p, res_ptr, 1)
			ptr = lb_emit_conv(p, ptr, checker.type_deref(gep0.type))
			lb_emit_store(p, {node = gep0.node, type = ptr.type}, ptr)
			lb_emit_store(p, {node = gep1.node, type = len.type}, len)
		}
		return res

	case checker.Type_Array:
		slice_type := checker.alloc_type_slice(type.Array.elem)
		len := lb_const_int(p, checker.t_int, type.Array.count)

		if high.node == 0 do high = len

		low_const :=
			checker.type_and_value_of_expr(se.low).mode ==
			checker.Addressing_Constant
		high_const :=
			checker.type_and_value_of_expr(se.high).mode ==
			checker.Addressing_Constant

		if !low_const || !high_const {
			if !no_indices && !proven {
				lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
			}
		}
		elem := lb_emit_ptr_offset(
			p,
			lb_array_elem(p, lb_addr_get_ptr(p, addr)),
			low,
		)
		new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		slice := lb_add_local_generated(p, slice_type, false)
		lb_fill_slice(p, slice, elem, new_len)
		return slice

	case checker.Type_FixedCapacityDynamicArray:
		elem_type := type.FixedCapacityDynamicArray.elem
		slice_type := checker.alloc_type_slice(elem_type)

		len := lb_fixed_capacity_dynamic_array_len(p, base)
		if high.node == 0 do high = len

		// unlike a fixed array, the length is only known at runtime, so constant indices are checked too
		if !no_indices {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}
		data_ptr := lb_addr_get_ptr(p, addr)
		array_ptr := lb_emit_struct_ep(p, data_ptr, 0)
		elem := lb_emit_ptr_offset(p, lb_array_elem(p, array_ptr), low)
		new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		slice := lb_add_local_generated(p, slice_type, false)
		lb_fill_slice(p, slice, elem, new_len)
		return slice

	case checker.Type_Basic:
		if checker.is_type_string16(type) {
			if !checker.are_types_identical(type, checker.t_string16) {
				fmt.panicf("got %s", strings.to_string(checker.type_to_string(type)))
			}
			len := lb_string_len(p, base)
			if high.node == 0 do high = len

			if !no_indices && !proven {
				lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
			}

			elem := lb_emit_ptr_offset(p, lb_string_elem(p, base), low)
			new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

			str := lb_add_local_generated(p, checker.t_string16, false)
			lb_fill_string(p, str, elem, new_len)
			return str
		}
		if !checker.are_types_identical(type, checker.t_string) {
			fmt.panicf("got %s", strings.to_string(checker.type_to_string(type)))
		}
		len := lb_string_len(p, base)
		if high.node == 0 do high = len

		if !no_indices && !proven {
			lb_emit_slice_bounds_check(p, se.open, low, high, len, se.low != nil)
		}

		elem := lb_emit_ptr_offset(p, lb_string_elem(p, base), low)
		new_len := lb_emit_arith(p, checker.Token_Sub, high, low, checker.t_int)

		str := lb_add_local_generated(p, checker.t_string, false)
		lb_fill_string(p, str, elem, new_len)
		return str

	case checker.Type_Struct:
		if checker.is_type_soa_struct(type) {
			len_ := lb_soa_struct_len(p, lb_addr_get_ptr(p, addr))
			if high.node == 0 do high = len_

			if !no_indices {
				lb_emit_slice_bounds_check(p, se.open, low, high, len_, se.low != nil)
			}

			dst := lb_add_local_generated(p, checker.type_of_expr(expr), true)
			if checker.soa_has_inline_fields(type) {
				field_count := i32(checker.soa_field_count(type))
				for i in 0 ..< field_count {
					field_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), i)
					field_src := lb_emit_struct_ep(p, lb_addr_get_ptr(p, addr), i)
					field_src = lb_emit_array_ep(p, field_src, low)
					field_src = lb_emit_conv(
						p,
						field_src,
						checker.type_deref(field_dst.type),
					)
					lb_emit_store(
						p,
						{node = field_dst.node, type = field_src.type},
						field_src,
					)
				}

				len_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), field_count)
				new_len := lb_emit_arith(
					p,
					checker.Token_Sub,
					high,
					low,
					checker.t_int,
				)
				lb_emit_store(p, {node = len_dst.node, type = new_len.type}, new_len)
			} else if type.Struct.soa_kind == checker.StructSoa_Slice {
				if no_indices {
					lb_addr_store(p, dst, base)
				} else {
					field_count := i32(len(type.Struct.fields)) - 1
					for i in 0 ..< field_count {
						field_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), i)
						field_src := lb_emit_struct_ev(p, base, i)
						field_src = lb_emit_ptr_offset(p, field_src, low)
						field_src = lb_emit_conv(
							p,
							field_src,
							checker.type_deref(field_dst.type),
						)
						lb_emit_store(
							p,
							{node = field_dst.node, type = field_src.type},
							field_src,
						)
					}

					len_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), field_count)
					new_len := lb_emit_arith(
						p,
						checker.Token_Sub,
						high,
						low,
						checker.t_int,
					)
					lb_emit_store(p, {node = len_dst.node, type = new_len.type}, new_len)
				}
			} else if type.Struct.soa_kind == checker.StructSoa_Dynamic {
				field_count := i32(len(type.Struct.fields)) - 3
				for i in 0 ..< field_count {
					field_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), i)
					field_src := lb_emit_struct_ev(p, base, i)
					field_src = lb_emit_ptr_offset(p, field_src, low)
					field_src = lb_emit_conv(
						p,
						field_src,
						checker.type_deref(field_dst.type),
					)
					lb_emit_store(
						p,
						{node = field_dst.node, type = field_src.type},
						field_src,
					)
				}

				len_dst := lb_emit_struct_ep(p, lb_addr_get_ptr(p, dst), field_count)
				new_len := lb_emit_arith(
					p,
					checker.Token_Sub,
					high,
					low,
					checker.t_int,
				)
				lb_emit_store(p, {node = len_dst.node, type = new_len.type}, new_len)
			}

			return dst
		}
	}

	panic("Unknown slicable type")
}

// 6220–6251
lb_build_struct_compound_lit_field_assignment :: proc(
	p: ^lbProcedure,
	comp_lit_ptr: lbValue,
	field_entity: ^checker.Entity,
	index: int,
	field_expr: lbValue,
	is_raw_union: bool,
) {
	ft := field_entity.type

	gep: lbValue
	if is_raw_union {
		gep = lb_emit_conv(p, comp_lit_ptr, checker.alloc_type_pointer(ft))
	} else {
		gep = lb_emit_struct_ep(p, comp_lit_ptr, i32(index))
	}

	fet := field_expr.type
	assert(fet.kind != checker.Type_Tuple)

	if checker.is_type_union(ft) &&
	   !checker.are_types_identical(fet, ft) &&
	   !checker.is_type_untyped(fet) {
		if checker.union_is_variant_of(ft, fet) {
			// NOTE(bill, 2026-03-15): If it's a direct assignment for a variant to the
			// direct union we can just assign it directly to minimize wasted code generation
			//
			// TODO(bill): Allow this for deeply nested unions too e.g. union{union{T}}
			if checker.union_variant_index_checked(ft, fet) < 0 {
				fmt.panicf("%s", strings.to_string(checker.type_to_string(fet)))
			}
			assert(checker.are_types_identical(checker.type_deref(gep.type), ft))

			lb_emit_store_union_variant(p, gep, field_expr, fet)
		} else {
			fv := lb_emit_conv(p, field_expr, ft)
			lb_addr_store(
				p,
				{node = gep.node, type = checker.type_deref(gep.type)},
				fv,
			)
		}
	} else {
		fv := lb_emit_conv(p, field_expr, ft)
		lb_addr_store(
			p,
			{node = gep.node, type = checker.type_deref(gep.type)},
			fv,
		)
	}
}

// 6253–6258
lb_build_addr_compound_lit_store_constant :: proc(
	p: ^lbProcedure,
	v: lbAddr,
	type: ^Type,
	expr: ^checker.Ast,
) {
	value := lb_emit_const_value(p, type, checker.exact_value_compound(expr))
	if !lb_is_const_nil(value) {
		lb_addr_store(p, v, value)
	}
}

// 6271–6280
// How a struct literal's constant elements are written into its temporary.
// (the temporary is then copied to wherever the value goes; with optimizations on
// LLVM usually removes it and the literal is written directly to the destination)
//
// When struct size <= LB_MAX_STORE_SIZE, or when the constant part is not sparse (see lb_const_is_sparse),
// the whole struct is stored as one constant (with the runtime elements zeroed),
// and the runtime elements are then stored over it (when the struct is small LLVM splits the aggregate store).
// For non-sparse structs with size > LB_MAX_STORE_SIZE the store is a copy of a private global
// and writes over every byte, so the temporary is not zeroed first.
// Otherwise, the constant elements are stored one by one (same as the runtime ones) over the zeroed temporary.
lbStructLitConstsKind :: enum i32 {
	lbStructLitConsts_PerElement, // stored one by one with the runtime elements (also empty literal)
	lbStructLitConsts_ZeroInit, // all zero, so the zero-initialized temporary already holds them
	lbStructLitConsts_Whole, // the whole value is stored first, with the runtime elements over it
}

lbStructLitConsts :: struct {
	value: lbValue, // the literal's constant part as one value, with runtime elements zeroed
	kind:  lbStructLitConstsKind,
}

// 6282–6299
lb_struct_lit_consts :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
) -> lbStructLitConsts {
	assert(expr.kind == checker.Ast_CompoundLit)
	if len(expr.CompoundLit.elems) == 0 do return {}

	value := lb_const_value(p.module, type, checker.exact_value_compound(expr))
	if lb_is_const_nil(value) {
		return {kind = .lbStructLitConsts_ZeroInit}
	}
	return {
		value = lb_materialize_static_value(p, value),
		kind = .lbStructLitConsts_Whole,
	}
}

// 6301–6419
lb_build_addr_struct_compound_lit_populate :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
	v: lbAddr,
	consts: ^lbStructLitConsts,
) {
	assert(expr.kind == checker.Ast_CompoundLit)
	cl := &expr.CompoundLit

	// TODO(bill): "constant" '#raw_union's are not initialized constantly at the moment.
	// NOTE(bill): This is due to the layout of the unions when printed to LLVM-IR
	bt := checker.base_type(type)
	assert(bt.kind == checker.Type_Struct)
	assert(bt.Struct.soa_kind == checker.StructSoa_None)
	st := &bt.Struct

	if len(cl.elems) == 0 {
		return
	}

	is_raw_union := st.is_raw_union
	if consts.kind == .lbStructLitConsts_Whole {
		lb_addr_store(p, v, consts.value)
	}
	comp_lit_ptr := lb_addr_get_ptr(p, v)

	if cl.elems[0].kind == checker.Ast_FieldValue {
		for elem_ in cl.elems {
			elem := elem_
			assert(elem.kind == checker.Ast_FieldValue)
			fv := &elem.FieldValue
			interned := fv.field.Ident.interned
			sel := checker.lookup_field(bt, interned, false)
			assert(!sel.indirect)

			elem = fv.value
			if len(sel.index) > 1 {
				if consts.kind != .lbStructLitConsts_PerElement &&
				   lb_is_nested_possibly_constant(type, sel, elem) {
					continue
				}
				field_expr := lb_build_expr(p, elem)
				field_expr = lb_emit_conv(p, field_expr, sel.entity.type)
				if sel.is_bit_field {
					sub_sel := checker.trim_selection(sel)
					trimmed_dst := lb_emit_deep_field_gep(p, comp_lit_ptr, sub_sel)
					bf := checker.base_type(checker.type_deref(trimmed_dst.type, true))
					if checker.is_type_pointer(bf) {
						trimmed_dst = lb_emit_load_ptr(p, trimmed_dst)
						bf = checker.base_type(checker.type_deref(trimmed_dst.type, true))
					}
					assert(bf.kind == checker.Type_BitField)

					idx := sel.index[len(sel.index) - 1]
					dst := lb_addr_bit_field(
						trimmed_dst,
						bf.BitField.fields[idx].type,
						bf.BitField.bit_offsets[idx],
						i64(bf.BitField.bit_sizes[idx]),
					)
					lb_addr_store(p, dst, field_expr)
				} else {
					dst := lb_emit_deep_field_gep(p, comp_lit_ptr, sel)
					lb_addr_store(
						p,
						{node = dst.node, type = checker.type_deref(dst.type, true)},
						field_expr,
					)
				}
				continue
			}

			index := int(sel.index[0])
			field := st.fields[index]
			ft := field.type
			if consts.kind != .lbStructLitConsts_PerElement &&
			   !is_raw_union &&
			   !checker.is_type_typeid(ft) &&
			   lb_is_elem_const(elem, ft) {
				continue
			}
			field_expr := lb_build_expr(p, elem)
			lb_build_struct_compound_lit_field_assignment(
				p,
				comp_lit_ptr,
				field,
				index,
				field_expr,
				is_raw_union,
			)
		}
		return
	}

	assert(!is_raw_union)
	field_index := 0
	for elem in cl.elems {
		if checker.is_type_tuple(elem.tav.type) {
			tuple_field_expr := lb_build_expr(p, elem)
			assert(checker.is_type_tuple(tuple_field_expr.type))
			tt := &tuple_field_expr.type.Tuple
			for _, jj in tt.variables {
				index := field_index
				field_index += 1
				assert(st.fields[index].Variable.field_index == i32(index))
				sel := checker.lookup_field_from_index(bt, i64(index))
				assert(len(sel.index) == 1)
				assert(!sel.indirect)
				index = int(sel.index[0])
				field := st.fields[index]
				field_expr := lb_emit_struct_ev(p, tuple_field_expr, i32(jj))
				lb_build_struct_compound_lit_field_assignment(
					p,
					comp_lit_ptr,
					field,
					index,
					field_expr,
					is_raw_union,
				)
			}
			continue
		}

		index := field_index
		field_index += 1
		assert(st.fields[index].Variable.field_index == i32(index))
		sel := checker.lookup_field_from_index(bt, i64(index))
		assert(len(sel.index) == 1)
		assert(!sel.indirect)
		index = int(sel.index[0])
		field := st.fields[index]
		ft := field.type
		if consts.kind != .lbStructLitConsts_PerElement &&
		   !checker.is_type_typeid(ft) &&
		   lb_is_elem_const(elem, ft) {
			continue
		}
		field_expr := lb_build_expr(p, elem)
		lb_build_struct_compound_lit_field_assignment(
			p,
			comp_lit_ptr,
			field,
			index,
			field_expr,
			is_raw_union,
		)
	}
}

// 6421–6452
lb_build_soa_compound_lit_populate :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	v: lbAddr,
	type: ^Type,
) {
	assert(expr.kind == checker.Ast_CompoundLit)
	cl := &expr.CompoundLit
	bt := checker.base_type(type)
	assert(checker.soa_has_inline_fields(bt))

	if bt.Struct.soa_kind == checker.StructSoa_FixedCapacityDynamic {
		addr := lb_addr_get_ptr(p, v)
		len_ptr := lb_emit_struct_ep(p, addr, i32(checker.soa_field_count(bt)))
		lb_addr_store(
			p,
			{node = len_ptr.node, type = checker.type_deref(len_ptr.type, true)},
			lb_const_int(p, checker.t_int, cl.max_count),
		)
	} else {
		lb_build_addr_compound_lit_store_constant(p, v, type, expr)
	}

	temp_data := make(
		[dynamic]lbCompoundLitElemTempData,
		0,
		len(cl.elems),
		checker.temporary_allocator(),
	)
	lb_build_addr_compound_lit_populate(p, cl.elems[:], &temp_data, type)
	for td in temp_data {
		assert(td.value.node != 0)
		offset := lb_const_int(p, checker.t_i32, td.elem_index)
		if td.elem_length > 0 {
			loop_data := lb_loop_start(p, int(td.elem_length), checker.t_i32)
			{
				index := lb_emit_arith(
					p,
					checker.Token_Add,
					offset,
					loop_data.idx,
					checker.t_i32,
				)
				dst := lb_addr_soa_variable(lb_addr_get_ptr(p, v), index, td.expr)
				lb_addr_store(p, dst, td.value)
			}
			lb_loop_end(p, loop_data)
		} else {
			index := offset
			dst := lb_addr_soa_variable(lb_addr_get_ptr(p, v), index, td.expr)
			lb_addr_store(p, dst, td.value)
		}
	}
}

// 6454–7004
lb_build_addr_compound_lit :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> lbAddr {
	assert_ast_kind(expr, checker.Ast_CompoundLit)
	cl := &expr.CompoundLit

	type := checker.type_of_expr(expr)
	bt := checker.base_type(type)

	struct_consts: lbStructLitConsts
	zero_init := true
	if bt.kind == checker.Type_Struct && !checker.is_type_soa_struct(type) {
		struct_consts = lb_struct_lit_consts(p, expr, type)
		if struct_consts.kind == .lbStructLitConsts_Whole &&
		   lb_emit_store_writes_every_byte(p, type, struct_consts.value) {
			// storing the whole constant writes every byte of the temporary, no need to zero
			zero_init = false
		}
	}
	v := lb_add_local_generated(p, type, zero_init)

	et: ^Type
	#partial switch bt.kind {
	case checker.Type_Array:
		et = bt.Array.elem
	case checker.Type_EnumeratedArray:
		et = bt.EnumeratedArray.elem
	case checker.Type_Slice:
		et = bt.Slice.elem
	case checker.Type_BitSet:
		et = bt.BitSet.elem
	case checker.Type_SimdVector:
		et = bt.SimdVector.elem
	case checker.Type_Matrix:
		et = bt.Matrix.elem
	case checker.Type_FixedCapacityDynamicArray:
		et = bt.FixedCapacityDynamicArray.elem
	}

	proc_name: string
	if p.entity != nil {
		proc_name = p.entity.token.string
	}
	pos := checker.ast_token(expr).pos

	#partial switch bt.kind {
	case:
		fmt.panicf(
			"Unknown CompoundLit type: %s",
			strings.to_string(checker.type_to_string(type)),
		)

	case checker.Type_BitField:
		// Type *backing_type = core_type(bt->BitField.backing_type);

		FieldData :: struct {
			field_type: ^Type,
			bit_offset: u64,
			bit_size:   u64,
		}
		values := make(
			[dynamic]lbValue,
			0,
			len(cl.elems),
			checker.temporary_allocator(),
		)
		defer delete(values)
		fields := make(
			[dynamic]FieldData,
			0,
			len(cl.elems),
			checker.temporary_allocator(),
		)
		defer delete(fields)

		for elem in cl.elems {
			assert_ast_kind(elem, checker.Ast_FieldValue)
			fv := &elem.FieldValue
			interned := fv.field.Ident.interned
			sel := checker.lookup_field(bt, interned, false)
			assert(sel.is_bit_field)
			assert(!sel.indirect)
			assert(len(sel.index) == 1)
			assert(sel.entity != nil)

			index := sel.index[0]
			f := bt.BitField.fields[index]
			assert(f == sel.entity)
			bit_offset := bt.BitField.bit_offsets[index]
			bit_size := bt.BitField.bit_sizes[index]
			assert(bit_size > 0)

			field_type := sel.entity.type
			field_expr := lb_build_expr(p, fv.value)
			field_expr = lb_emit_conv(p, field_expr, field_type)
			append(&values, field_expr)
			append(&fields, FieldData{field_type, u64(bit_offset), u64(bit_size)})
		}

		// NOTE(bill): inline insertion sort should be good enough, right?
		for i := 1; i < len(values); i += 1 {
			for j := i;
			    j > 0 && fields[j].bit_offset < fields[j - 1].bit_offset;
			    j -= 1 {
				vtmp := values[j]
				values[j] = values[j - 1]
				values[j - 1] = vtmp

				ftmp := fields[j]
				fields[j] = fields[j - 1]
				fields[j - 1] = ftmp
			}
		}

		any_fields_different_endian := false
		for f in fields {
			if checker.is_type_different_to_arch_endianness(f.field_type) {
				// NOTE(bill): Just be slow for this, to be correct
				any_fields_different_endian = true
				break
			}
		}

		if !any_fields_different_endian && len(fields) == len(bt.BitField.fields) {
			// SINGLE INTEGER BACKING ONLY

			backing_type := checker.core_type(bt.BitField.backing_type)
			assert(
				checker.is_type_integer(backing_type) ||
				(checker.is_type_array(backing_type) &&
						checker.is_type_integer(backing_type.Array.elem)),
			)

			// NOTE(bill): all fields are present
			// this means no masking is necessary since on write, the bits will be overridden

			dst_byte_ptr := lb_emit_conv(p, lb_addr_get_ptr(p, v), checker.t_u8_ptr)
			total_bit_size := u64(8 * checker.type_size_of(bt))

			if checker.is_type_integer(backing_type) {
				lit := checker.integer_endian_type_to_platform_type(backing_type)

				res := lb_emit_const_value(p, lit, checker.exact_value_i64(0))

				for f, i in fields {
					mask := lb_emit_const_value(
						p,
						lit,
						lb_const_low_bits_mask(lit, f.bit_size),
					)

					elem := lb_emit_int_cast_unsigned_bits(p, values[i], lit)
					elem = lb_emit_arith(p, .Token_And, elem, mask, lit)

					shift := lb_emit_const_value(
						p,
						lit,
						checker.exact_value_i64(i64(f.bit_offset)),
					)
					elem = lb_emit_arith(p, .Token_Shl, elem, shift, lit)

					res = lb_emit_arith(p, .Token_Or, res, elem, lit)
				}

				lb_addr_store(p, {node = v.node, type = lit}, res)
			} else if checker.is_type_array(backing_type) {
				// ARRAY OF INTEGER BACKING

				array_count := backing_type.Array.count
				lit := checker.integer_endian_type_to_platform_type(
					backing_type.Array.elem,
				)

				elems := make([]lbValue, array_count, checker.temporary_allocator())
				defer delete(elems, checker.temporary_allocator())
				for &elem in elems {
					elem = lb_emit_const_value(p, lit, checker.exact_value_i64(0))
				}

				elem_bit_size := u64(8 * checker.type_size_of(backing_type.Array.elem))
				curr_bit_offset: u64
				for f, i in fields {
					val := values[i]
					for bits_to_set := f.bit_size; bits_to_set > 0;  /**/{
						elem_idx := i64(curr_bit_offset / elem_bit_size)
						elem_bit_offset := curr_bit_offset % elem_bit_size

						mask_width := min(bits_to_set, elem_bit_size - elem_bit_offset)
						assert(mask_width > 0)
						bits_to_set -= mask_width

						mask := lb_emit_const_value(
							p,
							lit,
							lb_const_low_bits_mask(lit, mask_width),
						)

						to_set := lb_emit_int_cast_unsigned_bits(p, val, lit)
						to_set = lb_emit_arith(p, .Token_And, to_set, mask, lit)

						if elem_bit_offset != 0 {
							shift := lb_emit_const_value(
								p,
								lit,
								checker.exact_value_i64(i64(elem_bit_offset)),
							)
							to_set = lb_emit_arith(p, .Token_Shl, to_set, shift, lit)
						}

						if lb_is_const_int_zero(p, elems[elem_idx]) {
							elems[elem_idx] = to_set // don't even bother doing `0 | to_set`
						} else {
							elems[elem_idx] = lb_emit_arith(
								p,
								.Token_Or,
								elems[elem_idx],
								to_set,
								lit,
							)
						}

						if mask_width != 0 {
							val = lb_emit_int_lshr_bits(p, val, mask_width)
						}
						curr_bit_offset += mask_width
					}

					assert(curr_bit_offset == f.bit_offset + f.bit_size)
				}

				for elem, i in elems {
					backing_ptr := lbValue {
						node = v.node,
						type = checker.alloc_type_pointer(backing_type),
					}
					elem_ptr := lb_emit_array_epi(p, backing_ptr, i)
					lb_addr_store(p, {node = elem_ptr.node, type = lit}, elem)
				}
			} else {
				// SLOW STORAGE

				for f, i in fields {
					if (f.bit_offset & 7) == 0 {
						unpacked_bit_size := u64(8 * checker.type_size_of(f.field_type))
						byte_size := (f.bit_size + 7) / 8

						if f.bit_offset + unpacked_bit_size <= total_bit_size {
							byte_size = unpacked_bit_size / 8
						}
						dst := lb_emit_ptr_offset(
							p,
							dst_byte_ptr,
							lb_const_int(p, checker.t_int, i64(f.bit_offset / 8)),
						)
						src := lb_address_from_load_or_generate_local(p, values[i])
						lb_mem_copy_non_overlapping(
							p,
							dst,
							src,
							lb_const_int(p, checker.t_uintptr, i64(byte_size)),
						)
					} else {
						dst := lb_addr_bit_field(
							lb_addr_get_ptr(p, v),
							f.field_type,
							i64(f.bit_offset),
							i64(f.bit_size),
						)
						lb_addr_store(p, dst, values[i])
					}
				}
			}
		} else {
			// individual storing
			for value, i in values {
				f := fields[i]
				dst := lb_addr_bit_field(
					lb_addr_get_ptr(p, v),
					f.field_type,
					i64(f.bit_offset),
					i64(f.bit_size),
				)
				lb_addr_store(p, dst, value)
			}
		}

		return v

	case checker.Type_Struct:
		if checker.is_type_soa_struct(type) {
			if len(cl.elems) == 0 {
				break
			}
			if bt.Struct.soa_kind == checker.StructSoa_Slice {
				array := lb_add_local_generated(p, cl.soa_backing, true)
				lb_build_soa_compound_lit_populate(p, expr, array, cl.soa_backing)
				lb_fill_soa_slice(
					p,
					v,
					lb_addr_get_ptr(p, array),
					i64(cl.soa_backing.Struct.soa_count),
				)
				break
			}
			lb_build_soa_compound_lit_populate(p, expr, v, type)
		} else {
			lb_build_addr_struct_compound_lit_populate(
				p,
				expr,
				type,
				v,
				&struct_consts,
			)
		}

	case checker.Type_Map:
		if len(cl.elems) == 0 {
			break
		}
		assert(
			(checker.Ast_file(expr).feature_flags &
					checker.OptInFeatureFlag_DynamicLiterals) !=
				0 ||
			checker.build_context.dynamic_literals,
		)

		err := lb_dynamic_map_reserve(
			p,
			lb_addr_get_ptr(p, v),
			2 * len(cl.elems),
			pos,
		)
		_ = err

		for elem in cl.elems {
			assert_ast_kind(elem, checker.Ast_FieldValue)
			fv := &elem.FieldValue

			key := lb_build_expr(p, fv.field)
			if key.is_address {
				key = lb_snapshot_value(p, key)
			}
			value := lb_build_expr(p, fv.value)
			lb_internal_dynamic_map_set(
				p,
				lb_addr_get_ptr(p, v),
				type,
				key,
				value,
				elem,
			)
		}

	case checker.Type_Array:
		if len(cl.elems) > 0 {
			lb_build_addr_compound_lit_store_constant(p, v, type, expr)

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

			dst_ptr := lb_addr_get_ptr(p, v)
			for &td in temp_data {
				index := i32(td.elem_index)
				td.gep = lb_emit_array_epi(p, dst_ptr, int(index))
			}

			lb_build_addr_compound_lit_assign_array(p, temp_data)
		}

	case checker.Type_EnumeratedArray:
		if len(cl.elems) > 0 {
			lb_build_addr_compound_lit_store_constant(p, v, type, expr)

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

			dst_ptr := lb_addr_get_ptr(p, v)
			index_offset := checker.exact_value_to_i64(bt.EnumeratedArray.min_value^)
			for &td in temp_data {
				index := i32(td.elem_index - index_offset)
				td.gep = lb_emit_array_epi(p, dst_ptr, int(index))
			}

			lb_build_addr_compound_lit_assign_array(p, temp_data)
		}

	case checker.Type_Slice:
		if len(cl.elems) > 0 {
			slice := lb_emit_const_value(p, type, checker.exact_value_compound(expr))

			data := lb_slice_elem(p, slice)

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

			for &td in temp_data {
				td.gep = lb_emit_ptr_offset(
					p,
					data,
					lb_const_int(p, checker.t_int, td.elem_index),
				)
			}

			lb_build_addr_compound_lit_assign_array(p, temp_data)

			{
				count := lb_slice_len(p, slice)
				lb_fill_slice(p, v, data, count)
			}
		}

	case checker.Type_FixedCapacityDynamicArray:
		if len(cl.elems) > 0 {
			// NOTE: the length isn't taken from the literal's constant, which is nil when its elements can't be constant
			dst_ptr := lb_addr_get_ptr(p, v)
			value := lb_emit_const_value(p, type, checker.exact_value_compound(expr))
			array_ptr := lb_emit_struct_ep(p, dst_ptr, 0)
			array_value := lb_emit_struct_ev(p, value, 0)
			lb_addr_store(
				p,
				{node = array_ptr.node, type = checker.type_deref(array_ptr.type)},
				array_value,
			)
			len_ptr := lb_emit_struct_ep(p, dst_ptr, 1)
			lb_emit_store(
				p,
				{node = len_ptr.node, type = checker.t_int},
				lb_const_int(p, checker.t_int, cl.max_count),
			)

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

			for &td in temp_data {
				index := i32(td.elem_index)
				td.gep = lb_emit_array_epi(p, dst_ptr, int(index))
			}

			lb_build_addr_compound_lit_assign_array(p, temp_data)
		}

	case checker.Type_DynamicArray:
		if len(cl.elems) == 0 {
			break
		}
		assert(
			(checker.Ast_file(expr).feature_flags &
					checker.OptInFeatureFlag_DynamicLiterals) !=
				0 ||
			checker.build_context.dynamic_literals,
		)

		et := bt.DynamicArray.elem
		size := lb_const_int(p, checker.t_int, checker.type_size_of(et))
		align := lb_const_int(p, checker.t_int, checker.type_align_of(et))

		item_count := max(cl.max_count, i64(len(cl.elems)))
		{
			args: [5]lbValue
			args[0] = lb_emit_conv(p, lb_addr_get_ptr(p, v), checker.t_rawptr)
			args[1] = size
			args[2] = align
			args[3] = lb_const_int(p, checker.t_int, item_count)
			args[4] = lb_emit_source_code_location_as_global(p, proc_name, pos)
			lb_emit_runtime_call(p, "__dynamic_array_reserve", args[:])
		}

		items := lb_generate_local_array(p, et, item_count)

		temp_data := make(
			[dynamic]lbCompoundLitElemTempData,
			0,
			len(cl.elems),
			checker.temporary_allocator(),
		)
		defer delete(temp_data)
		lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

		for &td in temp_data {
			td.gep = lb_emit_array_epi(p, items, int(td.elem_index))
		}
		lb_build_addr_compound_lit_assign_array(p, temp_data)

		{
			args: [6]lbValue
			args[0] = lb_emit_conv(p, lb_addr_get_ptr(p, v), checker.t_rawptr)
			args[1] = size
			args[2] = align
			args[3] = lb_emit_conv(p, items, checker.t_rawptr)
			args[4] = lb_const_int(p, checker.t_int, item_count)
			args[5] = lb_emit_source_code_location_as_global(p, proc_name, pos)
			lb_emit_runtime_call(p, "__dynamic_array_append", args[:])
		}

	case checker.Type_Basic:
		assert(checker.is_type_any(bt))
		if len(cl.elems) > 0 {
			lb_build_addr_compound_lit_store_constant(p, v, type, expr)
			field_names := [2]string{"data", "id"}
			field_types := [2]^Type{checker.t_rawptr, checker.t_typeid}

			for elem, field_index in cl.elems {
				elem := elem

				field_expr: lbValue
				index := field_index

				if elem.kind == checker.Ast_FieldValue {
					assert_ast_kind(elem, checker.Ast_FieldValue)
					fv := &elem.FieldValue
					sel := checker.lookup_field(bt, fv.field.Ident.interned, false)
					index = int(sel.index[0])
					elem = fv.value
				} else {
					_ = checker.type_and_value_of_expr(elem)
					sel := checker.lookup_field(
						bt,
						checker.string_interner_insert(field_names[field_index]),
						false,
					)
					index = int(sel.index[0])
				}

				field_expr = lb_build_expr(p, elem)

				assert(field_expr.type.kind != checker.Type_Tuple)

				ft := field_types[index]
				fv := lb_emit_conv(p, field_expr, ft)
				gep := lb_emit_struct_ep(p, lb_addr_get_ptr(p, v), i32(index))
				lb_emit_store(p, {node = gep.node, type = ft}, fv)
			}
		}

	case checker.Type_BitSet:
		sz := checker.type_size_of(type)
		if len(cl.elems) > 0 && sz > 0 {
			lower := lb_const_int(p, checker.t_int, bt.BitSet.lower)

			backing := checker.bit_set_to_int(type)
			if checker.is_type_array(backing) {
				base_it := checker.core_array_type(backing)
				bits_per_elem := 8 * checker.type_size_of(base_it)
				ebits := lb_const_int(p, checker.t_int, bits_per_elem)
				one := lb_emit_const_value(p, base_it, checker.exact_value_i64(1))

				arr_ptr := lb_addr_get_ptr(p, v)
				arr_ptr.type = checker.alloc_type_pointer(backing)

				for elem in cl.elems {
					assert(elem.kind != checker.Ast_FieldValue)
					expr := lb_build_expr(p, elem)
					assert(expr.type.kind != checker.Type_Tuple)

					e := lb_emit_conv(p, expr, checker.t_int)
					e = lb_emit_arith(p, .Token_Sub, e, lower, checker.t_int)

					elem_idx := lb_emit_arith(p, .Token_Quo, e, ebits, checker.t_int)
					bit_idx := lb_emit_arith(p, .Token_Mod, e, ebits, checker.t_int)

					e_ptr := lb_emit_array_ep(p, arr_ptr, elem_idx)
					bit := lb_emit_arith(
						p,
						.Token_Shl,
						one,
						lb_emit_conv(p, bit_idx, base_it),
						base_it,
					)
					e_addr := lbAddr {
						node = e_ptr.node,
						type = checker.type_deref(e_ptr.type),
					}
					old_value := lb_addr_load(p, e_addr)
					new_value := lb_emit_arith(p, .Token_Or, old_value, bit, base_it)
					lb_addr_store(p, e_addr, new_value)
				}
			} else {
				it := checker.bit_set_to_int(bt)
				one := lb_emit_const_value(p, it, checker.exact_value_i64(1))
				for elem in cl.elems {
					assert(elem.kind != checker.Ast_FieldValue)

					expr := lb_build_expr(p, elem)
					assert(expr.type.kind != checker.Type_Tuple)

					e := lb_emit_conv(p, expr, it)
					e = lb_emit_arith(p, .Token_Sub, e, lower, it)
					e = lb_emit_arith(p, .Token_Shl, one, e, it)

					old_value := lb_emit_transmute(p, lb_addr_load(p, v), it)
					new_value := lb_emit_arith(p, .Token_Or, old_value, e, it)
					new_value = lb_emit_transmute(p, new_value, type)
					lb_addr_store(p, v, new_value)
				}
			}
		}

	case checker.Type_Matrix:
		if len(cl.elems) > 0 {
			lb_build_addr_compound_lit_store_constant(p, v, type, expr)

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)

			dst_ptr := lb_addr_get_ptr(p, v)
			for &td in temp_data {
				td.gep = lb_emit_array_epi(p, dst_ptr, int(td.elem_index))
			}

			lb_build_addr_compound_lit_assign_array(p, temp_data)
		}

	case checker.Type_SimdVector:
		if len(cl.elems) > 0 {
			vector_value := lb_emit_const_value(
				p,
				type,
				checker.exact_value_compound(expr),
			)
			defer if p.current != nil && !p.current.terminated {
				lb_addr_store(p, v, vector_value)
			}
			if p.current == nil || p.current.terminated {
				break
			}

			temp_data := make(
				[dynamic]lbCompoundLitElemTempData,
				0,
				len(cl.elems),
				checker.temporary_allocator(),
			)
			defer delete(temp_data)

			lb_build_addr_compound_lit_populate(p, cl.elems, &temp_data, type)
			if p.current == nil || p.current.terminated {
				break
			}

			// TODO(bill): reduce the need for individual `insertelement` if a `shufflevector`
			// might be a better option
			for td in temp_data {
				if td.value.node != 0 {
					if td.elem_length > 0 {
						for k in 0 ..< td.elem_length {
							index := lb_const_int(p, checker.t_u32, td.elem_index + k)
							vector_value = lb_emit_simd_insert_element(
								p,
								vector_value,
								td.value,
								index,
								pos,
							)
							if p.current == nil || p.current.terminated {
								return v
							}
						}
					} else {
						index := lb_const_int(p, checker.t_u32, td.elem_index)
						vector_value = lb_emit_simd_insert_element(
							p,
							vector_value,
							td.value,
							index,
							pos,
						)
						if p.current == nil || p.current.terminated {
							return v
						}

					}
				}
			}
		}
	}

	return v

	assert_ast_kind :: proc(node: ^checker.Ast, kind: checker.AstKind) {
		if node.kind != kind {
			fmt.assertf(
				false,
				"expected '%s' got '%s'",
				checker.ast_strings[kind],
				checker.ast_strings[node.kind],
			)
		}
	}
}

// 7008–7484
lb_build_addr_internal :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbAddr {
	#partial switch expr.kind {
	case checker.Ast_Implicit:
		i := &expr.Implicit
		v: lbAddr
		#partial switch i.kind {
		case checker.Token_context:
			v = lb_find_or_generate_context_ptr(p)
		}

		assert(v.node != 0)
		return v

	case checker.Ast_Ident:
		if checker.is_blank_ident(expr) {
			val: lbAddr
			return val
		}
		e := checker.entity_of_node(expr)
		return lb_build_addr_from_entity(p, e, expr)

	case checker.Ast_BasicDirective:
		ptr := lb_address_from_load_or_generate_local(p, lb_build_expr(p, expr))
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_SelectorExpr:
		se := &expr.SelectorExpr
		if se.is_soa_column {
			ptr := lb_address_from_load_or_generate_local(
				p,
				lb_build_soa_column(p, expr),
			)
			return {node = ptr.node, type = checker.type_deref(ptr.type)}
		}
		if se.is_soa_split_view {
			ptr := lb_address_from_load_or_generate_local(
				p,
				lb_build_soa_split_view(p, expr),
			)
			return {node = ptr.node, type = checker.type_deref(ptr.type)}
		}
		sel_node := checker.unparen_expr(se.selector)
		if sel_node.kind == checker.Ast_Ident {
			selector := sel_node.Ident.interned
			tav := checker.type_and_value_of_expr(se.expr)

			if tav.mode == checker.Addressing_Invalid {
				// NOTE(bill): Imports
				imp := checker.entity_of_node(se.expr)
				if imp != nil {
					assert(imp.kind == checker.Entity_ImportName)
				}
				return lb_build_addr(p, checker.unparen_expr(se.selector))
			}

			if tav.mode == checker.Addressing_Type { 	// Addressing_Type
				sel := checker.lookup_field(tav.type, selector, true)
				if sel.pseudo_field {
					assert(
						sel.entity.kind == checker.Entity_Procedure ||
						sel.entity.kind == checker.Entity_ProcGroup,
					)
					e := checker.entity_of_node(sel_node)
					assert(e.kind == checker.Entity_Procedure)
					return lb_build_addr_from_entity(p, e, sel_node)
				}
				fmt.panicf("Unreachable %s", checker.string_interner_load(selector))
			}

			if se.swizzle_count > 0 {
				array_type := checker.base_type(checker.type_deref(tav.type))
				assert(
					array_type.kind == checker.Type_Array ||
					array_type.kind == checker.Type_SimdVector,
				)
				swizzle_count := se.swizzle_count
				swizzle_indices_raw := se.swizzle_indices
				swizzle_indices: [4]u8
				for i in 0 ..< swizzle_count {
					index := swizzle_indices_raw >> (i * 2) & 3
					swizzle_indices[i] = index
				}
				a: lbValue
				if checker.is_type_pointer(tav.type) {
					a = lb_build_expr(p, se.expr)
				} else {
					addr: lbAddr
					if checker.is_type_soa_pointer(tav.type) {
						// auto-deref p.xy, where p is soa pointer;
						// base p doesn't lower to an lbAddr_SoaVariable on its own
						// (it is a local holding the soa pointer), so build the element
						// addr here the same way an explicit p^ does
						addr = lb_addr_soa_variable_from_soa_ptr(
							p,
							lb_build_expr(p, se.expr),
						)
					} else {
						addr = lb_build_addr(p, se.expr)
					}
					if addr.kind == lbAddr_SoaVariable {
						// soa[i].xy
						type := checker.type_deref(expr.tav.type)
						if !checker.is_type_array(type) {
							fmt.panicf("%s", strings.to_string(checker.type_to_string(type)))
						}

						soa_indices := checker.permanent_slice_make(
							i32,
							int(swizzle_count),
						)
						for i in 0 ..< swizzle_count {
							soa_indices[i] = addr.soa.column + i32(swizzle_indices[i])
						}
						container := lbValue {
							node = addr.node,
							type = checker.alloc_type_pointer(addr.type),
						}
						return lb_addr_swizzle_soa(
							container,
							addr.soa.index,
							addr.soa.index_expr,
							type,
							soa_indices,
						)
					}

					// v.zyx.xy, compose with the inner swizzle so that it stays assignable
					type := checker.type_deref(expr.tav.type)
					#partial switch addr.kind {
					case lbAddr_Swizzle:
						for i in 0 ..< swizzle_count {
							swizzle_indices[i] = addr.swizzle.indices[swizzle_indices[i]]
						}
						base := lbValue {
							node = addr.node,
							type = checker.alloc_type_pointer(addr.type),
						}
						return lb_addr_swizzle(base, type, swizzle_count, swizzle_indices)
					case lbAddr_SwizzleLarge, lbAddr_SwizzleSoa:
						inner :=
							addr.swizzle_large.indices if addr.kind == lbAddr_SwizzleLarge else addr.swizzle_soa.indices
						indices := checker.permanent_slice_make(i32, int(swizzle_count))
						for i in 0 ..< swizzle_count {
							indices[i] = inner[swizzle_indices[i]]
						}
						base := lbValue {
							node = addr.node,
							type = checker.alloc_type_pointer(addr.type),
						}
						if addr.kind == lbAddr_SwizzleSoa {
							return lb_addr_swizzle_soa(
								base,
								addr.swizzle_soa.index,
								addr.swizzle_soa.index_expr,
								type,
								indices,
							)
						}
						return lb_addr_swizzle_large(base, type, indices)
					}
					a = lb_addr_get_ptr(p, addr)
				}

				type := checker.type_deref(expr.tav.type)
				assert(
					checker.is_type_array(type) || checker.is_type_simd_vector(type),
				)
				return lb_addr_swizzle(a, type, swizzle_count, swizzle_indices)
			}

			sel := checker.lookup_field(tav.type, selector, false)
			assert(sel.entity != nil)
			if sel.pseudo_field &&
			   (sel.entity.kind == checker.Entity_Procedure ||
					   sel.entity.kind == checker.Entity_ProcGroup) {
				e := checker.entity_of_node(sel_node)
				assert(e.kind == checker.Entity_Procedure)
				return lb_build_addr_from_entity(p, e, sel_node)
			}

			addr: lbAddr
			if checker.is_type_soa_pointer(tav.type) {
				// auto-deref p.bar, where p is an #soa pointer;
				// same lowering as an explicit p^.bar so `using` paths
				// go through lbAddr_SoaVariable instead of deep-GEP on the fat pointer
				addr = lb_addr_soa_variable_from_soa_ptr(p, lb_build_expr(p, se.expr))
			} else {
				addr = lb_build_addr(p, se.expr)
			}
			if p.current == nil || p.current.terminated do return {type = checker.type_of_expr(expr)}

			// NOTE(harold): Only allow ivar pseudo field access on indirect selectors.
			//				 It is incoherent otherwise as Objective-C objects are zero-sized.
			deref_type := checker.type_deref(tav.type)
			if tav.type.kind == checker.Type_Pointer &&
			   deref_type.kind == checker.Type_Named &&
			   deref_type.Named.type_name.TypeName.objc_ivar != nil {
				// NOTE(harold): We need to load the ivar from the current address and
				//				 replace addr with the loaded ivar addr to apply the selector load properly.
				return lb_emit_unsupported_addr(
					p,
					.Objective_C,
					checker.ast_token(expr).pos,
					checker.type_of_expr(expr),
				)
			}

			if sel.is_bit_field {
				sub_sel := sel
				sub_sel.index = checker.trim_selection(sel).index

				ptr := lb_addr_get_ptr(p, addr)
				if len(sub_sel.index) > 0 {
					ptr = lb_emit_deep_field_gep(p, ptr, sub_sel)
				}
				if checker.is_type_pointer(checker.type_deref(ptr.type)) {
					ptr = lb_emit_load_ptr(p, ptr)
				}

				bf_type := checker.type_deref(ptr.type)
				bf_type = checker.base_type(bf_type)
				assert(bf_type.kind == checker.Type_BitField)

				index := sel.index[len(sel.index) - 1]

				f := bf_type.BitField.fields[index]
				bit_size := bf_type.BitField.bit_sizes[index]
				bit_offset := bf_type.BitField.bit_offsets[index]

				return lb_addr_bit_field(ptr, f.type, bit_offset, i64(bit_size))
			}

			{
				if addr.kind == lbAddr_Map {
					v := lb_addr_load(p, addr)
					a := lb_address_from_load_or_generate_local(p, v)
					a = lb_emit_deep_field_gep(p, a, sel)
					return {node = a.node, type = checker.type_deref(a.type)}
				} else if addr.kind == lbAddr_Context {
					assert(len(sel.index) > 0)
					sel = checker.selection_combine(addr.ctx.sel, sel)
					addr.ctx.sel = sel
					addr.kind = lbAddr_Context
					return addr
				} else if addr.kind == lbAddr_SoaVariable {
					return lb_addr_soa_variable_select(p, addr, &sel)
				} else if addr.kind == lbAddr_Swizzle {
					assert(len(sel.index) > 0)
					// NOTE(bill): just patch the index in place
					sel.index[0] = i32(addr.swizzle.indices[sel.index[0]])
					addr = {
						node = addr.node,
						type = addr.type,
					}
				} else if addr.kind == lbAddr_SwizzleLarge {
					assert(len(sel.index) > 0)
					// NOTE(bill): just patch the index in place
					sel.index[0] = addr.swizzle_large.indices[sel.index[0]]
					addr = {
						node = addr.node,
						type = addr.type,
					}
				} else if addr.kind == lbAddr_SwizzleSoa {
					// soa[i].zyx.x
					assert(len(sel.index) == 1)
					container := lbValue {
						node = addr.node,
						type = checker.alloc_type_pointer(addr.type),
					}
					lb_emit_soa_index_bounds_check(
						p,
						container,
						addr.swizzle_soa.index,
						addr.swizzle_soa.index_expr,
					)
					field_index := addr.swizzle_soa.indices[sel.index[0]]
					return lb_addr_soa_field_elem(
						lb_soa_field_elem_ptr(
							p,
							container,
							field_index,
							addr.swizzle_soa.index,
						),
					)
				}

				a := lb_addr_get_ptr(p, addr)
				a = lb_emit_deep_field_gep(p, a, sel)
				return {node = a.node, type = checker.type_deref(a.type)}
			}
		} else {
			panic("Unsupported selector expression")
		}

	case checker.Ast_SelectorCallExpr:
		e := lb_build_expr(p, expr)
		ptr := lb_address_from_load_or_generate_local(p, e)
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_TypeAssertion:
		ta := &expr.TypeAssertion
		pos := checker.ast_token(expr).pos
		e := lb_build_expr(p, ta.expr)
		t := checker.type_deref(e.type)
		if checker.is_type_union(t) {
			type := checker.type_of_expr(expr)
			v := lb_add_local_generated(p, type, false)
			lb_addr_store(p, v, lb_emit_union_cast(p, e, type, pos))
			return v
		} else if checker.is_type_any(t) {
			type := checker.type_of_expr(expr)
			return lb_emit_any_cast_addr(p, e, type, pos)
		} else {
			fmt.panicf(
				"TODO(bill): type assertion %s",
				strings.to_string(checker.type_to_string(e.type)),
			)
		}

	case checker.Ast_UnaryExpr:
		ue := &expr.UnaryExpr
		#partial switch ue.op.kind {
		case checker.Token_And, checker.Token_Sub, checker.Token_Add:
			ptr := lb_build_expr(p, expr)
			ptr = lb_address_from_load_or_generate_local(p, ptr)
			return {node = ptr.node, type = checker.type_deref(ptr.type)}
		case:
			panic("Invalid unary expression for lb_build_addr")
		}

	case checker.Ast_BinaryExpr:
		v := lb_build_expr(p, expr)
		t := v.type
		if checker.is_type_pointer(t) {
			return {node = v.node, type = checker.type_deref(v.type)}
		}
		ptr := lb_address_from_load_or_generate_local(p, v)
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_IndexExpr:
		return lb_build_addr_index_expr(p, expr)

	case checker.Ast_MatrixIndexExpr:
		ie := &expr.MatrixIndexExpr
		t := checker.base_type(checker.type_of_expr(ie.expr))

		deref := checker.is_type_pointer(t)
		t = checker.base_type(checker.type_deref(t))

		m := lb_build_addr_ptr(p, ie.expr)
		if deref {
			m = lb_emit_load_ptr(p, m)
		}
		row_index := lb_build_expr(p, ie.row_index)
		column_index := lb_build_expr(p, ie.column_index)
		row_index = lb_emit_conv(p, row_index, checker.t_int)
		column_index = lb_emit_conv(p, column_index, checker.t_int)
		elem := lb_emit_matrix_ep(p, m, row_index, column_index)

		row_index_tv := checker.type_and_value_of_expr(ie.row_index)
		column_index_tv := checker.type_and_value_of_expr(ie.column_index)
		if row_index_tv.mode != checker.Addressing_Constant ||
		   column_index_tv.mode != checker.Addressing_Constant {
			row_count := lb_const_int(p, checker.t_int, t.Matrix.row_count)
			column_count := lb_const_int(p, checker.t_int, t.Matrix.column_count)
			lb_emit_matrix_bounds_check(
				p,
				checker.ast_token(ie.row_index),
				row_index,
				column_index,
				row_count,
				column_count,
			)
		}
		return {node = elem.node, type = checker.type_deref(elem.type)}

	case checker.Ast_SliceExpr:
		return lb_build_addr_slice_expr(p, expr)

	case checker.Ast_DerefExpr:
		de := &expr.DerefExpr
		t := checker.type_of_expr(de.expr)
		if checker.is_type_soa_pointer(t) {
			return lb_addr_soa_variable_from_soa_ptr(p, lb_build_expr(p, de.expr))
		}
		addr := lb_build_expr(p, de.expr)
		return {node = addr.node, type = checker.type_deref(addr.type, true)}

	case checker.Ast_CallExpr:
		ce := &expr.CallExpr
		builtin_id := checker.BuiltinProc_Invalid
		if ce.proc_.tav.mode == checker.Addressing_Builtin {
			e := checker.entity_of_node(ce.proc_)
			if e != nil {
				builtin_id = checker.BuiltinProcId(e.Builtin.id)
			} else {
				builtin_id = checker.BuiltinProc_DIRECTIVE
			}
		}
		tv := checker.type_and_value_of_expr(expr)
		if builtin_id == checker.BuiltinProc_swizzle &&
		   checker.is_type_array(tv.type) {
			// NOTE(bill, 2021-08-09): `swizzle` has some bizarre semantics so it needs to be
			// specialized here for to be addressable
			return lb_build_array_swizzle_addr(p, ce, &tv)
		}

		// NOTE(bill): This is make sure you never need to have an 'array_ev'
		e := lb_build_expr(p, expr)
		if p.current == nil || p.current.terminated do return {type = tv.type}
		ptr := lb_address_from_load_or_generate_local(p, e)
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_CompoundLit:
		return lb_build_addr_compound_lit(p, expr)

	case checker.Ast_TypeCast:
		tc := &expr.TypeCast
		type := checker.type_of_expr(expr)
		x := lb_build_expr(p, tc.expr)
		if p.current == nil || p.current.terminated do return {type = type}
		e: lbValue
		#partial switch tc.token.kind {
		case checker.Token_cast:
			e = lb_emit_conv(p, x, type)
		case checker.Token_transmute:
			e = lb_emit_transmute(p, x, type)
		case:
			panic("Invalid AST TypeCast")
		}
		v := lb_add_local_generated(p, type, false)
		lb_addr_store(p, v, e)
		return v

	case checker.Ast_AutoCast:
		ac := &expr.AutoCast
		return lb_build_addr(p, ac.expr)

	case checker.Ast_TernaryIfExpr:
		te := &expr.TernaryIfExpr
		incoming_values: [2]lbValue
		incoming_edges: [2]^lbEdge

		assert(te.y != nil)
		then := lb_create_block(p, "if.then")
		done := lb_create_block(p, "if.done") // NOTE(bill): Append later
		else_ := lb_create_block(p, "if.else")

		lb_build_cond(p, te.cond, then, else_)
		type := checker.type_of_expr(expr)
		if len(then.incoming) == 0 && len(else_.incoming) == 0 do return {type = type}
		lb_start_block(p, then)

		ptr_type := checker.alloc_type_pointer(checker.default_type(type))

		x := lb_build_addr_ptr(p, te.x)
		if p.current != nil && !p.current.terminated {
			incoming_values[0] = lb_emit_conv(p, x, ptr_type)
			incoming_edges[0] = lb_emit_jump(p, done)
		}
		lb_start_block(p, else_)

		y := lb_build_addr_ptr(p, te.y)
		if p.current != nil && !p.current.terminated {
			incoming_values[1] = lb_emit_conv(p, y, ptr_type)
			incoming_edges[1] = lb_emit_jump(p, done)
		}
		if len(done.incoming) == 0 do return {type = type}
		lb_start_block(p, done)

		res := lb_create_phi(p, "", ptr_type)
		for edge, i in incoming_edges {
			if edge != nil {
				lb_add_phi_incoming(res, edge, incoming_values[i])
			}
		}
		return {node = res.value.node, type = checker.type_deref(res.value.type)}

	case checker.Ast_OrElseExpr:
		ptr := lb_address_from_load_or_generate_local(p, lb_build_expr(p, expr))
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_OrReturnExpr:
		ptr := lb_address_from_load_or_generate_local(p, lb_build_expr(p, expr))
		return {node = ptr.node, type = checker.type_deref(ptr.type)}

	case checker.Ast_OrBranchExpr:
		be := &expr.OrBranchExpr
		block: ^lbBlock

		if be.label != nil {
			bb := lb_lookup_branch_blocks(p, be.label)
			#partial switch be.token.kind {
			case checker.Token_or_break:
				block = bb.break_
			case checker.Token_or_continue:
				block = bb.continue_
			}
		} else {
			for t := p.target_list; t != nil && block == nil; t = t.prev {
				if t.is_block {
					continue
				}

				#partial switch be.token.kind {
				case checker.Token_or_break:
					block = t.break_
				case checker.Token_or_continue:
					block = t.continue_
				}
			}
		}

		assert(block != nil)
		tv := checker.type_and_value_of_expr(expr)

		lhs, rhs: lbValue
		lb_emit_try_lhs_rhs(p, be.expr, tv, &lhs, &rhs)
		type := checker.default_type(tv.type)
		if lhs.node != 0 {
			lhs = lb_emit_conv(p, lhs, type)
		} else if type != nil && type != checker.t_invalid {
			lhs = lb_emit_const_nil(p, type)
		}

		then := lb_create_block(p, "or_branch.then")
		else_ := lb_create_block(p, "or_branch.else")

		lb_emit_if(p, lb_emit_try_has_value(p, rhs), then, else_)
		lb_start_block(p, else_)
		lb_emit_defer_stmts(p, lbDeferExit_Branch, block, expr)
		lb_emit_jump(p, block)
		lb_start_block(p, then)

		ptr := lb_address_from_load_or_generate_local(p, lhs)
		return {node = ptr.node, type = checker.type_deref(ptr.type)}
	}

	token_pos := checker.ast_token(expr).pos
	fmt.panicf(
		"Unexpected address expression\n\tAst: %s @ %s\n",
		checker.ast_strings[expr.kind],
		checker.token_pos_to_string(token_pos),
	)
}
