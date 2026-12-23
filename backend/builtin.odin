package backend

import "../checker"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/bac/amd64"
import "../vendored/odin-son/bac/ssa"

lb_builtin_unsigned_type :: proc(size: i64) -> ^Type {
	return checker.t_u128 if size == 16 else lb_scalar_bits_type(size)
}

lb_builtin_path_ended :: proc(p: ^lbProcedure) -> bool {
	return p.current == nil || p.current.terminated
}

lb_unsupported_builtin :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
	feature: lbUnsupportedFeature,
) -> lbValue {
	for arg in expr.CallExpr.args {
		arg := arg
		if arg.kind == checker.Ast_FieldValue {
			arg = arg.FieldValue.value
		}
		#partial switch checker.type_and_value_of_expr(arg).mode {
		case .Addressing_Value,
		     .Addressing_Variable,
		     .Addressing_MapIndex,
		     .Addressing_OptionalOk,
		     .Addressing_OptionalOkPtr,
		     .Addressing_Context,
		     .Addressing_SoaVariable,
		     .Addressing_SwizzleValue,
		     .Addressing_SwizzleVariable:
			lb_build_expr(p, arg)
			if lb_builtin_path_ended(p) do return {}
		}
	}
	return lb_emit_unsupported_value(
		p,
		feature,
		checker.ast_token(expr).pos,
		type,
		checker.builtin_procs[id].name,
	)
}

// bac has no node for cpuid or xgetbv; module-local helpers run them through
// the C ABI and write the registers to the result tuple.
lb_build_builtin_x86_query :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	@(static, rodata)
	CPUID := [?]u8 {
		0x53, // push rbx
		0x49, 0x89, 0xD0, // mov r8, rdx
		0x89, 0xF8, // mov eax, edi
		0x89, 0xF1, // mov ecx, esi
		0x0F, 0xA2, // cpuid
		0x41, 0x89, 0x00, // mov [r8], eax
		0x41, 0x89, 0x58, 0x04, // mov [r8 + 4], ebx
		0x41, 0x89, 0x48, 0x08, // mov [r8 + 8], ecx
		0x41, 0x89, 0x50, 0x0C, // mov [r8 + 12], edx
		0x5B, // pop rbx
		0xC3, // ret
	}
	@(static, rodata)
	XGETBV := [?]u8 {
		0x89, 0xF9, // mov ecx, edi
		0x0F, 0x01, 0xD0, // xgetbv
		0x89, 0x06, // mov [rsi], eax
		0x89, 0x56, 0x04, // mov [rsi + 4], edx
		0xC3, // ret
	}

	name, code := "odinc2.x86_cpuid", CPUID[:]
	if id == .BuiltinProc_x86_xgetbv {
		name, code = "odinc2.x86_xgetbv", XGETBV[:]
	}
	assert(checker.type_size_of(type) == 4 * i64(len(args) * 2))

	m := p.module
	lb_lock_symbols(m)
	if _, found := lb_lookup_member(m, name); !found {
		types := [3]^Type{checker.t_u32, checker.t_u32, checker.t_rawptr}
		types[len(args)] = checker.t_rawptr
		helper := checker.alloc_type_proc_from_types(
			&types[0],
			u32(len(args) + 1),
			nil,
			false,
			checker.ProcCC_CDecl,
		)
		symbol := u32(len(m.elf_procs))
		append(
			&m.elf_procs,
			Elf_Proc{name = name, binding = .Local, out = {code = code}},
		)
		lb_add_member(m, name, {kind = .Proc, id = symbol, type = helper})
	}
	lb_unlock_symbols(m)

	values: [3]lbValue
	for arg, i in args {
		x := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		values[i] = lb_emit_conv(p, x, checker.t_u32)
	}
	result := lb_add_local_generated(p, type, false)
	values[len(args)] = lb_addr_get_ptr(p, result)
	lb_emit_c_scalar_call(p, name, values[:len(args) + 1], nil)
	return lb_addr_load(p, result)
}

lb_build_builtin_syscall :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
) -> lbValue {
	assert(len(args) >= 1 && len(args) <= 7)
	values: [7]lbValue
	for arg, i in args {
		x := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		values[i] = lb_emit_conv(p, x, checker.t_uintptr)
	}
	return lb_emit_linux_amd64_syscall(p, values[:len(args)])
}

lb_emit_linux_amd64_syscall :: proc(
	p: ^lbProcedure,
	values: []lbValue,
) -> lbValue {
	assert(len(values) >= 1 && len(values) <= 7)
	b := lb_current_block(p)
	inputs: [bac.CALL_PREFIX + 7]bac.Node_ID
	inputs[0], inputs[1] = b.ctrl, b.mem
	for value, i in values {
		assert(value.type == checker.t_uintptr && !value.is_address)
		inputs[bac.CALL_PREFIX + i] = value.node
	}
	b.ctrl, b.mem = ssa.make_call(
		&p.ir,
		inputs[:bac.CALL_PREFIX + len(values)],
		{cid = max(u32), flags = {ccid = amd64.AMD64_LINUX_SYSCALL_CC}},
	)
	lb_retain(p, b.mem)
	return {
		lb_retain(p, ssa.add_call_ret(&p.ir, b.ctrl, .I64)),
		checker.t_uintptr,
		false,
		nil,
	}
}

lb_build_builtin_soa_copy_from_slice :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
) {
	ptr := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return
	offset := lb_build_expr(p, args[1])
	if lb_builtin_path_ended(p) do return
	slice := lb_build_expr(p, args[2])
	if lb_builtin_path_ended(p) do return

	array_type := checker.base_type(checker.type_deref(ptr.type))
	assert(checker.is_type_soa_dynamic_array(array_type))
	field_count := checker.soa_field_count(array_type)
	if field_count == 0 do return

	slice_type := checker.base_type(slice.type)
	assert(
		slice_type.kind == .Type_Slice &&
		checker.are_types_identical(
			slice_type.Slice.elem,
			array_type.Struct.soa_elem,
		),
	)
	arg_ptr := lb_slice_elem(p, slice)
	arg_len := lb_slice_len(p, slice)
	soa_array_len := lb_soa_struct_len(p, ptr)
	offset = lb_emit_conv(p, offset, checker.t_int)
	max_soa_len := lb_emit_arith(
		p,
		checker.Token_Sub,
		soa_array_len,
		offset,
		checker.t_int,
	)
	max_len := lb_emit_min(p, checker.t_int, arg_len, max_soa_len)

	columns: [16]lbValue
	if field_count <= len(columns) {
		for i in 0 ..< field_count {
			columns[i] = lb_emit_load_ptr(p, lb_emit_struct_ep(p, ptr, i32(i)))
		}
	}
	for i in 0 ..< field_count {
		column: lbValue
		if field_count <= len(columns) {
			column = columns[i]
		} else {
			column = lb_emit_load_ptr(p, lb_emit_struct_ep(p, ptr, i32(i)))
		}
		loop := lb_loop_start_runtime(p, max_len)
		index := lb_emit_arith(
			p,
			checker.Token_Add,
			loop.idx,
			offset,
			checker.t_int,
		)
		dst := lb_emit_ptr_offset(p, column, index)
		// Make sure it's ^T and not [^]T.
		dst.type = checker.alloc_type_multi_pointer_to_pointer(dst.type)
		src := lb_emit_ptr_offset(p, arg_ptr, loop.idx)
		src = lb_emit_soa_column_elem_ep(p, src, i32(i))

		t := checker.type_deref(dst.type)
		assert(checker.are_types_identical(t, checker.type_deref(src.type)))
		if field_count <= len(columns) {
			lb_emit_store(p, {node = dst.node, type = t}, lb_emit_load_ptr(p, src))
		} else {
			lb_mem_copy_non_overlapping(
				p,
				dst,
				src,
				lb_const_int(p, checker.t_int, checker.type_size_of(t)),
			)
		}
		lb_loop_end(p, loop)
	}
}

lb_build_builtin_math :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	t := checker.t_f32 if checker.type_size_of(type) == 4 else checker.t_f64
	name := "sqrtf" if t == checker.t_f32 else "sqrt"
	if id == .BuiltinProc_fused_mul_add {
		name = "fmaf" if t == checker.t_f32 else "fma"
	}
	values: [3]lbValue
	for arg, i in args {
		x := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		values[i] = lb_emit_conv(p, lb_emit_conv(p, x, type), t)
	}
	value := lb_emit_c_scalar_call(p, name, values[:len(args)], t)
	return lb_emit_conv(p, value, type)
}

lb_build_builtin_len_cap :: proc(
	p: ^lbProcedure,
	arg: ^checker.Ast,
	id: checker.BuiltinProcId,
) -> lbValue {
	v := lb_build_expr(p, arg)
	if lb_builtin_path_ended(p) do return {}
	t := checker.base_type(v.type)
	if checker.is_type_pointer(t) {
		v = lb_emit_load_ptr(p, v)
		t = checker.type_deref(t)
	}
	// Nothing runs between the load and reading the length, so the field is read
	// from the loaded-from storage and the eager aggregate copy is left dead.
	if addr, ok := lb_load_address(p, v); ok && v.is_address && addr.kind == lbAddr_Default {
		if checker.are_types_identical(addr.type, v.type) {
			ptr := lbValue {
				node = addr.node,
				type = checker.alloc_type_pointer(v.type),
			}
			is_cap := id == .BuiltinProc_cap
			if checker.is_type_soa_struct(t) {
				return is_cap ? lb_soa_struct_cap(p, ptr) : lb_soa_struct_len(p, ptr)
			}
			if checker.is_type_dynamic_array(t) {
				return lb_emit_load_ptr(p, lb_emit_struct_ep(p, ptr, 2 if is_cap else 1))
			}
			if checker.is_type_fixed_capacity_dynamic_array(t) && !is_cap {
				return lb_emit_load_ptr(p, lb_emit_struct_ep(p, ptr, 1))
			}
		}
	}
	if id == .BuiltinProc_cap {
		if checker.is_type_slice(t) do return lb_slice_len(p, v)
		if checker.is_type_dynamic_array(t) do return lb_dynamic_array_cap(p, v)
		if checker.is_type_map(t) do return lb_map_cap(p, v)
		if checker.is_type_soa_struct(t) do return lb_soa_struct_cap(p, v)
		panic("Unreachable")
	}
	if checker.is_type_cstring(t) do return lb_cstring_len(p, v)
	if checker.is_type_cstring16(t) do return lb_cstring16_len(p, v)
	if checker.is_type_string(t) || checker.is_type_string16(t) do return lb_string_len(p, v)
	if checker.is_type_slice(t) do return lb_slice_len(p, v)
	if checker.is_type_dynamic_array(t) do return lb_dynamic_array_len(p, v)
	if checker.is_type_fixed_capacity_dynamic_array(t) do return lb_fixed_capacity_dynamic_array_len(p, v)
	if checker.is_type_map(t) do return lb_map_len(p, v)
	if checker.is_type_soa_struct(t) do return lb_soa_struct_len(p, v)
	if checker.is_type_array(t) do panic("Array lengths are constant")
	panic("Unreachable")
}

lb_build_builtin_complex :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	args := expr.CallExpr.args
	fields: [4]lbValue
	for arg, index in args {
		arg, index := arg, index
		if id == .BuiltinProc_quaternion {
			assert(arg.kind == checker.Ast_FieldValue)
			field := arg.FieldValue.field
			assert(field.kind == checker.Ast_Ident)
			// @QuaternionLayout
			switch field.Ident.token.string {
			case "x", "imag":
				index = 0
			case "y", "jmag":
				index = 1
			case "z", "kmag":
				index = 2
			case "w", "real":
				index = 3
			case:
				panic("invalid quaternion field")
			}
			arg = arg.FieldValue.value
		}
		fields[index] = lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
	}
	elem := checker.base_complex_elem_type(type)
	for &field in fields[:len(args)] {
		field = lb_emit_conv(p, field, elem)
	}
	return lb_build_struct_value(p, type, raw_data(fields[:]), len(args))
}

lb_build_builtin_compress_values :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
	type: ^Type,
) -> lbValue {
	value_count := 0
	for arg in args {
		t := checker.base_type(checker.type_of_expr(arg))
		value_count += len(t.Tuple.variables) if checker.is_type_tuple(t) else 1
	}
	if value_count == 1 {
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_conv(p, x, type)
	}

	t := checker.base_type(type)
	assert(
		checker.is_type_struct(t) ||
		checker.is_type_tuple(t) ||
		checker.is_type_array_like(t),
	)
	dst := lb_add_local_generated(p, type, true)
	ptr := lb_addr_get_ptr(p, dst)
	index := 0
	for arg in args {
		x := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		tuple := checker.base_type(x.type)
		count := len(tuple.Tuple.variables) if checker.is_type_tuple(tuple) else 1
		for i in 0 ..< count {
			y := x
			if checker.is_type_tuple(tuple) {
				y = lb_emit_tuple_ev(p, x, i32(i))
			}
			fp: lbValue
			if checker.is_type_array_like(t) {
				fp = lb_emit_array_epi(p, ptr, index)
			} else {
				fp = lb_emit_struct_ep(p, ptr, i32(index))
			}
			elem := checker.type_deref(fp.type)
			lb_emit_store(p, {node = fp.node, type = elem}, lb_emit_conv(p, y, elem))
			index += 1
		}
	}
	assert(index == value_count)
	return lb_addr_load(p, dst)
}

lb_build_builtin_abs :: proc(p: ^lbProcedure, x: lbValue) -> lbValue {
	t := x.type
	if checker.is_type_unsigned(t) {
		return x
	}
	if checker.is_type_quaternion(t) {
		switch checker.type_size_of(t) {
		case 8:
			return lb_emit_runtime_call(p, "abs_quaternion64", {x})
		case 16:
			return lb_emit_runtime_call(p, "abs_quaternion128", {x})
		case 32:
			return lb_emit_runtime_call(p, "abs_quaternion256", {x})
		}
		panic("Unknown complex type")
	}
	if checker.is_type_complex(t) {
		switch checker.type_size_of(t) {
		case 4:
			return lb_emit_runtime_call(p, "abs_complex32", {x})
		case 8:
			return lb_emit_runtime_call(p, "abs_complex64", {x})
		case 16:
			return lb_emit_runtime_call(p, "abs_complex128", {x})
		}
		panic("Unknown complex type")
	}
	if checker.is_type_float(t) {
		bits_type: ^Type
		sign: u64
		switch checker.type_size_of(t) {
		case 2:
			bits_type, sign = checker.t_u16, 0x8000
		case 4:
			bits_type, sign = checker.t_u32, 0x80000000
		case 8:
			bits_type, sign = checker.t_u64, 0x8000000000000000
		case:
			panic("abs: unhandled float size")
		}
		if checker.is_type_different_to_arch_endianness(t) do sign = 0x80
		as_unsigned := lb_emit_transmute(p, x, bits_type)
		mask := lb_const_int(p, bits_type, transmute(i64)~sign)
		abs := lb_emit_arith(p, checker.Token_And, as_unsigned, mask, bits_type)
		return lb_emit_transmute(p, abs, t)
	}

	zero := lb_emit_const_nil(p, t)
	cond := lb_emit_comp(p, checker.Token_Lt, x, zero)
	neg := lb_emit_unary_arith(p, checker.Token_Sub, x, t)
	return lb_emit_select(p, cond, neg, x)
}

lb_build_builtin_overflow :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	tuple := checker.is_type_tuple(type)
	elem := type.Tuple.variables[0].type if tuple else type
	x := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return {}
	y := lb_build_expr(p, args[1])
	if lb_builtin_path_ended(p) do return {}
	x = lb_emit_conv(p, x, elem)
	y = lb_emit_conv(p, y, elem)
	subtract :=
		id == .BuiltinProc_overflow_sub || id == .BuiltinProc_saturating_sub
	multiply := id == .BuiltinProc_overflow_mul
	saturate :=
		id == .BuiltinProc_saturating_add || id == .BuiltinProc_saturating_sub
	op := checker.Token_Add
	if subtract do op = checker.Token_Sub
	if multiply do op = checker.Token_Mul
	value := lb_emit_arith(p, op, x, y, elem)
	if !tuple && !saturate do return value

	zero := lb_emit_const_nil(p, elem)
	signed := !checker.is_type_unsigned(elem)
	negative, overflow: lbValue
	if signed {
		negative = lb_emit_comp(p, checker.Token_Lt, x, zero)
	}
	if multiply {
		ok: bool
		overflow, ok = lb_builtin_mul_overflow_native(p, x, y, value, elem)
		if !ok do overflow = lb_builtin_mul_overflow(p, x, y, elem, negative)
	} else if signed {
		// Overflow flips the sign of a result whose operands agree in sign
		// (add) or disagree (subtract).
		// add: ((x ~ value) & (y ~ value)) < 0, subtract: ((x ~ y) & (x ~ value)) < 0
		lhs := lb_emit_arith(p, checker.Token_Xor, x, y if subtract else value, elem)
		rhs := lb_emit_arith(p, checker.Token_Xor, x if subtract else y, value, elem)
		flipped := lb_emit_arith(p, checker.Token_And, lhs, rhs, elem)
		overflow = lb_emit_comp(p, checker.Token_Lt, flipped, zero)
	} else if subtract {
		overflow = lb_emit_comp(p, checker.Token_Lt, x, y)
	} else {
		overflow = lb_emit_comp(p, checker.Token_Lt, value, x)
	}

	if saturate {
		limit := zero
		if signed {
			one := lb_emit_const_value(p, elem, checker.exact_value_i64(1))
			shift := lb_const_int(
				p,
				checker.t_int,
				8 * checker.type_size_of(elem) - 1,
			)
			minimum := lb_emit_arith(p, checker.Token_Shl, one, shift, elem)
			maximum := lb_emit_unary_arith(p, checker.Token_Xor, minimum, elem)
			limit = lb_emit_select(p, negative, minimum, maximum)
		} else if !subtract {
			limit = lb_emit_unary_arith(p, checker.Token_Xor, zero, elem)
		}
		return lb_emit_select(p, overflow, limit, value)
	}
	fields := [2]lbValue {
		value,
		lb_emit_conv(p, overflow, type.Tuple.variables[1].type),
	}
	return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
}

// Narrow products are exact in 64 bits; a 64-bit one compares its high half.
lb_builtin_mul_overflow_native :: proc(
	p: ^lbProcedure,
	x, y, value: lbValue,
	elem: ^Type,
) -> (
	overflow: lbValue,
	ok: bool,
) {
	core := checker.core_type(elem)
	size := checker.type_size_of(elem)
	if !checker.is_type_integer(core) ||
	   checker.is_type_different_to_arch_endianness(core) ||
	   size > 8 {
		return
	}
	signed := !checker.is_type_unsigned(core)
	wide := checker.t_i64 if signed else checker.t_u64
	if size < 8 {
		product := lb_emit_arith(
			p,
			checker.Token_Mul,
			lb_emit_conv(p, x, wide),
			lb_emit_conv(p, y, wide),
			wide,
		)
		narrowed := lb_emit_conv(p, lb_emit_conv(p, product, elem), wide)
		return lb_emit_comp(p, checker.Token_NotEq, product, narrowed), true
	}

	ux := lb_emit_transmute(p, x, checker.t_u64)
	uy := lb_emit_transmute(p, y, checker.t_u64)
	high := lb_emit_binop(p, .U_Mul_Hi, ux, uy)
	zero := lb_const_int(p, checker.t_u64, 0)
	if !signed {
		return lb_emit_comp(p, checker.Token_NotEq, high, zero), true
	}
	// The signed high half subtracts each operand where the other is negative.
	sign := lb_const_int(p, checker.t_u64, 63)
	x_mask := lb_emit_binop(p, .Shr, ux, sign)
	y_mask := lb_emit_binop(p, .Shr, uy, sign)
	high = lb_emit_binop(p, .Sub, high, lb_emit_binop(p, .And, x_mask, uy))
	high = lb_emit_binop(p, .Sub, high, lb_emit_binop(p, .And, y_mask, ux))
	low_sign := lb_emit_binop(p, .Shr, lb_emit_transmute(p, value, checker.t_u64), sign)
	return lb_emit_comp(p, checker.Token_NotEq, high, low_sign), true
}

lb_builtin_mul_overflow :: proc(
	p: ^lbProcedure,
	x, y: lbValue,
	elem: ^Type,
	x_negative: lbValue,
) -> lbValue {
	size := checker.type_size_of(elem)
	bits_type := lb_builtin_unsigned_type(size)
	mag_x := lb_emit_transmute(p, x, bits_type)
	mag_y := lb_emit_transmute(p, y, bits_type)
	zero := lb_emit_const_nil(p, bits_type)
	one := lb_emit_const_value(p, bits_type, checker.exact_value_i64(1))
	limit := lb_emit_unary_arith(p, checker.Token_Xor, zero, bits_type)
	if x_negative.node != 0 {
		y_negative := lb_emit_comp(
			p,
			checker.Token_Lt,
			y,
			lb_emit_const_nil(p, elem),
		)
		negative := lb_emit_comp(p, checker.Token_NotEq, x_negative, y_negative)
		mag_x = lb_emit_select(
			p,
			x_negative,
			lb_emit_unary_arith(p, checker.Token_Sub, mag_x, bits_type),
			mag_x,
		)
		mag_y = lb_emit_select(
			p,
			y_negative,
			lb_emit_unary_arith(p, checker.Token_Sub, mag_y, bits_type),
			mag_y,
		)
		shift := lb_const_int(p, checker.t_int, 8 * size - 1)
		negative_limit := lb_emit_arith(
			p,
			checker.Token_Shl,
			one,
			shift,
			bits_type,
		)
		positive_limit := lb_emit_arith(
			p,
			checker.Token_Sub,
			negative_limit,
			one,
			bits_type,
		)
		limit = lb_emit_select(p, negative, negative_limit, positive_limit)
	}

	// Divide magnitudes so MIN * -1 is handled without signed division overflow.
	nonzero := lb_emit_comp(p, checker.Token_NotEq, mag_y, zero)
	divisor := lb_emit_select(p, nonzero, mag_y, one)
	quotient := lb_emit_arith(p, checker.Token_Quo, limit, divisor, bits_type)
	too_large := lb_emit_comp(p, checker.Token_Gt, mag_x, quotient)
	return lb_emit_arith(p, checker.Token_And, nonzero, too_large, nonzero.type)
}

lb_emit_builtin_bit_intrinsic :: proc(
	p: ^lbProcedure,
	x: lbValue,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	if checker.is_type_simd_vector(type) {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			type,
			checker.builtin_procs[id].name,
		)
	}
	size := checker.type_size_of(type)
	bits_type := lb_builtin_unsigned_type(size)
	bits := lb_emit_transmute(p, lb_emit_conv(p, x, type), bits_type)
	lo := lb_emit_conv(p, bits, checker.t_u64)
	if size <= 8 {
		res := lb_emit_builtin_bit_word(p, lo, size * 8, id)
		return lb_emit_transmute(p, lb_emit_conv(p, res, bits_type), type)
	}

	shift := lb_const_int(p, checker.t_int, 64)
	hi := lb_emit_conv(
		p,
		lb_emit_arith(p, checker.Token_Shr, bits, shift, bits_type),
		checker.t_u64,
	)
	a := lb_emit_builtin_bit_word(p, lo, 64, id)
	b := lb_emit_builtin_bit_word(p, hi, 64, id)
	res: lbValue
	#partial switch id {
	case .BuiltinProc_reverse_bits:
		lower := lb_emit_conv(p, b, bits_type)
		upper := lb_emit_arith(
			p,
			checker.Token_Shl,
			lb_emit_conv(p, a, bits_type),
			shift,
			bits_type,
		)
		res = lb_emit_arith(p, checker.Token_Or, lower, upper, bits_type)
	case .BuiltinProc_count_ones, .BuiltinProc_count_zeros:
		res = lb_emit_conv(p, lb_emit_binop(p, .Add, a, b), bits_type)
	case .BuiltinProc_count_leading_zeros,
	     .BuiltinProc_count_leading_ones,
	     .BuiltinProc_count_trailing_zeros,
	     .BuiltinProc_count_trailing_ones:
		if id == .BuiltinProc_count_leading_zeros ||
		   id == .BuiltinProc_count_leading_ones {
			a, b = b, a
		}
		word_width := lb_const_int(p, checker.t_u64, 64)
		a_blank := lb_emit_compare(p, .Eq, a, word_width)
		total := lb_emit_binop(p, .Add, a, b)
		res = lb_emit_conv(p, lb_emit_select(p, a_blank, total, a), bits_type)
	case:
		panic("invalid bit builtin")
	}
	return lb_emit_transmute(p, res, type)
}

lb_emit_builtin_bit_word :: proc(
	p: ^lbProcedure,
	x: lbValue,
	width: i64,
	id: checker.BuiltinProcId,
) -> lbValue {
	x := x
	if id == .BuiltinProc_count_trailing_ones ||
	   id == .BuiltinProc_count_leading_ones {
		mask := lb_const_int(
			p,
			checker.t_u64,
			transmute(i64)(max(u64) >> uint(64 - width)),
		)
		x = lb_emit_binop(p, .Xor, x, mask)
	}
	if id == .BuiltinProc_reverse_bits {
		masks := [?]u64 {
			0x5555555555555555,
			0x3333333333333333,
			0x0f0f0f0f0f0f0f0f,
			0x00ff00ff00ff00ff,
			0x0000ffff0000ffff,
			0x00000000ffffffff,
		}
		for mask_bits, i in masks {
			mask := lb_const_int(p, checker.t_u64, transmute(i64)mask_bits)
			shift := lb_const_int(p, checker.t_u64, 1 << uint(i))
			a := lb_emit_binop(p, .And, x, mask)
			b := lb_emit_binop(p, .And, lb_emit_binop(p, .U_Shr, x, shift), mask)
			x = lb_emit_binop(p, .Or, lb_emit_binop(p, .Shl, a, shift), b)
		}
		if width < 64 {
			x = lb_emit_binop(
				p,
				.U_Shr,
				x,
				lb_const_int(p, checker.t_u64, 64 - width),
			)
		}
		return x
	}

	if id == .BuiltinProc_count_trailing_zeros ||
	   id == .BuiltinProc_count_trailing_ones {
		// The sentinel bit makes the input nonzero, so the count is the width for zero.
		if width < 64 {
			x = lb_emit_binop(
				p,
				.Or,
				x,
				lb_const_int(p, checker.t_u64, 1 << uint(width)),
			)
		}
		// bac's Ctz is tzcnt, which decodes as bsf without BMI1; both agree on a
		// nonzero input, and the zero case is selected explicitly.
		count := lb_retain(p, bac.add_un_op(&p.ir, "ctz", .Ctz, .I64, x.node))
		res := lbValue{count, checker.t_u64, false, nil}
		if width < 64 do return res
		zero := lb_emit_compare(p, .Eq, x, lb_const_int(p, checker.t_u64, 0))
		return lb_emit_select(p, zero, lb_const_int(p, checker.t_u64, 64), res)
	}

	if id == .BuiltinProc_count_leading_zeros ||
	   id == .BuiltinProc_count_leading_ones {
		// Smearing the highest set bit down leaves exactly width - clz ones.
		for shift := i64(1); shift < width; shift <<= 1 {
			shifted := lb_emit_binop(
				p,
				.U_Shr,
				x,
				lb_const_int(p, checker.t_u64, shift),
			)
			x = lb_emit_binop(p, .Or, x, shifted)
		}
		ones := lb_emit_word_popcount(p, x)
		return lb_emit_binop(p, .Sub, lb_const_int(p, checker.t_u64, width), ones)
	}

	count := lb_emit_word_popcount(p, x)
	if id == .BuiltinProc_count_zeros {
		return lb_emit_binop(p, .Sub, lb_const_int(p, checker.t_u64, width), count)
	}
	return count
}

lb_emit_word_popcount :: proc(p: ^lbProcedure, x: lbValue) -> lbValue {
	if lb_target_has_feature("popcnt") {
		count := bac.add_un_op(&p.ir, "popcnt", .Popcnt, .I64, x.node)
		return {lb_retain(p, count), checker.t_u64, false, nil}
	}

	// Linux amd64's baseline does not promise POPCNT.
	x := x
	masks := [?]u64{0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f}
	for mask_bits, i in masks {
		mask := lb_const_int(p, checker.t_u64, transmute(i64)mask_bits)
		shift := lb_const_int(p, checker.t_u64, 1 << uint(i))
		a := lb_emit_binop(p, .And, x, mask)
		b := lb_emit_binop(p, .And, lb_emit_binop(p, .U_Shr, x, shift), mask)
		x = lb_emit_binop(p, .Add, a, b)
	}
	bytes := lb_const_int(p, checker.t_u64, 0x0101010101010101)
	count := lb_emit_binop(p, .Mul, x, bytes)
	return lb_emit_binop(p, .U_Shr, count, lb_const_int(p, checker.t_u64, 56))
}

// The resolved feature set is complete before code generation and only read
// afterwards, so worker threads can query it without locking.
lb_target_has_feature :: proc(name: string) -> bool {
	set := &checker.build_context.target_features_set
	plus: [64]u8
	minus: [64]u8
	assert(len(name) < len(plus))
	plus[0], minus[0] = '+', '-'
	copy(plus[1:], name)
	copy(minus[1:], name)
	plus_name := string(plus[:len(name) + 1])
	minus_name := string(minus[:len(name) + 1])
	enabled :=
		checker.string_set_exists(set, name) ||
		checker.string_set_exists(set, plus_name)
	return enabled && !checker.string_set_exists(set, minus_name)
}

lb_build_builtin_unaligned :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	id: checker.BuiltinProcId,
) -> lbValue {
	args := expr.CallExpr.args
	elem := checker.type_deref(checker.type_of_expr(args[0]))
	ptr := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return {}
	// Scalar SSE loads and stores do not require alignment, so a float is
	// accessed in place instead of through a stack copy.
	core := checker.core_type(elem)
	in_place :=
		checker.is_type_float(core) &&
		(checker.type_size_of(core) == 4 || checker.type_size_of(core) == 8) &&
		!checker.is_type_different_to_arch_endianness(core)
	if in_place && id == .BuiltinProc_unaligned_store {
		src := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		lb_emit_store(p, {node = ptr.node, type = elem}, lb_emit_conv(p, src, elem))
		return {}
	}
	if in_place do return lb_emit_load(p, {node = ptr.node, type = elem})
	len := lb_const_int(p, checker.t_int, checker.type_size_of(elem))
	if id == .BuiltinProc_unaligned_store {
		src := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		src = lb_emit_conv(p, src, elem)
		src_ptr := lb_address_from_load_or_generate_local(p, src)
		lb_mem_copy_non_overlapping(p, ptr, src_ptr, len)
		return {}
	}
	dst := lb_add_local_generated(p, elem, false)
	lb_mem_copy_non_overlapping(p, lb_addr_get_ptr(p, dst), ptr, len)
	return lb_addr_load(p, dst)
}

// Odin's Atomic_Memory_Order and bac.Memory_Order list the orders in the same
// sequence.
lb_atomic_memory_order :: proc(arg: ^checker.Ast) -> bac.Memory_Order {
	order := checker.exact_value_to_i64(
		checker.type_and_value_of_expr(arg).value,
	)
	assert(0 <= order && order <= i64(max(bac.Memory_Order)))
	return bac.Memory_Order(order)
}

// The bac atomic nodes take integers only; a float travels as its bits, which
// is also how LLVM compares the expected value of a compare-exchange.
lb_atomic_bits_dt :: proc(dt: bac.Node_Datatype) -> bac.Node_Datatype {
	#partial switch dt {
	case .F32:
		return .I32
	case .F64:
		return .I64
	}
	assert(dt in bac.INT_DTS)
	return dt
}

lb_atomic_operand :: proc(
	p: ^lbProcedure,
	value: lbValue,
	elem: ^Type,
) -> bac.Node_ID {
	value := lb_emit_conv(p, value, elem)
	if value.node == 0 && value.static_value != nil {
		value = lb_materialize_static_value(p, value)
	}
	assert(value.node != 0 && !value.is_address)
	dt := lb_scalar_dt(elem)
	bits := lb_atomic_bits_dt(dt)
	if bits == dt do return value.node
	return lb_retain(
		p,
		bac.add_un_op(&p.ir, "atomic.bits", .Cast, bits, value.node),
	)
}

lb_atomic_result :: proc(
	p: ^lbProcedure,
	node: bac.Node_ID,
	type: ^Type,
) -> lbValue {
	node := lb_retain(p, node)
	dt := lb_scalar_dt(type)
	if dt != lb_atomic_bits_dt(dt) {
		node = lb_retain(p, bac.add_un_op(&p.ir, "atomic.value", .Cast, dt, node))
	}
	return {node, type, false, nil}
}

// bac's Read and Write are single accesses of a scalar or a 128-bit vector; an
// other aggregate would need several, which is how LLVM splits it, but bac has
// no ordering between the parts. The runtime's SIMD scans read a vector, alone
// or as the only field of an under-aligned struct.
lb_build_builtin_volatile :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	args := expr.CallExpr.args
	elem := checker.type_deref(checker.type_of_expr(args[0]))
	is_vector := lb_is_volatile_v128(elem)
	if !is_vector &&
	   (lb_type_is_address(elem) || checker.type_size_of(elem) == 0) {
		return lb_unsupported_builtin(p, expr, type, id, .Volatile)
	}

	dst := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return {}
	elem = checker.type_deref(dst.type)
	dt := bac.Node_Datatype.V128 if is_vector else lb_scalar_dt(elem)

	if id == .BuiltinProc_volatile_load {
		b := lb_current_block(p)
		value, mem := ssa.make_read(
			&p.ir,
			"volatile.load",
			dt,
			b.ctrl,
			b.mem,
			dst.node,
		)
		b.mem = lb_retain(p, mem)
		value = lb_retain(p, value)
		if !is_vector do return {value, elem, false, nil}

		slot := lb_add_local_generated(p, elem, false)
		b = lb_current_block(p)
		b.mem = lb_retain(
			p,
			bac.add_store(&p.ir, "volatile.load", b.ctrl, b.mem, slot.node, value),
		)
		return {node = slot.node, type = elem, is_address = true}
	}

	val := lb_build_expr(p, args[1])
	if lb_builtin_path_ended(p) do return {}
	val = lb_emit_conv(p, val, elem)
	if val.node == 0 && val.static_value != nil {
		val = lb_materialize_static_value(p, val)
	}
	assert(val.node != 0 && val.is_address == is_vector)
	b := lb_current_block(p)
	node := val.node
	if is_vector {
		node = lb_retain(
			p,
			ssa.add_load(&p.ir, "volatile.store", .V128, b.ctrl, b.mem, node),
		)
	}
	b.mem = lb_retain(
		p,
		bac.add_write(&p.ir, "volatile.store", b.ctrl, b.mem, dst.node, node),
	)
	return {}

	lb_is_volatile_v128 :: proc(type: ^Type) -> bool {
		t := checker.base_type(type)
		if t.kind == .Type_Struct && len(t.Struct.fields) == 1 {
			t = t.Struct.fields[0].type
		}
		return lb_is_simd_v128(t) && checker.type_size_of(type) == 16
	}
}

lb_build_builtin_atomic :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	type: ^Type,
	id: checker.BuiltinProcId,
) -> lbValue {
	args := expr.CallExpr.args
	#partial switch id {
	case .BuiltinProc_atomic_thread_fence, .BuiltinProc_atomic_signal_fence:
		if lb_builtin_path_ended(p) do return {}
		// A signal fence only orders against a handler on the same thread, so
		// it is a compiler barrier and emits no instruction.
		order := bac.Memory_Order.Relaxed
		if id == .BuiltinProc_atomic_thread_fence {
			order = lb_atomic_memory_order(args[0])
		}
		b := lb_current_block(p)
		b.mem = lb_retain(p, bac.add_fence(&p.ir, "fence", b.ctrl, b.mem, order))
		return {}
	}

	// bac has no 16-byte atomics (cmpxchg16b); the checker accepts them only
	// with cx16.
	elem := checker.type_deref(checker.type_of_expr(args[0]))
	if checker.type_size_of(elem) > 8 {
		return lb_unsupported_builtin(p, expr, type, id, .Atomic)
	}

	order, failure :=
		bac.Memory_Order.Sequentially_Consistent,
		bac.Memory_Order.Sequentially_Consistent
	#partial switch id {
	case .BuiltinProc_atomic_load_explicit:
		order = lb_atomic_memory_order(args[1])
	case .BuiltinProc_atomic_store_explicit,
	     .BuiltinProc_atomic_add_explicit,
	     .BuiltinProc_atomic_sub_explicit,
	     .BuiltinProc_atomic_and_explicit,
	     .BuiltinProc_atomic_nand_explicit,
	     .BuiltinProc_atomic_or_explicit,
	     .BuiltinProc_atomic_xor_explicit,
	     .BuiltinProc_atomic_exchange_explicit:
		order = lb_atomic_memory_order(args[2])
	case .BuiltinProc_atomic_compare_exchange_strong_explicit,
	     .BuiltinProc_atomic_compare_exchange_weak_explicit:
		order = lb_atomic_memory_order(args[3])
		failure = lb_atomic_memory_order(args[4])
	}

	dst := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return {}
	elem = checker.type_deref(dst.type)
	bits := lb_atomic_bits_dt(lb_scalar_dt(elem))

	#partial switch id {
	case .BuiltinProc_atomic_load, .BuiltinProc_atomic_load_explicit:
		b := lb_current_block(p)
		value, mem := ssa.make_atomic_load(
			&p.ir,
			"atomic.load",
			bits,
			b.ctrl,
			b.mem,
			dst.node,
			order,
		)
		b.mem = lb_retain(p, mem)
		return lb_atomic_result(p, value, elem)

	case .BuiltinProc_atomic_store, .BuiltinProc_atomic_store_explicit:
		val := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		node := lb_atomic_operand(p, val, elem)
		b := lb_current_block(p)
		b.mem = lb_retain(
			p,
			bac.add_atomic_store(
				&p.ir,
				"atomic.store",
				b.ctrl,
				b.mem,
				dst.node,
				node,
				order,
			),
		)
		return {}

	case .BuiltinProc_atomic_compare_exchange_strong,
	     .BuiltinProc_atomic_compare_exchange_strong_explicit,
	     .BuiltinProc_atomic_compare_exchange_weak,
	     .BuiltinProc_atomic_compare_exchange_weak_explicit:
		old_value := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		new_value := lb_build_expr(p, args[2])
		if lb_builtin_path_ended(p) do return {}
		expected := lb_atomic_operand(p, old_value, elem)
		desired := lb_atomic_operand(p, new_value, elem)
		// bac's compare-exchange does not fail spuriously, which is a valid weak
		// compare-exchange as well.
		b := lb_current_block(p)
		previous, mem := ssa.make_atomic_cas(
			&p.ir,
			"atomic.cas",
			b.ctrl,
			b.mem,
			dst.node,
			expected,
			desired,
			order,
			failure,
		)
		b.mem = lb_retain(p, mem)
		result := lb_atomic_result(p, previous, elem)
		if !checker.is_type_tuple(type) do return result
		ok := lbValue {
			lb_retain(
				p,
				bac.add_bin_op(&p.ir, "atomic.ok", .Eq, .I8, previous, expected),
			),
			checker.t_bool,
			false,
			nil,
		}
		fields := [2]lbValue {
			result,
			lb_emit_conv(p, ok, type.Tuple.variables[1].type),
		}
		return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
	}

	op: bac.Atomic_Op
	#partial switch id {
	case .BuiltinProc_atomic_add, .BuiltinProc_atomic_add_explicit:
		op = .Add
	case .BuiltinProc_atomic_sub, .BuiltinProc_atomic_sub_explicit:
		op = .Sub
	case .BuiltinProc_atomic_and, .BuiltinProc_atomic_and_explicit:
		op = .And
	case .BuiltinProc_atomic_nand, .BuiltinProc_atomic_nand_explicit:
		op = .Nand
	case .BuiltinProc_atomic_or, .BuiltinProc_atomic_or_explicit:
		op = .Or
	case .BuiltinProc_atomic_xor, .BuiltinProc_atomic_xor_explicit:
		op = .Xor
	case .BuiltinProc_atomic_exchange, .BuiltinProc_atomic_exchange_explicit:
		op = .Exchange
	case:
		panic("invalid atomic operation")
	}
	// Only exchange accepts a float; for a bit_set the operations act on the
	// underlying integer, not with Odin's set + and -.
	val := lb_build_expr(p, args[1])
	if lb_builtin_path_ended(p) do return {}
	node := lb_atomic_operand(p, val, elem)
	b := lb_current_block(p)
	previous, mem := ssa.make_atomic_rmw(
		&p.ir,
		"atomic.rmw",
		op,
		b.ctrl,
		b.mem,
		dst.node,
		node,
		order,
	)
	b.mem = lb_retain(p, mem)
	return lb_atomic_result(p, previous, type)
}
