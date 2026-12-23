package backend

import "../checker"
import "../host"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/bac/amd64"
import "../vendored/odin-son/bac/ssa"
import "../vendored/odin-son/utils/arna"
import "base:intrinsics"
import "base:runtime"
import "core:slice"

Type :: checker.Type

lbValue :: struct {
	node:         bac.Node_ID,
	type:         ^Type,
	is_address:   bool,
	static_value: ^lbStaticValue,
}

lbAddr :: struct {
	node:           bac.Node_ID,
	type:           ^Type,
	using metadata: lbAddrMetadata,
}

lbAddressInfo :: struct {
	alignment: i64,
	is_local:  bool,
}

lbProcedure :: struct {
	ir:                   bac.Proc,
	allocator:            runtime.Allocator,
	entry, current, exit: ^lbBlock,
	result:               ^lbPhi,
	root_mem:             bac.Node_ID,
	retained:             [dynamic]bac.Node_ID,
	load_addresses:       map[bac.Node_ID]lbAddr,
	address_info:         map[bac.Node_ID]lbAddressInfo,
	compound_locals:      map[^checker.Ast]lbAddr,
	params:               []bac.Param_Spec,
	finished:             bool,
	abi_body:             ^lbAbiBodyStorage,
	abi_parent:           ^lbProcedure,
	abi_results:          [dynamic; 2]^lbPhi,
	abi_context:          lbValue,
	// The pending sret destination is a local declared by this very call.
	sret_dst_fresh:       bool,
	using metadata:       lbProcedureMetadata,
}

lb_begin_procedure :: proc(
	p: ^lbProcedure,
	graph: ^arna.Allocator,
	temps: ^arna.Temps,
	params: []^Type,
	result: ^Type,
	allocator := context.allocator,
) -> []lbValue {
	p^ = {
		allocator = allocator,
	}
	lb_begin_graph(p, graph, temps, result)

	used: [2]int
	gen: ssa.Param_Gen
	values := make([]lbValue, len(params), allocator)
	for t, i in params {
		dt := lb_scalar_dt(t)
		spilled := lb_scalar_arg_spilled(&used, dt)
		mem, param := ssa.arg_gen_next(
			&p.ir,
			p.entry.mem,
			&gen,
			"arg",
			{dt = {dt}, scalar = true, spilled = spilled},
		)
		p.entry.mem = mem
		values[i] = {
			node = lb_retain(p, param),
			type = t,
		}
	}
	{context.allocator = allocator; p.params = ssa.arg_gen_finalize(&p.ir, &gen)}
	return values
}

lb_begin_graph :: proc(
	p: ^lbProcedure,
	graph: ^arna.Allocator,
	temps: ^arna.Temps,
	result: ^Type = nil,
) {
	allocator := p.allocator
	p.retained.allocator = allocator
	p.call_stack.allocator = allocator
	p.blocks.allocator = allocator
	p.load_addresses = make(map[bac.Node_ID]lbAddr, allocator)
	p.address_info = make(map[bac.Node_ID]lbAddressInfo, allocator)
	p.compound_locals = make(map[^checker.Ast]lbAddr, allocator)
	p.root_mem = ssa.start_proc(&p.ir, graph, temps)
	// NOTE: tools/backend-spike builds procedures without a module
	if p.module != nil do p.ir.stats = lb_worker_stats(p.module.backend_pool)
	p.entry = lb_create_block(p, "entry")
	p.entry.started = true
	p.entry.head, p.entry.ctrl = p.ir.entry, p.ir.entry
	p.entry.memory, p.entry.mem = p.root_mem, p.root_mem
	lb_retain(p, p.root_mem)

	p.exit = lb_create_block(p, "return")
	lb_start_block(p, p.exit)
	if result != nil do p.result = lb_create_phi(p, "result", result)
	p.exit.terminated = true
	lb_start_block(p, p.entry)

}

lb_scalar_arg_spilled :: proc(used: ^[2]int, dt: bac.Node_Datatype) -> bool {
	cc := &amd64.CC_TABLE[amd64.AMD64_SYSTEMV_CC]
	class := amd64.SPEC.datatype_to_reg_kind[dt]
	assert(int(class) < len(used))
	used[class] += 1
	return used[class] > len(cc.args[class])
}

lb_scalar_dt :: proc(type: ^Type) -> bac.Node_Datatype {
	t := checker.default_type(checker.base_type(type))
	if t.kind == .Type_Enum do return lb_scalar_dt(t.Enum.base_type)
	if t.kind == .Type_BitSet do return lb_scalar_dt(checker.bit_set_to_int(t))
	if t.kind == .Type_Pointer ||
	   t.kind == .Type_MultiPointer ||
	   t.kind == .Type_Proc {
		return .I64
	}
	assert(t.kind == .Type_Basic)
	#partial switch t.Basic.kind {
	case .Basic_f16, .Basic_f16le, .Basic_f16be:
		return .I16
	case .Basic_f32, .Basic_f32le, .Basic_f32be:
		return .F32
	case .Basic_f64, .Basic_f64le, .Basic_f64be:
		return .F64
	case .Basic_int,
	     .Basic_uint,
	     .Basic_uintptr,
	     .Basic_rawptr,
	     .Basic_cstring,
	     .Basic_cstring16,
	     .Basic_typeid:
		return .I64
	}
	assert(checker.is_type_integer(t) || checker.is_type_boolean(t))
	size := checker.type_size_of(t)
	assert(size == 1 || size == 2 || size == 4 || size == 8)
	@(static, rodata)
	datatype := [9]bac.Node_Datatype {
		1 = .I8,
		2 = .I16,
		4 = .I32,
		8 = .I64,
	}
	return datatype[size]
}

// E2 and E8 choose which types require memory-backed values.
lb_type_is_address :: proc(type: ^Type) -> bool {
	t := checker.default_type(checker.base_type(type))
	#partial switch t.kind {
	case .Type_Pointer, .Type_MultiPointer, .Type_Proc:
		return false
	case .Type_Enum:
		return lb_type_is_address(t.Enum.base_type)
	case .Type_BitSet:
		size := checker.type_size_of(t)
		return size != 1 && size != 2 && size != 4 && size != 8
	case .Type_Basic:
		return(
			lb_is_type_aggregate(t) ||
			checker.is_type_integer(t) && checker.type_size_of(t) > 8 \
		)
	case .Type_Tuple:
		if len(t.Tuple.variables) == 1 {
			return lb_type_is_address(t.Tuple.variables[0].type)
		}
	}
	return true
}

lb_current_block :: proc(p: ^lbProcedure) -> ^lbBlock {
	assert(!p.finished && p.current != nil && !p.current.terminated)
	return p.current
}

lb_retain :: proc(p: ^lbProcedure, node: bac.Node_ID) -> bac.Node_ID {
	// Scope inputs track replacement nodes while the raw CFG is still being sealed.
	n := len(p.retained) - 1
	// bac stores the user input index in an eight-bit field.
	if n < 0 || bac.get_node(&p.ir, p.retained[n]).input_count >= 256 {
		scope := ssa.add_scope(&p.ir, "hold", p.ir.entry)
		bac.pin(&p.ir, scope)
		append(&p.retained, scope)
		n += 1
	}
	bac.connect(&p.ir, p.retained[n], node)
	return node
}

lb_const_int :: proc(p: ^lbProcedure, type: ^Type, bits: i64) -> lbValue {
	core := checker.core_type(type)
	if core.kind == .Type_BitSet {
		core = checker.bit_set_to_int(core)
	}
	if checker.is_type_integer_128bit(core) {
		low, high := bits, bits >> 63
		if checker.is_type_different_to_arch_endianness(core) {
			low, high =
				i64(intrinsics.byte_swap(u64(high))),
				i64(intrinsics.byte_swap(u64(low)))
		}
		value := lb_wide_from_words(
			p,
			core,
			lb_const_int(p, checker.t_u64, low),
			lb_const_int(p, checker.t_u64, high),
		)
		value.type = type
		return value
	}
	dt := lb_scalar_dt(type)
	assert(dt not_in bac.FLOAT_DTS)
	return {
		lb_retain(p, bac.add_c_int(&p.ir, "int", dt, bits)),
		type,
		false,
		nil,
	}
}

lb_const_float :: proc(p: ^lbProcedure, type: ^Type, value: f64) -> lbValue {
	dt := lb_scalar_dt(type)
	assert(dt in bac.FLOAT_DTS)
	bits := transmute(i64)value
	return {
		lb_retain(p, bac.add_c_int(&p.ir, "float", dt, bits)),
		type,
		false,
		nil,
	}
}

lb_emit_symbol_value :: proc(p: ^lbProcedure, symbol: lbSymbol) -> lbValue {
	assert(symbol.type != nil)
	switch symbol.kind {
	case .Proc:
		node := bac.add_proc_addr(&p.ir, "proc", symbol.id)
		return {lb_retain(p, node), symbol.type, false, nil}
	case .Data:
		global := bac.add_global(
			&p.ir,
			"global",
			{idx = symbol.id, thread_local = symbol.thread_local},
		)
		node := bac.add_global_addr(&p.ir, "address", global)
		return {
			lb_retain(p, node),
			checker.alloc_type_pointer(symbol.type),
			false,
			nil,
		}
	}
	return {}
}

lb_immediate_integer :: proc(p: ^lbProcedure, value: lbValue) -> (i64, bool) {
	if value.node == 0 || value.is_address {
		return 0, false
	}
	if bac.get_node(&p.ir, value.node).dt not_in bac.INT_DTS {
		return 0, false
	}
	if constant := bac.get_extra(&p.ir, value.node, bac.CInt); constant != nil {
		return constant.value, true
	}
	return 0, false
}

lb_signed_immediate_integer :: proc(
	p: ^lbProcedure,
	value: lbValue,
) -> (
	i64,
	bool,
) {
	bits, ok := lb_immediate_integer(p, value)
	if !ok {
		return 0, false
	}
	dt := bac.get_node(&p.ir, value.node).dt
	shift := uint(64 - 8 * int(bac.DT_SIZE[dt]))
	return (bits << shift) >> shift, true
}

lb_integer_binop_rhs :: proc(
	p: ^lbProcedure,
	value: lbValue,
	op: bac.Bin_Op,
) -> (
	lbValue,
	bool,
) {
	if value.node == 0 || value.is_address {
		return {}, false
	}
	node := bac.get_node(&p.ir, value.node)
	if node.itype != bac.Node_Type(op) || node.dt not_in bac.INT_DTS {
		return {}, false
	}
	assert(op == .U_Rem || op == .And)
	rhs := bac.get_inputs(&p.ir, value.node)[1]
	assert(bac.get_node(&p.ir, rhs).dt == node.dt)
	return {node = rhs, type = value.type}, true
}

lb_emit_binop :: proc(
	p: ^lbProcedure,
	op: bac.Bin_Op,
	lhs, rhs: lbValue,
) -> lbValue {
	assert(!lhs.is_address && !rhs.is_address && lhs.type == rhs.type)
	node := bac.add_bin_op(
		&p.ir,
		"bin",
		op,
		lb_scalar_dt(lhs.type),
		lhs.node,
		rhs.node,
	)
	return {lb_retain(p, node), lhs.type, false, nil}
}

lb_emit_compare :: proc(
	p: ^lbProcedure,
	op: bac.Bin_Op,
	lhs, rhs: lbValue,
) -> lbValue {
	assert(!lhs.is_address && !rhs.is_address && lhs.type == rhs.type)
	node := bac.add_bin_op(&p.ir, "cmp", op, .I8, lhs.node, rhs.node)
	return {lb_retain(p, node), checker.t_bool, false, nil}
}

lb_emit_uintptr_with_overflow :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
) -> (
	result, overflow: lbValue,
) {
	#partial switch op {
	case .Token_Add:
		result = lb_emit_binop(p, .Add, lhs, rhs)
		overflow = lb_emit_compare(p, .U_Lt, result, lhs)
	case .Token_Mul:
		result = lb_emit_binop(p, .Mul, lhs, rhs)
		high := lb_emit_binop(p, .U_Mul_Hi, lhs, rhs)
		overflow = lb_emit_compare_zero(p, .Ne, high)
	case:
		unreachable()
	}
	return
}

// E8 wide values compare the stored bits rather than their storage address.
lb_emit_compare_zero :: proc(
	p: ^lbProcedure,
	op: bac.Bin_Op,
	value: lbValue,
) -> lbValue {
	value := value
	if checker.is_type_integer_128bit(checker.core_type(value.type)) {
		assert(op == .Eq || op == .Ne)
		lo, hi := lb_wide_words(p, value)
		return lb_emit_compare_zero(p, op, lb_emit_binop(p, .Or, lo, hi))
	}
	dt := lb_scalar_dt(value.type)
	zero: lbValue
	if checker.is_type_float(value.type) {
		value = lb_correct_endianness(p, value)
		if dt == .I16 {
			bits := lb_scalar_transmute(p, value, checker.t_u16)
			magnitude := lb_emit_binop(
				p,
				.And,
				bits,
				lb_const_int(p, bits.type, 0x7fff),
			)
			return lb_emit_compare_zero(p, op, magnitude)
		}
		zero = lb_const_float(p, value.type, 0)
	} else {
		zero = lb_const_int(p, value.type, 0)
	}
	result := lb_emit_compare(p, op, value, zero)
	result.type = checker.t_llvm_bool
	return result
}

// E6 constants can have a representation distinct from their nominal type.
lb_have_same_comparison_representation :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
) -> bool {
	if lhs.node == 0 || rhs.node == 0 || lhs.is_address != rhs.is_address do return false
	if lhs.is_address do return checker.are_types_identical(lhs.type, rhs.type)
	return bac.get_node(&p.ir, lhs.node).dt == bac.get_node(&p.ir, rhs.node).dt
}

lb_emit_compare_integer_128 :: proc(
	p: ^lbProcedure,
	pred: bac.Bin_Op,
	lhs, rhs: lbValue,
) -> lbValue {
	lo, hi := lb_wide_words(p, lhs)
	rlo, rhi := lb_wide_words(p, rhs)
	eq_hi := lb_emit_compare(p, .Eq, hi, rhi)
	result: lbValue
	if pred == .Eq || pred == .Ne {
		result = lb_emit_binop(p, .And, eq_hi, lb_emit_compare(p, .Eq, lo, rlo))
		if pred == .Ne do result = lb_emit_compare_zero(p, .Eq, result)
	} else {
		low_pred := pred
		high_pred := pred
		#partial switch pred {
		case .Lt:
			low_pred = .U_Lt
		case .Le:
			low_pred, high_pred = .U_Le, .Lt
		case .Gt:
			low_pred = .U_Gt
		case .Ge:
			low_pred, high_pred = .U_Ge, .Gt
		case .U_Le:
			high_pred = .U_Lt
		case .U_Ge:
			high_pred = .U_Gt
		}
		less_or_greater := lb_emit_compare(p, high_pred, hi, rhi)
		low_cmp := lb_emit_compare(p, low_pred, lo, rlo)
		result = lb_emit_binop(
			p,
			.Or,
			less_or_greater,
			lb_emit_binop(p, .And, eq_hi, low_cmp),
		)
	}
	result.type = checker.t_llvm_bool
	return result
}

lb_emit_reduce_simd_compare :: proc(
	p: ^lbProcedure,
	pred: bac.Bin_Op,
	lhs, rhs: lbValue,
) -> lbValue {
	if _, ok := lb_simd_integer_lane(lhs.type); !ok {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			checker.t_llvm_bool,
			"vector comparison",
		)
	}
	assert(pred == .Eq || pred == .Ne)

	// bac's pcmpeq is byte-wide; integer lanes are equal iff all bytes match.
	left := lb_load_simd_v128(p, lhs)
	right := lb_load_simd_v128(p, rhs, distinct_storage = true)
	equal := bac.add_bin_op(
		&p.ir,
		"simd.eq",
		.Eq,
		.V128,
		left,
		right,
		lane = .I8,
	)
	mask := bac.add_un_op(&p.ir, "simd.mask", .Simd_Extract_Msbs, .I32, equal)
	all_bytes := lb_const_int(p, checker.t_u32, 0xffff)
	result := lb_emit_compare(
		p,
		pred,
		{lb_retain(p, mask), checker.t_u32, false, nil},
		all_bytes,
	)
	result.type = checker.t_llvm_bool
	return result
}

lb_emit_bitwise_not :: proc(p: ^lbProcedure, x: lbValue) -> lbValue {
	if checker.is_type_simd_vector(x.type) {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			x.type,
			"vector bitwise not",
		)
	}
	if checker.is_type_integer_128bit(checker.core_type(x.type)) {
		lo, hi := lb_wide_words(p, x)
		return lb_wide_from_words(
			p,
			x.type,
			lb_emit_bitwise_not(p, lo),
			lb_emit_bitwise_not(p, hi),
		)
	}
	assert(!x.is_address && lb_scalar_dt(x.type) in bac.INT_DTS)
	node := bac.add_un_op(&p.ir, "not", .Not, lb_scalar_dt(x.type), x.node)
	return {lb_retain(p, node), x.type, false, nil}
}

lb_emit_int_neg :: proc(p: ^lbProcedure, x: lbValue) -> lbValue {
	if checker.is_type_simd_vector(x.type) {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			x.type,
			"vector integer negation",
		)
	}
	if checker.is_type_integer_128bit(checker.core_type(x.type)) {
		lo, hi := lb_wide_words(p, x)
		borrow := lb_emit_conv(p, lb_emit_compare_zero(p, .Ne, lo), hi.type)
		hi = lb_emit_binop(p, .Sub, lb_emit_int_neg(p, hi), borrow)
		return lb_wide_from_words(p, x.type, lb_emit_int_neg(p, lo), hi)
	}
	assert(!x.is_address && lb_scalar_dt(x.type) in bac.INT_DTS)
	node := bac.add_un_op(&p.ir, "neg", .Neg, lb_scalar_dt(x.type), x.node)
	return {lb_retain(p, node), x.type, false, nil}
}

lb_emit_float_neg :: proc(p: ^lbProcedure, x: lbValue) -> lbValue {
	if checker.is_type_simd_vector(x.type) {
		return lb_emit_unsupported_value(
			p,
			.SIMD,
			{},
			x.type,
			"vector float negation",
		)
	}
	it := lb_scalar_bits_type(checker.type_size_of(x.type))
	bits := lb_scalar_transmute(p, x, it)
	sign := lb_const_int(
		p,
		it,
		i64(u64(1) << uint(8 * checker.type_size_of(it) - 1)),
	)
	bits = lb_emit_binop(p, .Xor, bits, sign)
	return lb_scalar_transmute(p, bits, x.type)
}

lb_emit_int_all_ones :: proc(p: ^lbProcedure, type: ^Type) -> lbValue {
	if checker.is_type_integer_128bit(checker.core_type(type)) {
		word := lb_const_int(p, checker.t_u64, -1)
		return lb_wide_from_words(p, type, word, word)
	}
	return lb_const_int(p, type, -1)
}

lb_is_const_int_all_ones :: proc(
	p: ^lbProcedure,
	x: lbValue,
) -> (
	all_ones, is_const_int: bool,
) {
	bits, ok := lb_signed_immediate_integer(p, x)
	return bits == -1 && ok, ok
}

lb_emit_field_ptr_at_offset :: proc(
	p: ^lbProcedure,
	base: lbValue,
	offset: i64,
	result_type: ^Type,
	is_packed := false,
	align_min: i64 = 0,
	align_max: i64 = 0,
) -> lbValue {
	addr := lb_offset_pointer(p, base, result_type, offset)
	if is_packed || align_max > 0 {
		cap := i64(1) if is_packed else align_max
		return lb_emit_ptr_with_max_alignment(p, addr, result_type, cap)
	}
	return addr
}

lb_emit_projected_load :: proc(
	p: ^lbProcedure,
	storage_ptr, original_ptr: lbValue,
) -> lbValue {
	type := checker.type_deref(storage_ptr.type)
	addr := lbAddr {
		node = storage_ptr.node,
		type = type,
	}
	value := lb_emit_load_storage(p, addr)
	return lb_record_load(p, value, {node = original_ptr.node, type = type})
}

lb_emit_memmove :: proc(
	p: ^lbProcedure,
	dst: lbValue,
	dst_align: u32,
	src: lbValue,
	src_align: u32,
	len: lbValue,
	is_volatile: bool,
) {
	assert(src.node != 0 && dst.node != 0)
	lb_copy_memory(p, dst, src, len, true, is_volatile)
}

lb_emit_memcpy :: proc(
	p: ^lbProcedure,
	dst: lbValue,
	dst_align: u32,
	src: lbValue,
	src_align: u32,
	len: lbValue,
	is_volatile: bool,
) {
	assert(src.node != 0 && dst.node != 0)
	lb_copy_memory(p, dst, src, len, false, is_volatile)
}

LB_INLINE_MEMORY_LIMIT :: 64

lb_copy_memory :: proc(
	p: ^lbProcedure,
	dst, src, len: lbValue,
	overlapping, is_volatile: bool,
) {
	assert(!dst.is_address && !src.is_address && !len.is_address)
	if is_volatile {
		lb_emit_unsupported(p, .Volatile, p.curr_token_pos)
		return
	}

	if size, constant := lb_immediate_integer(p, len);
	   constant && u64(size) <= LB_INLINE_MEMORY_LIMIT {
		copy_inline(p, dst, src, size)
		return
	}

	count := len.node
	if bac.get_node(&p.ir, count).dt != .I64 {
		count = lb_retain(p, bac.add_un_op(&p.ir, "length", .U_Conv, .I64, count))
	}
	// Copy lowers to memmove, so it also covers the overlapping case.
	b := lb_current_block(p)
	if src.node != 0 {
		b.mem = lb_retain(
			p,
			bac.add_copy(&p.ir, "copy", b.ctrl, b.mem, dst.node, src.node, count),
		)
	} else {
		zero := lb_retain(p, bac.add_c_int(&p.ir, "zero", .I8, 0))
		b.mem = lb_retain(
			p,
			bac.add_set(&p.ir, "zero", b.ctrl, b.mem, dst.node, zero, count),
		)
	}

	copy_inline :: proc(p: ^lbProcedure, dst, src: lbValue, size: i64) {
		if size == 0 do return
		b := lb_current_block(p)
		values: [LB_INLINE_MEMORY_LIMIT / 8 + 3]bac.Node_ID
		offsets: [len(values)]int
		count := 0
		for offset := 0; offset < int(size); {
			dt := bac.Node_Datatype.I64
			for bac.DT_SIZE[dt] > int(size) - offset {
				dt = bac.Node_Datatype(int(dt) - 1)
			}
			offsets[count] = offset
			if src.node != 0 {
				values[count] = ssa.add_field_load(
					&p.ir,
					"copy.load",
					dt,
					b.ctrl,
					b.mem,
					src.node,
					offset,
				)
			} else {
				values[count] = bac.add_c_int(&p.ir, "zero", dt, 0)
			}
			offset += bac.DT_SIZE[dt]
			count += 1
		}
		// All source loads need the incoming memory token when the ranges overlap.
		for i in 0 ..< count {
			addr := ssa.add_field_offset(&p.ir, dst.node, offsets[i])
			b.mem = lb_retain(
				p,
				bac.add_store(&p.ir, "copy.store", b.ctrl, b.mem, addr, values[i]),
			)
		}
	}
}

// The caller handles zero divisors and the signed min / -1 case.
lb_emit_signed_div_raw :: proc(p: ^lbProcedure, lhs, rhs: lbValue) -> lbValue {
	return lb_emit_integer_divrem_raw(p, .Div, lhs, rhs)
}

lb_emit_integer_divrem_raw :: proc(
	p: ^lbProcedure,
	op: bac.Bin_Op,
	lhs, rhs: lbValue,
) -> lbValue {
	assert(op == .Div || op == .Rem || op == .U_Div || op == .U_Rem)
	if lb_scalar_dt(lhs.type) != .I8 && lb_scalar_dt(lhs.type) != .I16 {
		return lb_emit_binop(p, op, lhs, rhs)
	}
	wide := checker.t_i32
	if op == .U_Div || op == .U_Rem do wide = checker.t_u32
	result := lb_emit_binop(
		p,
		op,
		lb_emit_conv(p, lhs, wide),
		lb_emit_conv(p, rhs, wide),
	)
	return lb_emit_conv(p, result, lhs.type)
}

lb_simd_integer_lane :: proc(type: ^Type) -> (bac.Lane_Type, bool) {
	t := checker.base_type(type)
	if t.kind != .Type_SimdVector do return {}, false

	elem := checker.core_type(t.SimdVector.elem)
	if !checker.is_type_integer(elem) ||
	   checker.is_type_different_to_arch_endianness(elem) {
		return {}, false
	}

	size := checker.type_size_of(elem)
	if size * t.SimdVector.count != 16 do return {}, false
	switch size {
	case 1:
		return .I8, true
	case 2:
		return .I16, true
	case 4:
		return .I32, true
	case 8:
		return .I64, true
	}
	return {}, false
}

lb_load_simd_v128 :: proc(
	p: ^lbProcedure,
	value: lbValue,
	distinct_storage := false,
) -> bac.Node_ID {
	assert(value.is_address && checker.type_size_of(value.type) == 16)
	addr := value.node
	// A folded SSE2 memory operand needs alignment, and distinct storage
	// prevents bac's scalar simplifications from collapsing equal vector inputs.
	if distinct_storage || lb_pointer_alignment(p, addr) < 16 {
		slot := lb_add_local_generated_temp(p, value.type, 16)
		// Copied in words, so bac cannot forward the unaligned vector load
		// itself into a folded memory operand.
		lb_copy_memory(
			p,
			{node = slot.node, type = checker.t_rawptr},
			{node = value.node, type = checker.t_rawptr},
			lb_const_int(p, checker.t_uintptr, 16),
			false,
			false,
		)
		addr = slot.node
	}

	b := lb_current_block(p)
	return lb_retain(
		p,
		ssa.add_load(&p.ir, "simd.load", .V128, b.ctrl, b.mem, addr),
	)
}

lb_emit_simd_arith :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	// These forms need only the AMD64 baseline (SSE2).
	@(static, rodata)
	ops := #partial [checker.TokenKind]bac.Bin_Op {
		.Token_Add = .Add,
		.Token_Sub = .Sub,
		.Token_And = .And,
		.Token_Or  = .Or,
		.Token_Xor = .Xor,
	}
	lane, ok := lb_simd_integer_lane(type)
	if !ok ||
	   ops[op] == {} ||
	   !checker.are_types_identical(lhs.type, type) ||
	   !checker.are_types_identical(rhs.type, type) {
		return lb_emit_unsupported_value(p, .SIMD, {}, type, "vector arithmetic")
	}

	left := lb_load_simd_v128(p, lhs)
	right := lb_load_simd_v128(
		p,
		rhs,
		distinct_storage = op == .Token_Sub || op == .Token_Xor,
	)
	value := bac.add_bin_op(
		&p.ir,
		"simd.bin",
		ops[op],
		.V128,
		left,
		right,
		lane = lane,
	)

	return lb_store_simd_v128(p, value, type)
}

// E2 aggregate consumers require an address-backed result.
lb_store_simd_v128 :: proc(
	p: ^lbProcedure,
	value: bac.Node_ID,
	type: ^Type,
) -> lbValue {
	slot := lb_add_local_generated(p, type, false)
	b := lb_current_block(p)
	b.mem = lb_retain(
		p,
		bac.add_store(&p.ir, "simd.store", b.ctrl, b.mem, slot.node, value),
	)
	return {node = slot.node, type = type, is_address = true}
}

// A 16 byte vector moves as one V128 value, so bac forwards it from the store to
// the next load of the same slot instead of splitting it into two words.
lb_copy_simd_v128 :: proc(p: ^lbProcedure, dst, src: bac.Node_ID) {
	b := lb_current_block(p)
	value := ssa.add_load(&p.ir, "simd.copy", .V128, b.ctrl, b.mem, src)
	b.mem = lb_retain(
		p,
		bac.add_store(&p.ir, "simd.copy", b.ctrl, b.mem, dst, lb_retain(p, value)),
	)
}

lb_is_simd_v128 :: proc(type: ^Type) -> bool {
	return checker.is_type_simd_vector(type) && checker.type_size_of(type) == 16
}

// SSE2 broadcasts a 32-bit pattern, so narrower lanes are repeated in it first.
lb_emit_simd_splat :: proc(
	p: ^lbProcedure,
	elem: lbValue,
	type: ^Type,
) -> (
	lbValue,
	bool,
) {
	lane, ok := lb_simd_integer_lane(type)
	if !ok || lane == .I64 || elem.is_address do return {}, false
	if bac.get_node(&p.ir, elem.node).itype == .CInt do return {}, false

	@(static, rodata)
	PATTERN := #partial [bac.Lane_Type]i64 {
		.I8  = 0x01010101,
		.I16 = 0x00010001,
		.I32 = 1,
	}
	word := lb_emit_int_cast_unsigned_bits(p, elem, checker.t_u32)
	if lane != .I32 {
		word = lb_emit_binop(p, .Mul, word, lb_const_int(p, checker.t_u32, PATTERN[lane]))
	}
	splat := bac.add_un_op(&p.ir, "simd.splat", .Splat, .V128, word.node, lane = .I32)
	return lb_store_simd_v128(p, lb_retain(p, splat), type), true
}

// bac's pcmpeq is byte-wide, so only byte lanes map to a single compare.
lb_emit_simd_lanes_eq :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
	type: ^Type,
) -> lbValue {
	left := lb_load_simd_v128(p, lhs)
	right := lb_load_simd_v128(p, rhs)
	equal := bac.add_bin_op(
		&p.ir,
		"simd.eq",
		.Eq,
		.V128,
		left,
		right,
		lane = .I8,
	)
	return lb_store_simd_v128(p, lb_retain(p, equal), type)
}

// Lanes whose condition byte is nonzero take the first value. The mask is
// normalised with a byte compare against zero, so any nonzero byte counts.
lb_emit_simd_select_bytes :: proc(
	p: ^lbProcedure,
	cond, on_true, on_false: lbValue,
	type: ^Type,
) -> lbValue {
	mask := lb_load_simd_v128(p, cond)
	x := lb_load_simd_v128(p, on_true)
	y := lb_load_simd_v128(p, on_false)
	vector :: proc(p: ^lbProcedure, op: bac.Bin_Op, a, b: bac.Node_ID) -> bac.Node_ID {
		return lb_retain(p, bac.add_bin_op(&p.ir, "simd.select", op, .V128, a, b, lane = .I8))
	}
	zero := vector(p, .Xor, mask, mask)
	is_zero := vector(p, .Eq, mask, zero)
	ones := vector(p, .Eq, zero, zero)
	nonzero := vector(p, .Xor, is_zero, ones)
	picked := vector(p, .And, vector(p, .Xor, x, y), nonzero)
	return lb_store_simd_v128(p, vector(p, .Xor, y, picked), type)
}

lb_emit_simd_extract_bits :: proc(
	p: ^lbProcedure,
	vector: lbValue,
	is_msbs: bool,
	type: ^Type,
) -> lbValue {
	op: bac.Un_Op = .Simd_Extract_Msbs if is_msbs else .Simd_Extract_Lsbs
	bits := bac.add_un_op(
		&p.ir,
		"simd.bits",
		op,
		.I32,
		lb_load_simd_v128(p, vector),
		lane = .I8,
	)
	return lb_emit_conv(p, {lb_retain(p, bits), checker.t_u32, false, nil}, type)
}

// A wide shift count must be checked before either operand is narrowed.
lb_emit_wide_arith :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
) -> lbValue {
	lhs_wide := checker.is_type_integer_128bit(checker.core_type(lhs.type))
	rhs_wide := checker.is_type_integer_128bit(checker.core_type(rhs.type))
	if op == .Token_Shl || op == .Token_Shr {
		count := rhs
		rhs_high := lb_const_int(p, checker.t_u64, 0)
		if rhs_wide {
			count, rhs_high = lb_wide_words(p, rhs)
		} else {
			count = lb_emit_int_cast_unsigned_bits(p, count, checker.t_u64)
		}
		no_high := lb_emit_compare_zero(p, .Eq, rhs_high)
		width := 8 * checker.type_size_of(lhs.type)
		fits := lb_emit_compare(
			p,
			.U_Lt,
			count,
			lb_const_int(p, count.type, width),
		)
		fits.type = no_high.type
		fits = lb_emit_binop(p, .And, no_high, fits)
		right_op: bac.Bin_Op = .Shr if lb_is_signed_integer(lhs.type) else .U_Shr
		if !lhs_wide {
			small := lb_emit_int_cast_unsigned_bits(p, count, lhs.type)
			if op == .Token_Shr && right_op == .Shr {
				small = lb_scalar_select(
					p,
					fits,
					small,
					lb_const_int(p, lhs.type, width - 1),
				)
				return lb_emit_binop(p, .Shr, lhs, small)
			}
			shift_op: bac.Bin_Op = .Shl if op == .Token_Shl else .U_Shr
			return lb_scalar_select(
				p,
				fits,
				lb_emit_binop(p, shift_op, lhs, small),
				lb_const_int(p, lhs.type, 0),
			)
		}

		lo, hi := lb_wide_words(p, lhs)
		zero := lb_const_int(p, lo.type, 0)
		sixty_four := lb_const_int(p, lo.type, 64)
		small := lb_emit_compare(p, .U_Lt, count, sixty_four)
		small.type = fits.type
		amount := lb_emit_binop(p, .And, count, lb_const_int(p, lo.type, 63))
		cross := lb_emit_binop(p, .Sub, sixty_four, amount)
		if op == .Token_Shl {
			shifted_lo := lb_emit_binop(p, .Shl, lo, amount)
			shifted_hi := lb_emit_binop(p, .Shl, hi, amount)
			carry := lb_emit_binop(p, .U_Shr, lo, cross)
			moved_hi := lb_emit_binop(p, .Or, shifted_hi, carry)
			hi = lb_scalar_select(
				p,
				fits,
				lb_scalar_select(p, small, moved_hi, shifted_lo),
				zero,
			)
			lo = lb_scalar_select(
				p,
				lb_emit_binop(p, .And, fits, small),
				shifted_lo,
				zero,
			)
		} else {
			shifted_hi := lb_emit_binop(p, right_op, hi, amount)
			shifted_lo := lb_emit_binop(p, .U_Shr, lo, amount)
			carry := lb_emit_binop(p, .Shl, hi, cross)
			moved_lo := lb_emit_binop(p, .Or, shifted_lo, carry)
			sign := lb_emit_binop(p, right_op, hi, sixty_four)
			lo = lb_scalar_select(
				p,
				fits,
				lb_scalar_select(p, small, moved_lo, shifted_hi),
				sign,
			)
			hi = lb_scalar_select(
				p,
				lb_emit_binop(p, .And, fits, small),
				shifted_hi,
				sign,
			)
		}
		return lb_wide_from_words(p, lhs.type, lo, hi)
	}

	assert(lhs_wide && rhs_wide)
	lo, hi := lb_wide_words(p, lhs)
	rlo, rhi := lb_wide_words(p, rhs)
	#partial switch op {
	case .Token_Add:
		sum := lb_emit_binop(p, .Add, lo, rlo)
		carry := lb_emit_conv(p, lb_emit_compare(p, .U_Lt, sum, lo), hi.type)
		hi = lb_emit_binop(p, .Add, lb_emit_binop(p, .Add, hi, rhi), carry)
		lo = sum
	case .Token_Sub:
		borrow := lb_emit_conv(p, lb_emit_compare(p, .U_Lt, lo, rlo), hi.type)
		hi = lb_emit_binop(p, .Sub, lb_emit_binop(p, .Sub, hi, rhi), borrow)
		lo = lb_emit_binop(p, .Sub, lo, rlo)
	case .Token_Mul:
		carry := lb_emit_binop(p, .U_Mul_Hi, lo, rlo)
		a := lb_emit_binop(p, .Mul, hi, rlo)
		b := lb_emit_binop(p, .Mul, lo, rhi)
		hi = lb_emit_binop(p, .Add, lb_emit_binop(p, .Add, a, b), carry)
		lo = lb_emit_binop(p, .Mul, lo, rlo)
	case .Token_AndNot:
		lo = lb_emit_binop(p, .And, lo, lb_emit_bitwise_not(p, rlo))
		hi = lb_emit_binop(p, .And, hi, lb_emit_bitwise_not(p, rhi))
	case .Token_And, .Token_Or, .Token_Xor:
		@(static, rodata)
		ops := #partial [checker.TokenKind]bac.Bin_Op {
			.Token_And = .And,
			.Token_Or  = .Or,
			.Token_Xor = .Xor,
		}
		lo = lb_emit_binop(p, ops[op], lo, rlo)
		hi = lb_emit_binop(p, ops[op], hi, rhi)
	case .Token_Quo, .Token_Mod, .Token_ModMod:
		return lb_emit_wide_divrem(p, op, lhs, rhs)
	case:
		unreachable()
	}
	return lb_wide_from_words(p, lhs.type, lo, hi)
}

lb_emit_wide_divrem :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs, rhs: lbValue,
) -> lbValue {
	type := lhs.type
	signed := lb_is_signed_integer(type)
	word_zero := lb_const_int(p, checker.t_u64, 0)
	word_one := lb_const_int(p, checker.t_u64, 1)
	one := lb_wide_from_words(p, type, word_one, word_zero)
	divisor_nonzero := lb_emit_compare_zero(p, .Ne, rhs)
	behaviour := lb_check_for_integer_division_by_zero_behaviour(p)
	if behaviour == .IntegerDivisionByZero_Trap {
		safe := lb_create_block(p, "wide.div.safe")
		trap := lb_create_block(p, "wide.div.trap")
		lb_emit_if(p, divisor_nonzero, safe, trap)
		lb_start_block(p, trap)
		lb_emit_unreachable(p)
		lb_start_block(p, safe)
	}

	divisor := lb_scalar_select(p, divisor_nonzero, rhs, one)
	minus_one: lbValue
	if signed {
		all_bits := lb_emit_int_all_ones(p, type)
		minus_one = lb_emit_compare_integer_128(p, .Eq, divisor, all_bits)
		divisor = lb_scalar_select(p, minus_one, one, divisor)
	}

	call: cstring
	if op == .Token_Quo {
		call = "divti3" if signed else "udivti3"
	} else {
		call = "modti3" if signed else "umodti3"
	}
	args := [2]lbValue{lhs, divisor}
	abi_type := checker.t_i128 if signed else checker.t_u128
	args[0].type, args[1].type = abi_type, abi_type
	result := lb_emit_runtime_call(p, call, args[:])
	result.type = type
	if signed && op == .Token_Quo {
		result = lb_scalar_select(p, minus_one, lb_emit_int_neg(p, result), result)
	} else if signed && op == .Token_ModMod {
		xor := lb_emit_wide_arith(p, .Token_Xor, lhs, rhs)
		_, hi := lb_wide_words(p, xor)
		different_signs := lb_emit_compare_zero(p, .Lt, hi)
		nonzero := lb_emit_compare_zero(p, .Ne, result)
		floor := lb_emit_binop(p, .And, different_signs, nonzero)
		result = lb_scalar_select(
			p,
			floor,
			lb_emit_wide_arith(p, .Token_Add, result, rhs),
			result,
		)
	}

	if behaviour == .IntegerDivisionByZero_Trap do return result
	fallback: lbValue
	if op == .Token_Quo {
		switch behaviour {
		case .IntegerDivisionByZero_Self:
			fallback = lhs
		case .IntegerDivisionByZero_Zero:
			fallback = lb_wide_from_words(p, type, word_zero, word_zero)
		case .IntegerDivisionByZero_AllBits:
			fallback = lb_emit_int_all_ones(p, type)
		case .IntegerDivisionByZero_Trap:
			unreachable()
		}
	} else {
		fallback = lhs
		if behaviour == .IntegerDivisionByZero_Self do fallback = lb_wide_from_words(p, type, word_zero, word_zero)
	}
	return lb_scalar_select(p, divisor_nonzero, result, fallback)
}

lb_wide_words :: proc(p: ^lbProcedure, value: lbValue) -> (lo, hi: lbValue) {
	assert(
		value.is_address &&
		checker.is_type_integer_128bit(checker.core_type(value.type)),
	)
	base := lb_addr_get_ptr(p, {node = value.node, type = value.type})
	upper := lb_emit_field_ptr_at_offset(p, base, 8, checker.t_u64)
	return lb_emit_load(
		p,
		{node = base.node, type = checker.t_u64},
	), lb_emit_load(p, {node = upper.node, type = checker.t_u64})
}

lb_wide_from_words :: proc(
	p: ^lbProcedure,
	type: ^Type,
	lo, hi: lbValue,
) -> lbValue {
	assert(checker.is_type_integer_128bit(checker.core_type(type)))
	slot := lb_add_local_generated(p, type, false)
	base := lb_addr_get_ptr(p, slot)
	upper := lb_emit_field_ptr_at_offset(p, base, 8, checker.t_u64)
	lb_emit_store(p, {node = base.node, type = checker.t_u64}, lo)
	lb_emit_store(p, {node = upper.node, type = checker.t_u64}, hi)
	return {slot.node, type, true, nil}
}

lb_emit_float_remainder :: proc(
	p: ^lbProcedure,
	lhs, rhs: lbValue,
) -> lbValue {
	assert(lhs.type == rhs.type && lb_scalar_dt(lhs.type) in bac.FLOAT_DTS)
	args := [2]lbValue{lhs, rhs}
	name := "fmodf" if lb_scalar_dt(lhs.type) == .F32 else "fmod"
	return lb_emit_c_scalar_call(p, name, args[:], lhs.type)
}

// Shifts the stored bits, without numeric endian conversion.
lb_emit_storage_shl :: proc(
	p: ^lbProcedure,
	value: lbValue,
	bits: i64,
) -> lbValue {
	assert(bits >= 0)
	if checker.is_type_integer_128bit(checker.core_type(value.type)) {
		raw := value
		raw.type = checker.t_u128
		result := lb_emit_wide_arith(
			p,
			.Token_Shl,
			raw,
			lb_const_int(p, checker.t_u64, bits),
		)
		result.type = value.type
		return result
	}
	if bits >= checker.type_size_of(value.type) * 8 do return lb_const_int(p, value.type, 0)
	return lb_emit_binop(p, .Shl, value, lb_const_int(p, value.type, bits))
}

lb_emit_ptr_with_max_alignment :: proc(
	p: ^lbProcedure,
	ptr: lbValue,
	pointee: ^Type,
	max_alignment: i64,
) -> lbValue {
	assert(!ptr.is_address && max_alignment > 0)
	type := checker.alloc_type_pointer(pointee)
	info := p.address_info[ptr.node]
	info.alignment = min(max(info.alignment, 1), max_alignment)
	context.allocator = p.allocator
	p.address_info[ptr.node] = info
	return {node = ptr.node, type = type}
}

lb_emit_store_simd_swizzle :: proc(
	p: ^lbProcedure,
	addr: lbAddr,
	value: lbValue,
) {
	lb_emit_unsupported(p, .SIMD, {}, "vector swizzle store")
}

// Scales an index whose raw bits are sign-extended or truncated to pointer width.
lb_emit_ptr_offset_raw :: proc(
	p: ^lbProcedure,
	ptr, index: lbValue,
) -> lbValue {
	return lb_offset_pointer_index(
		p,
		ptr,
		checker.type_deref(ptr.type, true),
		index,
	)
}

lb_pointer_alignment :: proc(p: ^lbProcedure, addr: bac.Node_ID) -> i64 {
	return max(p.address_info[addr].alignment, 1)
}

lb_offset_pointer :: proc(
	p: ^lbProcedure,
	base: lbValue,
	pointee: ^Type,
	offset: i64,
) -> lbValue {
	assert(!base.is_address && base.node != 0)
	type := checker.alloc_type_pointer(pointee)
	node := lb_retain(p, ssa.add_field_offset(&p.ir, base.node, int(offset)))
	align := lb_pointer_alignment(p, base.node)
	for offset % align != 0 do align /= 2
	info, ok := p.address_info[node]
	info.alignment = min(info.alignment, align) if ok else align
	context.allocator = p.allocator
	p.address_info[node] = info
	return {node = node, type = type}
}

lb_offset_pointer_index :: proc(
	p: ^lbProcedure,
	ptr: lbValue,
	pointee: ^Type,
	index: lbValue,
) -> lbValue {
	assert(!ptr.is_address && ptr.node != 0 && !index.is_address)
	size := checker.align_formula(
		checker.type_size_of(pointee),
		checker.type_align_of(pointee),
	)
	node: bac.Node_ID
	if signed, constant := lb_signed_immediate_integer(p, index);
	   constant || size == 0 {
		node = lb_offset_pointer(p, ptr, pointee, signed * size).node
	} else {
		scaled := index.node
		if bac.get_node(&p.ir, scaled).dt != .I64 {
			scaled = bac.add_un_op(&p.ir, "index", .Conv, .I64, scaled)
		}
		if size != 1 {
			stride := bac.add_c_int(&p.ir, "stride", .I64, size)
			scaled = bac.add_bin_op(&p.ir, "scale", .Mul, .I64, scaled, stride)
		}
		node = lb_retain(
			p,
			bac.add_bin_op(&p.ir, "offset", .Add, .I64, ptr.node, scaled),
		)
		context.allocator = p.allocator
		align := lb_pointer_alignment(p, ptr.node)
		for size % align != 0 do align /= 2
		info, ok := p.address_info[node]
		info.alignment = min(info.alignment, align) if ok else align
		p.address_info[node] = info
	}
	return {node = node, type = ptr.type}
}

// These operations use the stored bit pattern, without numeric endian conversion.
lb_emit_int_cast_unsigned_bits :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
) -> lbValue {
	value := value
	if checker.is_type_integer_128bit(checker.core_type(value.type)) {
		if checker.is_type_integer_128bit(checker.core_type(type)) {
			return {value.node, type, true, nil}
		}
		value, _ = lb_wide_words(p, value)
	}
	if checker.is_type_integer_128bit(checker.core_type(type)) {
		lo := lb_emit_int_cast_unsigned_bits(p, value, checker.t_u64)
		return lb_wide_from_words(p, type, lo, lb_const_int(p, lo.type, 0))
	}
	assert(!value.is_address && lb_scalar_dt(value.type) in bac.INT_DTS)
	dst := lb_scalar_dt(type)
	assert(dst in bac.INT_DTS)
	node := value.node
	if lb_scalar_dt(value.type) != dst do node = bac.add_un_op(&p.ir, "bits", .U_Conv, dst, node)
	return {lb_retain(p, node), type, false, nil}
}

lb_emit_int_lshr_bits :: proc(
	p: ^lbProcedure,
	value: lbValue,
	shift: u64,
) -> lbValue {
	if checker.is_type_integer_128bit(checker.core_type(value.type)) {
		raw := value
		raw.type = checker.t_u128
		result := lb_emit_wide_arith(
			p,
			.Token_Shr,
			raw,
			lb_const_int(p, checker.t_u64, i64(shift)),
		)
		result.type = value.type
		return result
	}
	if shift >= u64(checker.type_size_of(value.type) * 8) do return lb_const_int(p, value.type, 0)
	return lb_emit_binop(
		p,
		.U_Shr,
		value,
		lb_const_int(p, value.type, i64(shift)),
	)
}

lb_is_const_int_zero :: proc(p: ^lbProcedure, value: lbValue) -> bool {
	bits, ok := lb_signed_immediate_integer(p, value)
	return ok && bits == 0
}

lb_emit_simd_insert_element :: proc(
	p: ^lbProcedure,
	vector, elem, index: lbValue,
	pos: checker.TokenPos,
) -> lbValue {
	assert(vector.is_address)
	result := lb_add_local_generated(p, vector.type, false)
	lb_emit_store(p, result, vector)
	lane := lb_emit_simd_lane_ptr(p, lb_addr_get_ptr(p, result), index)
	type := checker.type_deref(lane.type)
	lb_emit_store(
		p,
		{node = lane.node, type = type},
		lb_emit_conv(p, elem, type),
	)
	return {node = result.node, type = result.type, is_address = true}
}

lb_emit_simd_extract_element :: proc(
	p: ^lbProcedure,
	vector, index: lbValue,
) -> lbValue {
	assert(vector.is_address)
	ptr := lb_address_from_load_or_generate_local(p, vector)
	lane := lb_emit_simd_lane_ptr(p, ptr, index)
	return lb_emit_load_storage(
		p,
		{node = lane.node, type = checker.type_deref(lane.type)},
	)
}

lb_emit_simd_lane_ptr :: proc(
	p: ^lbProcedure,
	ptr, index: lbValue,
) -> lbValue {
	type := checker.base_type(checker.type_deref(ptr.type))
	assert(type.kind == .Type_SimdVector)
	count := type.SimdVector.count
	assert(count > 0 && (count & (count - 1)) == 0)
	index := lb_emit_conv(p, index, checker.t_int)
	// LLVM leaves out-of-range intrinsic indices undefined; keep the address within the slot.
	index = lb_emit_binop(
		p,
		.And,
		index,
		lb_const_int(p, checker.t_int, count - 1),
	)
	return lb_emit_array_ep(p, ptr, index)
}

lb_emit_conv :: proc(p: ^lbProcedure, value: lbValue, type: ^Type) -> lbValue {
	value := value
	if value.node == 0 && value.static_value != nil {
		value = lb_materialize_static_value(p, value)
	}
	if value.type == type do return value
	src_base, dst_base := checker.base_type(value.type), checker.base_type(type)
	if src_base.kind == .Type_BitField &&
	   (checker.is_type_integer(dst_base) ||
			   checker.are_types_identical(
				   src_base.BitField.backing_type,
				   dst_base,
			   )) {
		backing := lb_emit_transmute(p, value, src_base.BitField.backing_type)
		return lb_emit_conv(p, backing, type)
	}
	if dst_base.kind == .Type_BitField &&
	   (checker.is_type_integer(src_base) ||
			   checker.are_types_identical(
				   dst_base.BitField.backing_type,
				   src_base,
			   )) {
		backing := lb_emit_conv(p, value, dst_base.BitField.backing_type)
		return lb_emit_transmute(p, backing, type)
	}
	src, dst := checker.core_type(value.type), checker.core_type(type)
	if checker.is_type_untyped_nil(src) do return lb_emit_const_nil(p, type)
	if checker.is_type_untyped_uninit(src) do return lb_emit_const_undef(p, type)
	if checker.are_types_identical(src, dst) {
		value.type = type
		return value
	}
	if src.kind == .Type_BitSet && checker.is_type_integer(dst) {
		value.type = checker.bit_set_to_int(src)
		return lb_emit_conv(p, value, type)
	}
	if dst.kind == .Type_BitSet && checker.is_type_integer(src) {
		value = lb_emit_conv(p, value, checker.bit_set_to_int(dst))
		value.type = type
		return value
	}

	// This must precede the ordinary pointer cast: a subtype can be a field at a nonzero offset.
	if checker.check_is_assignable_to_using_subtype(value.type, type) != 0 {
		sel: checker.Selection
		sel.index.allocator = checker.temporary_allocator()
		if checker.lookup_subtype_polymorphic_selection(type, value.type, &sel) {
			assert(sel.entity != nil)
			base :=
				value if checker.is_type_pointer(value.type) else lb_address_from_load_or_generate_local(p, value)
			field := lb_emit_deep_field_gep(p, base, sel)
			if !checker.are_types_identical(field.type, type) {
				field = lb_emit_load_ptr(p, field)
			}
			field.type = type
			return field
		}
	}
	src_wide := checker.is_type_integer_128bit(src)
	dst_wide := checker.is_type_integer_128bit(dst)
	if (lb_type_is_address(src) && !src_wide) ||
	   (lb_type_is_address(dst) && !dst_wide) {
		return lb_conv_aggregate(p, value, type)
	}

	if checker.is_type_boolean(type) {
		truth := lb_emit_compare_zero(p, .Ne, value)
		return lb_emit_int_cast_unsigned_bits(p, truth, type)
	}
	if checker.is_type_boolean(value.type) {
		value = lb_emit_compare_zero(p, .Ne, value)
		value.type = checker.t_u8
	}

	src_swapped := checker.is_type_different_to_arch_endianness(
		checker.core_type(value.type),
	)
	dst_swapped := checker.is_type_different_to_arch_endianness(
		checker.core_type(type),
	)
	src_type := value.type
	dst_type := type
	if src_swapped do src_type = checker.integer_endian_type_to_platform_type(src_type)
	if dst_swapped do dst_type = checker.integer_endian_type_to_platform_type(dst_type)
	if src_swapped &&
	   dst_swapped &&
	   checker.type_size_of(src_type) == checker.type_size_of(dst_type) &&
	   checker.is_type_float(src_type) == checker.is_type_float(dst_type) {
		return {value.node, type, value.is_address, nil}
	}
	if src_swapped do value = lb_scalar_byte_swap(p, value, src_type)

	result: lbValue
	if src_wide || dst_wide {
		if src_wide && checker.is_type_float(dst_type) {
			signed := lb_is_signed_integer(src_type)
			call: cstring = "floattidf" if signed else "floattidf_unsigned"
			value.type = checker.t_i128 if signed else checker.t_u128
			args := [1]lbValue{value}
			result = lb_emit_platform_scalar_conv(
				p,
				lb_emit_runtime_call(p, call, args[:]),
				dst_type,
			)
		} else if dst_wide && checker.is_type_float(src_type) {
			call: cstring =
				"fixdfti" if lb_is_signed_integer(dst_type) else "fixunsdfti"
			args := [1]lbValue{lb_emit_platform_scalar_conv(p, value, checker.t_f64)}
			result = lb_emit_runtime_call(p, call, args[:])
			result.type = dst_type
		} else if src_wide && dst_wide {
			result = {value.node, dst_type, true, nil}
		} else if src_wide {
			lo, _ := lb_wide_words(p, value)
			result = lb_emit_int_cast_unsigned_bits(p, lo, dst_type)
		} else {
			lo := lb_emit_conv(p, value, checker.t_u64)
			hi := lb_const_int(p, checker.t_u64, 0)
			if lb_is_signed_integer(src_type) {
				hi = lb_emit_binop(p, .Shr, lo, lb_const_int(p, lo.type, 63))
			}
			result = lb_wide_from_words(p, dst_type, lo, hi)
		}
	} else {
		result = lb_emit_platform_scalar_conv(p, value, dst_type)
	}
	if dst_swapped do return lb_scalar_byte_swap(p, result, type)
	return result
}

lb_is_signed_integer :: proc(type: ^Type) -> bool {
	t := checker.core_type(type)
	return checker.is_type_integer(t) && !checker.is_type_unsigned(t)
}

lb_emit_platform_scalar_conv :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
) -> lbValue {
	assert(!value.is_address)
	dst := lb_scalar_dt(type)
	src := lb_scalar_dt(value.type)
	src_half := src == .I16 && checker.is_type_float(value.type)
	dst_half := dst == .I16 && checker.is_type_float(type)
	if src_half && dst_half do return {value.node, type, false, nil}
	if src_half {
		value := lb_half_to_float(p, value)
		return lb_emit_platform_scalar_conv(p, value, type)
	}
	if dst_half {
		value := lb_emit_platform_scalar_conv(p, value, checker.t_f64)
		return lb_float_to_half(p, value, type)
	}

	if dst == src do return {value.node, type, false, nil}
	op: bac.Un_Op = .U_Conv
	if src in bac.FLOAT_DTS {
		if dst == .I64 && !lb_is_signed_integer(type) {
			threshold := lb_const_float(p, value.type, f64(1 << 63))
			high := lb_emit_compare(p, .Ge, value, threshold)
			reduced := lb_emit_binop(p, .Sub, value, threshold)
			lower := lb_scalar_select(p, high, reduced, value)
			signed := lb_emit_platform_scalar_conv(p, lower, checker.t_i64)
			sign := lb_scalar_select(
				p,
				high,
				lb_const_int(p, signed.type, min(i64)),
				lb_const_int(p, signed.type, 0),
			)
			result := lb_emit_binop(p, .Xor, signed, sign)
			return {result.node, type, false, nil}
		}
		if dst in bac.INT_DTS && dst != .I64 {
			wide := lb_emit_platform_scalar_conv(p, value, checker.t_i64)
			return lb_emit_int_cast_unsigned_bits(p, wide, type)
		}
		op = .Conv
	} else if dst in bac.FLOAT_DTS {
		if src != .I64 {
			wide_type :=
				checker.t_i64 if lb_is_signed_integer(value.type) else checker.t_u64
			wide := lb_emit_platform_scalar_conv(p, value, wide_type)
			if wide_type == checker.t_u64 do wide.type = checker.t_i64
			return lb_emit_platform_scalar_conv(p, wide, type)
		}
		if !lb_is_signed_integer(value.type) {
			// Rounding an odd half to its neighbor can change the final rounding after doubling.
			high := lb_emit_compare_zero(p, .Lt, value)
			one := lb_const_int(p, value.type, 1)
			half := lb_emit_binop(p, .U_Shr, value, one)
			sticky := lb_emit_binop(p, .And, value, one)
			half = lb_emit_binop(p, .Or, half, sticky)
			input := lb_scalar_select(p, high, half, value)
			input.type = checker.t_i64
			converted := lb_emit_platform_scalar_conv(p, input, type)
			return lb_scalar_select(
				p,
				high,
				lb_emit_binop(p, .Add, converted, converted),
				converted,
			)
		}
		op = .Conv
	} else if lb_is_signed_integer(value.type) {
		op = .Conv
	}
	node := bac.add_un_op(&p.ir, "conv", op, dst, value.node)
	return {lb_retain(p, node), type, false, nil}
}

lb_scalar_bits_type :: proc(size: i64) -> ^Type {
	switch size {
	case 1:
		return checker.t_u8
	case 2:
		return checker.t_u16
	case 4:
		return checker.t_u32
	case 8:
		return checker.t_u64
	}
	unreachable()
}

lb_scalar_transmute :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
) -> lbValue {
	assert(!value.is_address)
	src := lb_scalar_dt(value.type)
	dst := lb_scalar_dt(type)
	assert(bac.DT_SIZE[src] == bac.DT_SIZE[dst])
	node := value.node
	if src != dst do node = bac.add_un_op(&p.ir, "bits", .Cast, dst, node)
	return {lb_retain(p, node), type, false, nil}
}

lb_scalar_select :: proc(p: ^lbProcedure, cond, x, y: lbValue) -> lbValue {
	assert(!cond.is_address)
	if x.is_address {
		assert(
			y.is_address &&
			checker.is_type_integer_128bit(checker.core_type(x.type)),
		)
		xlo, xhi := lb_wide_words(p, x)
		ylo, yhi := lb_wide_words(p, y)
		lo := lb_scalar_select(p, cond, xlo, ylo)
		hi := lb_scalar_select(p, cond, xhi, yhi)
		return lb_wide_from_words(p, x.type, lo, hi)
	}
	assert(!y.is_address)
	cond := lb_emit_compare_zero(p, .Ne, cond)
	dt := lb_scalar_dt(x.type)
	assert(dt == lb_scalar_dt(y.type))
	bits_type := lb_scalar_bits_type(i64(bac.DT_SIZE[dt]))
	x_bits := lb_scalar_transmute(p, x, bits_type)
	y_bits := lb_scalar_transmute(p, y, bits_type)
	// AMD64 cmov only operates on general registers and has no byte form.
	select_type := checker.t_u32 if bac.DT_SIZE[dt] < 4 else bits_type
	x_bits = lb_emit_int_cast_unsigned_bits(p, x_bits, select_type)
	y_bits = lb_emit_int_cast_unsigned_bits(p, y_bits, select_type)
	node := bac.add_select(
		&p.ir,
		"select",
		lb_scalar_dt(select_type),
		x_bits.node,
		y_bits.node,
		cond.node,
	)
	bits := lb_emit_int_cast_unsigned_bits(
		p,
		{lb_retain(p, node), select_type, false, nil},
		bits_type,
	)
	return lb_scalar_transmute(p, bits, x.type)
}

lb_scalar_byte_swap :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
) -> lbValue {
	size := checker.type_size_of(type)
	assert(size == checker.type_size_of(value.type))
	if checker.is_type_integer_128bit(checker.core_type(type)) {
		lo, hi := lb_wide_words(p, value)
		return lb_wide_from_words(
			p,
			type,
			lb_scalar_byte_swap(p, hi, hi.type),
			lb_scalar_byte_swap(p, lo, lo.type),
		)
	}
	it := lb_scalar_bits_type(size)
	bits := lb_scalar_transmute(p, value, it)
	masks := [3]i64{0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff}
	for i := 0; i64(1 << uint(i)) < size; i += 1 {
		count := i64(8 << uint(i))
		shift := lb_const_int(p, it, count)
		mask := lb_const_int(p, it, masks[i])
		lo := lb_emit_binop(p, .Shl, lb_emit_binop(p, .And, bits, mask), shift)
		hi := lb_emit_binop(p, .And, lb_emit_binop(p, .U_Shr, bits, shift), mask)
		bits = lb_emit_binop(p, .Or, lo, hi)
	}
	return lb_scalar_transmute(p, bits, type)
}

lb_half_to_float :: proc(p: ^lbProcedure, value: lbValue) -> lbValue {
	bits := lb_scalar_transmute(p, value, checker.t_u16)
	bits = lb_emit_int_cast_unsigned_bits(p, bits, checker.t_u32)
	magnitude := lb_emit_binop(p, .And, bits, c(p, 0x7fff))
	shifted := lb_emit_binop(p, .Shl, magnitude, c(p, 13))
	shifted_float := lb_scalar_transmute(p, shifted, checker.t_f32)
	// Multiplication rebiases both normal and subnormal values exactly.
	scaled := lb_emit_binop(
		p,
		.Mul,
		shifted_float,
		lb_const_float(p, checker.t_f32, f64(1 << 112)),
	)
	result := lb_scalar_transmute(p, scaled, checker.t_u32)
	special := lb_emit_compare(p, .U_Ge, magnitude, c(p, 0x7c00))
	inf_nan := lb_emit_binop(
		p,
		.Or,
		lb_emit_binop(p, .And, shifted, c(p, 0x007fffff)),
		c(p, 0x7f800000),
	)
	is_nan := lb_emit_compare(p, .U_Gt, magnitude, c(p, 0x7c00))
	quiet := lb_scalar_select(p, is_nan, c(p, 0x00400000), c(p, 0))
	inf_nan = lb_emit_binop(p, .Or, inf_nan, quiet)
	result = lb_scalar_select(p, special, inf_nan, result)
	sign := lb_emit_binop(
		p,
		.Shl,
		lb_emit_binop(p, .And, bits, c(p, 0x8000)),
		c(p, 16),
	)
	return lb_scalar_transmute(
		p,
		lb_emit_binop(p, .Or, result, sign),
		checker.t_f32,
	)

	c :: proc(p: ^lbProcedure, bits: i64) -> lbValue {
		return lb_const_int(p, checker.t_u32, bits)
	}
}

lb_float_to_half :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
) -> lbValue {
	assert(lb_scalar_dt(value.type) == .F64)
	bits := lb_scalar_transmute(p, value, checker.t_u64)
	sign := lb_emit_binop(
		p,
		.And,
		lb_emit_int_lshr_bits(p, bits, 48),
		c(p, 0x8000),
	)
	abs_bits := lb_emit_binop(p, .And, bits, c(p, 0x7fffffffffffffff))
	exponent := lb_emit_int_lshr_bits(p, abs_bits, 52)
	mantissa := lb_emit_binop(p, .And, abs_bits, c(p, 0x000fffffffffffff))

	normals := lb_emit_binop(
		p,
		.Sub,
		rounded(p, abs_bits, c(p, 42)),
		c(p, 1008 << 10),
	)
	hidden := lb_emit_binop(p, .Or, mantissa, c(p, 0x0010000000000000))
	shift := lb_emit_binop(p, .Sub, c(p, 1051), exponent)
	subnormals := rounded(p, hidden, shift)
	is_tiny := lb_emit_compare(p, .U_Lt, exponent, c(p, 998))
	subnormals = lb_scalar_select(p, is_tiny, c(p, 0), subnormals)
	is_normal := lb_emit_compare(p, .U_Ge, exponent, c(p, 1009))
	finite := lb_scalar_select(p, is_normal, normals, subnormals)

	overflow := lb_emit_compare(p, .U_Gt, exponent, c(p, 1038))
	is_nan := lb_emit_compare(p, .U_Gt, abs_bits, c(p, 0x7ff0000000000000))
	nan := lb_emit_binop(
		p,
		.Or,
		lb_emit_int_lshr_bits(p, mantissa, 42),
		c(p, 0x7e00),
	)
	special := lb_scalar_select(p, is_nan, nan, c(p, 0x7c00))
	abs_half := lb_scalar_select(p, overflow, special, finite)
	result := lb_emit_binop(p, .Or, abs_half, sign)
	return lb_emit_int_cast_unsigned_bits(p, result, type)

	c :: proc(p: ^lbProcedure, bits: i64) -> lbValue {
		return lb_const_int(p, checker.t_u64, bits)
	}

	rounded :: proc(p: ^lbProcedure, bits, shift: lbValue) -> lbValue {
		// Adding one less than half plus the retained low bit rounds ties to even.
		one := c(p, 1)
		half := lb_emit_binop(p, .Shl, one, lb_emit_binop(p, .Sub, shift, one))
		bias := lb_emit_binop(p, .Sub, half, one)
		lsb := lb_emit_binop(p, .And, lb_emit_binop(p, .U_Shr, bits, shift), one)
		adjusted := lb_emit_binop(p, .Add, bits, lb_emit_binop(p, .Add, bias, lsb))
		return lb_emit_binop(p, .U_Shr, adjusted, shift)
	}
}

lb_add_local :: proc(
	p: ^lbProcedure,
	name: string,
	type: ^Type,
	zeroed := false,
) -> lbAddr {
	return lb_add_local_aligned(p, name, type, zeroed, 0)
}

lb_add_local_aligned :: proc(
	p: ^lbProcedure,
	name: string,
	type: ^Type,
	zeroed: bool,
	min_alignment: i64,
) -> lbAddr {
	context.allocator = p.allocator
	alignment := checker.type_align_of(type)
	if checker.is_type_matrix(type) do alignment *= 2
	alignment = max(alignment, min_alignment, 1)
	assert(alignment & (alignment - 1) == 0)

	size := max(checker.type_size_of(type), 1)
	node: bac.Node_ID
	// bac places a local of size S at a multiple of min(16, 2^ctz(S)).
	if alignment <= min(16, size & -size) {
		assert(size <= i64(max(i32)))
		local := bac.add_local(&p.ir, name, p.root_mem)
		bac.set_local_size(&p.ir, local, i32(size))
		node = bac.add_local_addr(&p.ir, name, local)
	} else {
		assert(size + alignment - 1 <= i64(max(i32)) - 7)
		local := bac.add_local(&p.ir, name, p.root_mem)
		bac.set_local_size(&p.ir, local, i32(size + alignment - 1))
		node = aligned_local_address(p, name, local, alignment)
	}
	addr := lbAddr {
		node = lb_retain(p, node),
		type = type,
	}
	p.address_info[node] = {
		alignment = alignment,
		is_local  = true,
	}

	if zeroed {
		lb_mem_zero_ptr(p, addr, type, u32(alignment))
	}
	return addr

	aligned_local_address :: proc(
		p: ^lbProcedure,
		name: string,
		local: bac.Node_ID,
		alignment: i64,
	) -> bac.Node_ID {
		node := bac.add_local_addr(&p.ir, name, local)
		pad := bac.add_c_int(&p.ir, "align.pad", .I64, alignment - 1)
		limit := bac.add_c_int(&p.ir, "align.mask", .I64, -alignment)
		top := bac.add_bin_op(&p.ir, "align.up", .Add, .I64, node, pad)
		return bac.add_bin_op(&p.ir, "align.local", .And, .I64, top, limit)
	}
}

// Generated slots also need the E2 aggregate layout and alignment rules.
lb_add_local_generated :: proc(
	p: ^lbProcedure,
	type: ^Type,
	zeroed: bool,
) -> lbAddr {
	return lb_add_local(p, "", type, zeroed)
}

lb_add_local_generated_temp :: proc(
	p: ^lbProcedure,
	type: ^Type,
	min_alignment: i64,
) -> lbAddr {
	return lb_add_local_aligned(p, "", type, false, min_alignment)
}

lb_add_local_entity :: proc(
	p: ^lbProcedure,
	type: ^Type,
	e: ^checker.Entity,
	zero_init := true,
	force_no_init := false,
) -> lbAddr {
	zero_init := zero_init
	name: string
	alignment: i64
	if e != nil {
		name = e.token.string if e.token.string != "_" else ""
		if e.kind == .Entity_Variable do alignment = e.Variable.custom_align
	}
	if !zero_init && !force_no_init {
		elem := checker.core_array_type(type)
		zero_init =
			checker.type_size_of_struct_pretend_is_packed(elem) !=
			checker.type_size_of(elem)
	}
	addr := lb_add_local_aligned(p, name, type, zero_init, alignment)
	lb_add_entity_local(p, e, lb_addr_get_ptr(p, addr))
	return addr
}

lb_snapshot_value :: proc(p: ^lbProcedure, value: lbValue) -> lbValue {
	if !value.is_address do return value
	// Values returned by a load already own a private copy.
	if value.node in p.load_addresses do return value
	addr := lb_add_local_generated(p, value.type, false)
	lb_emit_store(p, addr, value)
	return {node = addr.node, type = value.type, is_address = true}
}

lb_compound_literal_local_addr :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
) -> (
	lbAddr,
	bool,
) {
	addr, ok := p.compound_locals[expr]
	delete_key(&p.compound_locals, expr)
	return addr, ok
}

lb_emit_load :: proc(p: ^lbProcedure, addr: lbAddr) -> lbValue {
	value := lb_emit_load_storage(p, addr)
	return lb_record_load(p, value, addr)
}

lb_record_load :: proc(
	p: ^lbProcedure,
	value: lbValue,
	addr: lbAddr,
) -> lbValue {
	value := value
	previous, found := p.load_addresses[value.node]
	if found &&
	   (previous.node != addr.node ||
			   previous.type != addr.type ||
			   previous.kind != lbAddr_Default ||
			   addr.kind != lbAddr_Default) {
		// Interned scalar loads can have distinct provenance even when their bytes agree.
		assert(!value.is_address)
		slot := lb_add_local_generated(p, value.type, false)
		lb_emit_store(p, slot, value)
		value = lb_emit_load_storage(p, slot)
	}
	context.allocator = p.allocator
	p.load_addresses[value.node] = addr
	return value
}

lb_emit_load_storage :: proc(p: ^lbProcedure, addr: lbAddr) -> lbValue {
	assert(addr.node != 0 && addr.type != nil)
	if lb_type_is_address(addr.type) {
		slot := lb_add_local_generated(p, addr.type, false)
		if lb_is_simd_v128(addr.type) {
			lb_copy_simd_v128(p, slot.node, addr.node)
			return {node = slot.node, type = slot.type, is_address = true}
		}
		lb_emit_memcpy(
			p,
			{node = slot.node, type = checker.t_rawptr},
			u32(lb_pointer_alignment(p, slot.node)),
			{node = addr.node, type = checker.t_rawptr},
			u32(lb_pointer_alignment(p, addr.node)),
			lb_const_int(p, checker.t_uintptr, checker.type_size_of(addr.type)),
			false,
		)
		return {node = slot.node, type = slot.type, is_address = true}
	}

	b := lb_current_block(p)
	type := checker.base_type(addr.type)
	if type.kind == .Type_Tuple do type = type.Tuple.variables[0].type
	node := ssa.add_load(
		&p.ir,
		"load",
		lb_scalar_dt(type),
		b.ctrl,
		b.mem,
		addr.node,
	)
	return {lb_retain(p, node), addr.type, false, nil}
}

// Range bindings need the original lvalue even if the loaded value is copied.
lb_load_address :: proc(p: ^lbProcedure, value: lbValue) -> (lbAddr, bool) {
	addr := p.load_addresses[value.node]
	return addr, addr.node != 0
}

lb_emit_load_ptr :: proc(p: ^lbProcedure, value: lbValue) -> lbValue {
	assert(value.node != 0)
	type := checker.base_type(value.type)
	#partial switch type.kind {
	case checker.Type_MultiPointer:
		return lb_emit_load(p, {node = value.node, type = type.MultiPointer.elem})
	case checker.Type_SoaPointer:
		return lb_addr_load(p, lb_addr_soa_variable_from_soa_ptr(p, value))
	}
	assert(checker.is_type_pointer(value.type))
	return lb_emit_load(
		p,
		{node = value.node, type = checker.type_deref(value.type)},
	)
}

lb_is_alloca_addr :: proc(p: ^lbProcedure, addr: lbAddr) -> bool {
	return(
		addr.node != 0 &&
		(p.address_info[addr.node].is_local ||
				bac.get_node(&p.ir, addr.node).itype == .Local_Addr) \
	)
}

lb_emit_store :: proc(p: ^lbProcedure, addr: lbAddr, value: lbValue) {
	if p.current == nil || p.current.terminated do return
	value := value
	if value.static_value != nil && value.static_value.is_undef {
		return
	}
	if value.static_value != nil && lb_type_is_address(addr.type) {
		// An all-zero aggregate is a memset, not a copy from zeroed data.
		image := value.static_value.image
		if len(image.relocs) == 0 && slice.all_of(image.bytes, 0) {
			lb_mem_zero_ptr(p, addr, addr.type, u32(checker.type_align_of(addr.type)))
			return
		}
	}
	if value.node == 0 && value.static_value != nil {
		value = lb_materialize_static_value(p, value)
	}
	assert(addr.node != 0 && value.node != 0)
	if checker.is_type_boolean(addr.type) &&
	   !checker.are_types_identical(addr.type, value.type) {
		value = lb_emit_conv(p, value, addr.type)
	}
	size := checker.type_size_of(addr.type)
	assert(size == checker.type_size_of(value.type))
	if size == 0 do return
	if value.is_address {
		assert(lb_type_is_address(addr.type))
		if addr.node == value.node do return
		if lb_is_simd_v128(addr.type) {
			lb_copy_simd_v128(p, addr.node, value.node)
			return
		}
		lb_emit_memmove(
			p,
			{node = addr.node, type = checker.t_rawptr},
			u32(lb_pointer_alignment(p, addr.node)),
			{node = value.node, type = checker.t_rawptr},
			u32(lb_pointer_alignment(p, value.node)),
			lb_const_int(p, checker.t_uintptr, size),
			false,
		)
		return
	}

	b := lb_current_block(p)
	assert(!lb_type_is_address(addr.type))
	assert(bac.DT_SIZE[bac.get_node(&p.ir, value.node).dt] == int(size))
	if bits := bac.get_extra(&p.ir, value.node, bac.CInt);
	   p.abi_function_type != nil && bits != nil && bits.value == 0 {
		// A scalar zero store can be incorrectly discarded across a memory fork.
		byte := lb_const_int(p, checker.t_u8, 0)
		count := lb_const_int(p, checker.t_int, size)
		b.mem = lb_retain(
			p,
			bac.add_set(
				&p.ir,
				"zero",
				b.ctrl,
				b.mem,
				addr.node,
				byte.node,
				count.node,
			),
		)
		return
	}
	// ssa.add_store drops the control of stack and global stores, and bac then
	// hoists them out of a case body once its memory phi folds (BLOCKERS.md).
	b.mem = lb_retain(
		p,
		bac.add_store(&p.ir, "store", b.ctrl, b.mem, addr.node, value.node),
	)
}

lb_emit_store_writes_every_byte :: proc(
	p: ^lbProcedure,
	type: ^Type,
	value: lbValue,
) -> bool {
	return(
		value.node != 0 &&
		(value.static_value == nil || !value.static_value.is_undef) &&
		checker.are_types_identical(type, value.type) \
	)
}

lb_emit_call :: proc(
	p: ^lbProcedure,
	symbol: u32,
	args: []lbValue,
	result: ^Type,
	imported := false,
) -> lbValue {
	b := lb_current_block(p)
	context.allocator, _ = host.scratch_begin(p.allocator)
	regs := make([dynamic]bac.Node_ID, 0, bac.CALL_PREFIX + len(args))
	spills := make([dynamic]bac.Node_ID, 0, len(args))
	append(&regs, b.ctrl, b.mem, bac.find_or_create_node(&p.ir, .Sym))

	used: [2]int
	for arg in args {
		assert(!arg.is_address)
		if lb_scalar_arg_spilled(&used, lb_scalar_dt(arg.type)) {
			// Full C stack argument classification belongs to B5.
			assert(bac.DT_SIZE[lb_scalar_dt(arg.type)] == 8)
			append(&spills, arg.node)
		} else {
			append(&regs, arg.node)
		}
	}
	append(&regs, ..spills[:])
	b.ctrl, b.mem = ssa.make_call(
		&p.ir,
		regs[:],
		{cid = symbol, flags = {imported = imported}},
	)
	lb_retain(p, b.mem)
	if result == nil do return {}
	return {
		lb_retain(p, ssa.add_call_ret(&p.ir, b.ctrl, lb_scalar_dt(result))),
		result,
		false,
		nil,
	}
}

// E5 derives the ABI from the typed callee, including indirect calls.
lb_emit_call_value :: proc(
	p: ^lbProcedure,
	value: lbValue,
	args: []lbValue,
	inlining := checker.ProcInlining_none,
	tailing := checker.ProcTailing_none,
	sret_dst: ^lbValue = nil,
) -> lbValue {
	return lb_abi_call(p, value, args, sret_dst, inlining)
}

lb_emit_return :: proc(p: ^lbProcedure, value: lbValue = {}) {
	if p.abi_function_type != nil {
		lb_abi_return(p, value)
		return
	}
	lb_current_block(p)
	e := lb_emit_jump(p, p.exit)
	if p.result != nil do lb_add_phi_incoming(p.result, e, value)
	else do assert(value.node == 0)
}

lb_finish_procedure :: proc(p: ^lbProcedure, flags: bac.Opt_Flags) {
	lb_seal_procedure(p, flags)
	lb_optimize_graph(&p.ir)
}

lb_seal_procedure :: proc(p: ^lbProcedure, flags: bac.Opt_Flags) {
	assert(!p.finished)
	lb_seal_blocks(p)
	for scope in p.retained do bac.unpin(&p.ir, scope)
	p.finished = true
	p.ir.opt_flags = flags &~ {.Inline}
}

lb_optimize_graph :: proc(ir: ^bac.Proc) {
	hints := amd64.OPT_HINTS
	hints.select_types = {}
	ssa.opt({ir, hints})
}

lb_emit_proc_code :: proc(
	p: ^lbProcedure,
	buf: bac.Codegen_Emit_Buf,
	mode: bac.Regalloc_Mode,
) -> bac.Codegen_Output {
	assert(p.finished && p.ir.node_spec == &ssa.SPEC)
	context.allocator, _ = host.scratch_begin(p.allocator)
	p.ir.node_spec = &amd64.SPEC
	bac.apply_peeps({prc = &p.ir})
	bac.compact(&p.ir)

	cc_table: [LB_AMD64_SWIFTSELF_CC + 1]bac.Call_Conv
	copy(cc_table[:], amd64.CC_TABLE[:])
	sysv := cc_table[amd64.AMD64_SYSTEMV_CC]
	context_args: [dynamic; 8]bac.Reg
	append(&context_args, amd64.R13)
	append(&context_args, ..sysv.args[amd64.RK_GENERAL])
	args := [2][]bac.Reg{context_args[:], sysv.args[amd64.RK_VECTOR]}

	// Setting up swiftself overwrites the caller's R13; the callee preserves the R13 it receives.
	context_clobbers: [dynamic; 16]bac.Reg
	append(&context_clobbers, ..sysv.caller_saved[amd64.RK_GENERAL])
	append(&context_clobbers, amd64.R13)
	clobbers := [2][]bac.Reg {
		context_clobbers[:],
		sysv.caller_saved[amd64.RK_VECTOR],
	}

	swiftself := sysv
	swiftself.args = args[:]
	swiftself.caller_saved = clobbers[:]
	cc_table[LB_AMD64_SWIFTSELF_CC] = swiftself
	cc := u32(amd64.AMD64_SYSTEMV_CC)
	if p.abi_function_type != nil do cc = p.abi_function_type.ccid

	return ssa.compile(
		{
			prc = &p.ir,
			abi = &cc_table[cc],
			cc_table = cc_table[:],
			buf = buf,
			regalloc_mode = mode,
			param_specs = p.params,
			lib_calls = {copy = {id = ELF_MEMMOVE_ID}, set = {id = ELF_MEMSET_ID}},
		},
	)
}
