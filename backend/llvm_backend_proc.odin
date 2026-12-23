package backend

import "../checker"
import "../vendored/odin-son/bac/ssa"
import "base:runtime"
import "core:fmt"
import "core:sync"

// Odin/src/llvm_backend_proc.cpp at 709b1cf510c95f4890976aae2f57e06e2efde230.

// 27–57
lb_mem_copy_overlapping :: proc(
	p: ^lbProcedure,
	dst, src, len: lbValue,
	is_volatile := false,
) {
	dst := lb_emit_conv(p, dst, checker.t_rawptr)
	src := lb_emit_conv(p, src, checker.t_rawptr)
	len := lb_emit_conv(p, len, checker.t_int)
	lb_emit_memmove(p, dst, 1, src, 1, len, is_volatile)
}

// 61–87
lb_mem_copy_non_overlapping :: proc(
	p: ^lbProcedure,
	dst, src, len: lbValue,
	is_volatile := false,
) {
	dst := lb_emit_conv(p, dst, checker.t_rawptr)
	src := lb_emit_conv(p, src, checker.t_rawptr)
	len := lb_emit_conv(p, len, checker.t_int)
	lb_emit_memcpy(p, dst, 1, src, 1, len, is_volatile)
}

// 90–104
lb_can_inline_small_mem_copy :: proc(p: ^lbProcedure, len: lbValue) -> bool {
	if p.is_startup {
		return false
	}
	_, is_constant := lb_immediate_integer(p, len)
	if is_constant {
		return false
	}
	if checker.build_context.optimization_level <
	   i32(checker.OptimizationLevel_Speed) {
		return false
	}
	#partial switch checker.build_context.metrics.arch {
	case checker.TargetArch_amd64,
	     checker.TargetArch_i386,
	     checker.TargetArch_arm64:
		return true
	}
	return false
}

// 106–120
lb_mem_copy_head_and_tail :: proc(
	p: ^lbProcedure,
	dst, src, len: lbValue,
	bits: u32,
) {
	unsigned_types := [9]^Type {
		1 = checker.t_u8,
		2 = checker.t_u16,
		4 = checker.t_u32,
		8 = checker.t_u64,
	}
	size := bits / 8
	assert(bits == 8 || bits == 16 || bits == 32 || bits == 64)
	int_type := unsigned_types[size]

	tail := lb_emit_binop(p, .Sub, len, lb_const_int(p, len.type, i64(size)))
	src_tail := lb_emit_ptr_offset_raw(
		p,
		lb_emit_conv(p, src, checker.t_u8_ptr),
		tail,
	)
	dst_tail := lb_emit_ptr_offset_raw(
		p,
		lb_emit_conv(p, dst, checker.t_u8_ptr),
		tail,
	)

	src_head := lb_emit_ptr_with_max_alignment(p, src, int_type, 1)
	src_tail = lb_emit_ptr_with_max_alignment(p, src_tail, int_type, 1)
	head_value := lb_emit_load_ptr(p, src_head)
	tail_value := lb_emit_load_ptr(p, src_tail)

	dst_head := lb_emit_ptr_with_max_alignment(p, dst, int_type, 1)
	dst_tail = lb_emit_ptr_with_max_alignment(p, dst_tail, int_type, 1)
	lb_emit_store(p, {node = dst_head.node, type = int_type}, head_value)
	lb_emit_store(p, {node = dst_tail.node, type = int_type}, tail_value)
}

// 122–186
lb_mem_copy_small_inline :: proc(
	p: ^lbProcedure,
	dst, src, len: lbValue,
	overlapping: bool,
) {
	dst := lb_emit_conv(p, dst, checker.t_rawptr)
	src := lb_emit_conv(p, src, checker.t_rawptr)
	len := lb_emit_conv(p, len, checker.t_uintptr)

	up_to_16 := lb_create_block(p, "copy.up_to_16")
	over_16 := lb_create_block(p, "copy.over_16")
	from_8 := lb_create_block(p, "copy.8_16")
	below_8 := lb_create_block(p, "copy.below_8")
	from_4 := lb_create_block(p, "copy.4_7")
	below_4 := lb_create_block(p, "copy.below_4")
	from_1 := lb_create_block(p, "copy.1_3")
	done := lb_create_block(p, "copy.done")

	lb_emit_if(
		p,
		lb_emit_comp(
			p,
			checker.Token_LtEq,
			len,
			lb_const_int(p, checker.t_uintptr, 16),
		),
		up_to_16,
		over_16,
	)

	lb_start_block(p, over_16)
	if overlapping {
		lb_mem_copy_overlapping(p, dst, src, len, false)
	} else {
		lb_mem_copy_non_overlapping(p, dst, src, len, false)
	}
	lb_emit_jump(p, done)

	lb_start_block(p, up_to_16)
	lb_emit_if(
		p,
		lb_emit_comp(
			p,
			checker.Token_GtEq,
			len,
			lb_const_int(p, checker.t_uintptr, 8),
		),
		from_8,
		below_8,
	)

	lb_start_block(p, from_8)
	lb_mem_copy_head_and_tail(p, dst, src, len, 64)
	lb_emit_jump(p, done)

	lb_start_block(p, below_8)
	lb_emit_if(
		p,
		lb_emit_comp(
			p,
			checker.Token_GtEq,
			len,
			lb_const_int(p, checker.t_uintptr, 4),
		),
		from_4,
		below_4,
	)

	lb_start_block(p, from_4)
	lb_mem_copy_head_and_tail(p, dst, src, len, 32)
	lb_emit_jump(p, done)

	lb_start_block(p, below_4)
	lb_emit_if(
		p,
		lb_emit_comp(
			p,
			checker.Token_NotEq,
			len,
			lb_const_int(p, checker.t_uintptr, 0),
		),
		from_1,
		done,
	)

	lb_start_block(p, from_1)
	{
		one := lb_const_int(p, len.type, 1)
		offsets := [3]lbValue {
			lb_const_int(p, len.type, 0),
			lb_emit_binop(p, .U_Shr, len, one),
			lb_emit_binop(p, .Sub, len, one),
		}
		bytes: [3]lbValue
		src := lb_emit_conv(p, src, checker.t_u8_ptr)
		for offset, i in offsets {
			ptr := lb_emit_ptr_offset_raw(p, src, offset)
			bytes[i] = lb_emit_load_ptr(p, ptr)
		}
		dst := lb_emit_conv(p, dst, checker.t_u8_ptr)
		for offset, i in offsets {
			ptr := lb_emit_ptr_offset_raw(p, dst, offset)
			lb_emit_store(p, {node = ptr.node, type = checker.t_u8}, bytes[i])
		}
	}
	lb_emit_jump(p, done)

	lb_start_block(p, done)
}

// 246–562; B5 fresh: procedure registration, linkage and ABI.
lb_create_procedure :: proc(
	m: ^lbModule,
	entity: ^checker.Entity,
	ignore_body := false,
) -> ^lbProcedure {
	assert(entity != nil && entity.kind == .Entity_Procedure)
	type := checker.base_type(entity.type)
	assert(type.kind == .Type_Proc)
	is_foreign := entity.Procedure.is_foreign
	if !is_foreign && type.Proc.is_polymorphic && !type.Proc.is_poly_specialized do return nil

	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	name := lb_get_entity_name(m, entity)
	sync.atomic_store(&entity.code_gen_module, cast(^checker.lbModule)m)
	if p := lb_lookup_procedure(m, name); p != nil {
		sync.atomic_store(&entity.code_gen_procedure, cast(^checker.lbProcedure)p)
		lb_add_entity_symbol(
			m,
			entity,
			{kind = p.value.kind, id = p.value.id, type = entity.type},
		)
		if ignore_body || is_foreign || p.body != nil do return p
	} else if is_foreign && entity.Procedure.foreign_library != nil {
		lb_add_foreign_library_path(m, entity.Procedure.foreign_library)
	}

	p := lb_create_dummy_procedure(m, name, entity.type)
	p.entity = entity
	p.is_foreign = is_foreign || ignore_body
	p.is_export = entity.Procedure.is_export
	p.is_entry_point = m.info != nil && m.info.entry_point == entity
	p.uses_branch_location = entity.Procedure.uses_branch_location
	decl := entity.decl_info
	if decl != nil {
		p.type_expr = decl.type_expr
		if !p.is_foreign && decl.proc_lit != nil {
			assert(decl.proc_lit.kind == .Ast_ProcLit)
			p.body = decl.proc_lit.ProcLit.body
			p.tags = u64(decl.proc_lit.ProcLit.tags)
		}
	}
	m.elf_procs[p.value.id].binding = .Local
	if p.is_foreign do m.elf_procs[p.value.id].binding = .Undefined
	else if p.is_export do m.elf_procs[p.value.id].binding = .Global

	sync.atomic_store(&entity.code_gen_procedure, cast(^checker.lbProcedure)p)
	lb_add_entity_symbol(m, entity, p.value)
	return p
}

// 564–628; B5 fresh: generated-procedure registration and ABI.
lb_create_dummy_procedure :: proc(
	m: ^lbModule,
	link_name: string,
	type: ^Type,
) -> ^lbProcedure {
	context.allocator = m.allocator
	assert(checker.base_type(type).kind == .Type_Proc)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	if p := lb_lookup_procedure(m, link_name); p != nil {
		if p.is_foreign {
			// Runtime declares startup and cleanup before their generated bodies exist.
			assert(!p.is_done && checker.are_types_identical(p.type, type))
			p.entity = nil
			p.is_foreign = false
			p.type = type
			p.value.type = type
			p.abi_function_type^ = lb_abi_function_type(type, m.allocator, m)
			m.elf_procs[p.value.id].binding = .Local
			lb_add_member(m, link_name, p.value)
		}
		return p
	}
	_, found_member := lb_lookup_member(m, link_name)
	assert(!found_member)

	p := new(lbProcedure)
	p.module = m
	p.allocator = m.allocator
	p.children.allocator = m.allocator
	p.type = type
	p.name = link_name
	p.value = {kind = .Proc, id = u32(len(m.elf_procs)), type = type}
	p.abi_function_type = new(lbFunctionType)
	p.abi_function_type^ = lb_abi_function_type(type, m.allocator, m)
	m.elf_procs.allocator = m.allocator
	append(&m.elf_procs, Elf_Proc{name = link_name, binding = .Local})
	lb_add_procedure_value(m, p)
	lb_add_member(m, p.name, p.value)
	return p
}

// NOTE(bill): A memcpy of a small parameter becomes one wide load. That load cannot be store-forwarded
// from the caller's narrower field stores and stalls. Copy a few scalar fields one at a time instead.
// 720–758; B5 fresh: ABI parameter-copy policy and Odin field layout.
lb_copy_small_parameter :: proc(
	p: ^lbProcedure,
	dst, src: lbValue,
	type: ^Type,
) {
	assert(checker.are_types_identical(checker.type_deref(dst.type), type))
	assert(checker.are_types_identical(checker.type_deref(src.type), type))
	lb_emit_store(
		p,
		{node = dst.node, type = type},
		lb_emit_load(p, {node = src.node, type = type}),
	)
}

// 760–1020; B5 fresh: ABI prologue on the B1 entry/parameter primitives.
lb_begin_procedure_body :: proc(p: ^lbProcedure) {
	lb_abi_open_body(p)
	context.allocator = p.module.allocator
	ft := p.abi_function_type
	assert(ft != nil)
	if reason, unsupported := ft.unsupported.?; unsupported {
		lb_emit_unsupported_value(p, reason, p.curr_token_pos, ft.result.type)
		return
	}
	lb_abi_create_return_phis(p)

	decl := checker.decl_info_of_entity(p.entity)
	if decl != nil && decl.proc_ != nil {
		for label in decl.proc_.labels do append(&p.branch_blocks, lbBranchBlocks{label = label.label})
	}

	gen: ssa.Param_Gen
	stack_offset: int
	if ft.ccid == LB_AMD64_SWIFTSELF_CC {
		p.abi_context = {
			node = lb_abi_param_node(p, &gen, "context", .I64),
			type = checker.t_context_ptr,
		}
	}
	if ft.result.kind == .Pointer {
		node := lb_abi_param_node(p, &gen, "result.ptr", .I64)
		p.return_ptr = {
			node = node,
			type = ft.result.type,
		}
	}

	pt := &checker.base_type(p.type).Proc
	for arg, i in ft.args {
		e := pt.params.Tuple.variables[i]
		if e.kind != .Entity_Variable do continue
		param := lb_abi_param(p, &gen, e.token.string, arg, &stack_offset)
		append(&p.raw_input_parameters, param)
		if e.token.string == "" || checker.is_blank_ident(e.token) do continue

		ptr_type := checker.alloc_type_pointer(e.type)
		ptr := lbValue {
			node = param.node,
			type = ptr_type,
		}
		if arg.kind == .Scalar {
			addr := lb_abi_local(p, e.type)
			lb_emit_store(p, addr, param)
			ptr.node = addr.node
			{context.allocator = p.allocator
				checker.map_set(&p.direct_parameters, e, param)}
		}
		lb_add_entity_local(p, e, ptr)
	}
	if ft.has_context {
		if ft.ccid != LB_AMD64_SWIFTSELF_CC {
			arg := lb_abi_context_argument(ft^)
			p.abi_context = lb_abi_param(p, &gen, "context", arg, &stack_offset)
		}
		lb_push_context_onto_stack_from_implicit_parameter(p)
	}
	{context.allocator = p.allocator
		p.params = ssa.arg_gen_finalize(&p.ir, &gen)}
	lb_scan_for_sret_rvo(p)

	if pt.has_named_results {
		for e in pt.results.Tuple.variables {
			if e.token.string == "" do continue

			addr := lb_add_local_entity(p, e.type, e)
			if e.Variable.param_value.kind != .ParameterValue_Invalid {
				c := lb_handle_param_value(p, e.type, e.Variable.param_value, nil, nil)
				lb_addr_store(p, addr, c)
			}
		}
	}
}

lb_procedure_abi_param :: proc(
	p: ^lbProcedure,
	index: int,
	type: ^Type,
) -> lbValue {
	value := p.raw_input_parameters[index]
	if value.is_address {
		assert(checker.are_types_identical(checker.type_deref(type), value.type))
		return {node = value.node, type = type}
	}
	return lb_emit_conv(p, value, type)
}

// 1045–1050; B5 fresh: indirect parameter copy.
lb_copy_indirect_param :: proc(p: ^lbProcedure, ptr: lbValue) -> lbValue {
	type := checker.type_deref(ptr.type)
	dst := lb_abi_local(p, type)
	lb_copy_small_parameter(p, {node = dst.node, type = ptr.type}, ptr, type)
	return {node = dst.node, type = ptr.type}
}

// 1052–1069; B5 fresh: argument aliasing and by-value copy policy.
lb_copy_indirect_arg_if_aliased :: proc(
	p: ^lbProcedure,
	x, ptr: lbValue,
) -> lbValue {
	assert(x.is_address && x.node == ptr.node)
	return lb_copy_indirect_param(p, ptr)
}

// 1201–1240; B5 fresh: implicit return and CFG completion on B1.
lb_end_procedure_body :: proc(p: ^lbProcedure) {
	assert(p.abi_body != nil && lb_curr_procedure == p)
	if p.current != nil &&
	   !p.current.terminated &&
	   p.abi_function_type.result.type == nil {
		if len(p.defer_stmts) > 0 do lb_emit_defer_stmts(p, lbDeferExit_Return, nil, p.body)
		if p.current != nil && !p.current.terminated do lb_emit_return(p)
	}
	for block in p.blocks {
		if block.started && !block.terminated {
			lb_start_block(p, block)
			lb_emit_trap(p)
		}
	}
	lb_abi_close_body(p)
}

// 1242–1267
lb_build_nested_proc :: proc(
	p: ^lbProcedure,
	pd: ^checker.AstProcLit,
	e: ^checker.Entity,
) {
	assert(pd.body != nil)
	m := p.module
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)

	if sync.atomic_load_explicit(&e.min_dep_count, .Relaxed) == 0 ||
	   sync.atomic_load(&e.code_gen_procedure) != nil {
		// NOTE(bill): Nothing depends upon it so doesn't need to be built
		// NOTE(tf2spi): Code may already be generated (i.e. loop unrolling), don't regen it
		return
	}

	// NOTE(bil): Nested procedures are named by `lb_get_entity_name` from its enclosing declarations
	nested_proc := lb_create_procedure(p.module, e)
	if nested_proc == nil {
		// This is an unspecialized polymorphic procedure, skip codegen
		return
	}
	sync.atomic_store(&e.code_gen_procedure, cast(^checker.lbProcedure)nested_proc)

	value := nested_proc.value
	value.type = nested_proc.type

	lb_add_entity_symbol(m, e, value)
	append(&p.children, nested_proc)
	lb_enqueue_procedure(m, nested_proc)
}

// 1271–1284
lb_value_to_array :: proc(
	p: ^lbProcedure,
	allocator: runtime.Allocator,
	value: lbValue,
) -> [dynamic]lbValue {
	array: [dynamic]lbValue
	t := checker.base_type(value.type)
	if t == nil {
		// Do nothing
	} else if checker.is_type_tuple(t) {
		array = make([dynamic]lbValue, 0, len(t.Tuple.variables), allocator)
		lb_append_tuple_values(p, &array, value)
	} else {
		array = make([dynamic]lbValue, 1, allocator)
		array[0] = value
	}
	return array
}

lb_lookup_runtime_procedure_symbol :: proc(
	m: ^lbModule,
	name: string,
) -> lbSymbol {
	pkg := m.info.runtime_package
	hash: u32
	interned := checker.string_interner_insert(name, 0, &hash)
	e := checker.scope_lookup_current(pkg.scope, interned, hash)
	if e == nil {
		fmt.panicf("Runtime procedure not found: %s", name)
	}
	return lb_find_symbol_from_entity(m, e)
}

// 1561–1566
lb_lookup_runtime_procedure :: proc(m: ^lbModule, name: string) -> lbValue {
	symbol := lb_lookup_runtime_procedure_symbol(m, name)
	p := lb_curr_procedure
	assert(p != nil && p.module == m)
	return lb_emit_symbol_value(p, symbol)
}

// 1569–1573
lb_emit_runtime_call :: proc(
	p: ^lbProcedure,
	c_name: cstring,
	args: []lbValue,
) -> lbValue {
	name := string(c_name)
	proc_ := lb_emit_symbol_value(
		p,
		lb_lookup_runtime_procedure_symbol(p.module, name),
	)
	return lb_emit_call_value(p, proc_, args)
}

// 1575–1622
lb_emit_conjugate :: proc(
	p: ^lbProcedure,
	val: lbValue,
	type: ^Type,
) -> lbValue {
	res: lbValue
	t := val.type
	if checker.is_type_complex(t) {
		real := lb_emit_struct_ev(p, val, 0)
		imag := lb_emit_struct_ev(p, val, 1)
		imag = lb_emit_unary_arith(p, checker.Token_Sub, imag, imag.type)

		fields := [?]lbValue{real, imag}
		return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
	} else if checker.is_type_quaternion(t) {
		// @QuaternionLayout
		real := lb_emit_struct_ev(p, val, 3)
		imag := lb_emit_struct_ev(p, val, 0)
		jmag := lb_emit_struct_ev(p, val, 1)
		kmag := lb_emit_struct_ev(p, val, 2)
		imag = lb_emit_unary_arith(p, checker.Token_Sub, imag, imag.type)
		jmag = lb_emit_unary_arith(p, checker.Token_Sub, jmag, jmag.type)
		kmag = lb_emit_unary_arith(p, checker.Token_Sub, kmag, kmag.type)

		fields := [?]lbValue{imag, jmag, kmag, real}
		return lb_build_struct_value(p, type, raw_data(fields[:]), len(fields))
	} else if checker.is_type_array_like(t) {
		res = lb_addr_get_ptr(p, lb_add_local_generated(p, type, true))
		elem_type := checker.base_array_type(t)
		count := checker.get_array_type_count(t)
		for i in 0 ..< count {
			dst := lb_emit_array_epi(p, res, int(i))
			elem := lb_emit_struct_ev(p, val, i32(i))
			elem = lb_emit_conjugate(p, elem, elem_type)
			lb_emit_store(
				p,
				{node = dst.node, type = checker.type_deref(dst.type)},
				elem,
			)
		}
	} else if checker.is_type_matrix(t) {
		mt := checker.base_type(t)
		assert(mt.kind == checker.Type_Matrix)
		elem_type := mt.Matrix.elem
		res = lb_addr_get_ptr(p, lb_add_local_generated(p, type, true))
		for j in 0 ..< mt.Matrix.column_count {
			for i in 0 ..< mt.Matrix.row_count {
				dst := lb_emit_matrix_epi(p, res, int(i), int(j))
				elem := lb_emit_matrix_ev(p, val, int(i), int(j))
				elem = lb_emit_conjugate(p, elem, elem_type)
				lb_emit_store(
					p,
					{node = dst.node, type = checker.type_deref(dst.type)},
					elem,
				)
			}
		}
	}
	return lb_emit_load_ptr(p, res)
}

// 1896–1936
lb_expand_values :: proc(
	p: ^lbProcedure,
	val: lbValue,
	type: ^Type,
) -> lbValue {
	t := checker.base_type(val.type)

	if !checker.is_type_tuple(type) {
		if t.kind == checker.Type_Struct {
			assert(len(t.Struct.fields) == 1)
			return lb_emit_struct_ev(p, val, 0)
		} else if t.kind == checker.Type_Array {
			assert(t.Array.count == 1)
			return lb_emit_struct_ev(p, val, 0)
		} else {
			panic("Unknown type of expand_values")
		}
	}

	assert(checker.is_type_tuple(type))
	// NOTE(bill): Doesn't need to be zero because it will be initialized in the loops
	tuple := lb_addr_get_ptr(p, lb_add_local_generated(p, type, false))
	if t.kind == checker.Type_Struct {
		for field, src_index in t.Struct.fields {
			field_index := field.Variable.field_index
			f := lb_emit_struct_ev(p, val, field_index)
			ep := lb_emit_struct_ep(p, tuple, i32(src_index))
			lb_emit_store(p, {node = ep.node, type = checker.type_deref(ep.type)}, f)
		}
	} else if checker.is_type_array_like(t) {
		// TODO(bill): Clean-up this code
		ap := lb_address_from_load_or_generate_local(p, val)
		n := i32(checker.get_array_type_count(t))
		for i: i32 = 0; i < n; i += 1 {
			f := lb_emit_load_ptr(p, lb_emit_array_epi(p, ap, int(i)))
			ep := lb_emit_struct_ep(p, tuple, i)
			lb_emit_store(p, {node = ep.node, type = checker.type_deref(ep.type)}, f)
		}
	} else {
		panic("Unknown type of expand_values")
	}
	return {node = tuple.node, type = type, is_address = true}
}

// 2043–3449; B5 fresh: SIMD lowering and the unsupported registry.
lb_build_builtin_simd_proc :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	tv: checker.TypeAndValue,
	builtin_id: checker.BuiltinProcId,
) -> lbValue {
	args := expr.CallExpr.args
	if builtin_id == .BuiltinProc_simd_extract ||
	   builtin_id == .BuiltinProc_simd_replace {
		vector := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		vector = lb_snapshot_value(p, vector)
		index := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		if builtin_id == .BuiltinProc_simd_extract {
			return lb_emit_simd_extract_element(p, vector, index)
		}
		elem := lb_build_expr(p, args[2])
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_simd_insert_element(
			p,
			vector,
			elem,
			index,
			checker.ast_token(expr).pos,
		)
	}

	@(static, rodata)
	ops := #partial [checker.BuiltinProcId]checker.TokenKind {
		.BuiltinProc_simd_add     = .Token_Add,
		.BuiltinProc_simd_sub     = .Token_Sub,
		.BuiltinProc_simd_bit_and = .Token_And,
		.BuiltinProc_simd_bit_or  = .Token_Or,
		.BuiltinProc_simd_bit_xor = .Token_Xor,
	}
	op := ops[builtin_id]
	if op != .Token_Invalid {
		if _, ok := lb_simd_integer_lane(tv.type); !ok {
			return lb_unsupported_builtin(p, expr, tv.type, builtin_id, .SIMD)
		}
		lhs := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		lhs = lb_snapshot_value(p, lhs)
		rhs := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_simd_arith(p, op, lhs, rhs, tv.type)
	}

	@(static, rodata)
	lane_ops := #partial [checker.BuiltinProcId]checker.TokenKind {
		.BuiltinProc_simd_lanes_eq          = .Token_CmpEq,
		.BuiltinProc_simd_lanes_ne          = .Token_NotEq,
		.BuiltinProc_simd_lanes_lt          = .Token_Lt,
		.BuiltinProc_simd_lanes_le          = .Token_LtEq,
		.BuiltinProc_simd_lanes_gt          = .Token_Gt,
		.BuiltinProc_simd_lanes_ge          = .Token_GtEq,
		.BuiltinProc_simd_reduce_add_bisect = .Token_Add,
		.BuiltinProc_simd_reduce_mul_bisect = .Token_Mul,
		.BuiltinProc_simd_reduce_and        = .Token_And,
		.BuiltinProc_simd_reduce_or         = .Token_Or,
		.BuiltinProc_simd_reduce_min        = .Token_Lt,
		.BuiltinProc_simd_reduce_max        = .Token_Gt,
	}
	@(static, rodata)
	shift_ops := #partial [checker.BuiltinProcId]checker.TokenKind {
		.BuiltinProc_simd_shl        = .Token_Shl,
		.BuiltinProc_simd_shr        = .Token_Shr,
		.BuiltinProc_simd_shl_masked = .Token_Shl,
		.BuiltinProc_simd_shr_masked = .Token_Shr,
	}
	op = lane_ops[builtin_id]
	shift := shift_ops[builtin_id]
	// The masked forms follow C and wrap the count instead of saturating.
	masked :=
		builtin_id == .BuiltinProc_simd_shl_masked ||
		builtin_id == .BuiltinProc_simd_shr_masked
	is_select := builtin_id == .BuiltinProc_simd_select
	is_msbs := builtin_id == .BuiltinProc_simd_extract_msbs
	is_mask_extract := is_msbs || builtin_id == .BuiltinProc_simd_extract_lsbs
	if op == .Token_Invalid &&
	   shift == .Token_Invalid &&
	   !is_select &&
	   !is_mask_extract {
		return lb_unsupported_builtin(p, expr, tv.type, builtin_id, .SIMD)
	}

	if is_select {
		lane, ok := lb_simd_integer_lane(tv.type)
		cond := checker.base_type(checker.type_of_expr(args[0]))
		byte_cond := cond.kind == .Type_SimdVector && checker.type_size_of(cond) == 16
		if byte_cond {
			cond_elem := checker.core_type(cond.SimdVector.elem)
			byte_cond =
				checker.type_size_of(cond_elem) == 1 &&
				!checker.is_type_different_to_arch_endianness(cond_elem) &&
				(checker.is_type_integer(cond_elem) || checker.is_type_boolean(cond_elem))
		}
		if ok && lane == .I8 && byte_cond {
			values: [3]lbValue
			for arg, i in args {
				values[i] = lb_build_expr(p, arg)
				if lb_builtin_path_ended(p) do return {}
				if i + 1 < len(args) do values[i] = lb_snapshot_value(p, values[i])
			}
			return lb_emit_simd_select_bytes(p, values[0], values[1], values[2], tv.type)
		}
	}

	// Byte lanes of a 128-bit vector have single SSE2 instructions.
	if builtin_id == .BuiltinProc_simd_lanes_eq || is_mask_extract {
		if lane, ok := lb_simd_integer_lane(checker.type_of_expr(args[0])); ok && lane == .I8 {
			first := lb_build_expr(p, args[0])
			if lb_builtin_path_ended(p) do return {}
			if is_mask_extract do return lb_emit_simd_extract_bits(p, first, is_msbs, tv.type)

			first = lb_snapshot_value(p, first)
			second := lb_build_expr(p, args[1])
			if lb_builtin_path_ended(p) do return {}
			return lb_emit_simd_lanes_eq(p, first, second, tv.type)
		}
	}

	assert(1 <= len(args) && len(args) <= 3)
	elems: [3]^Type
	for arg, i in args {
		t := checker.base_type(checker.type_of_expr(arg))
		assert(t.kind == .Type_SimdVector)
		elem := checker.core_type(t.SimdVector.elem)
		is_mask := is_select && i == 0
		if !(checker.is_type_integer(elem) ||
			   is_mask && checker.is_type_boolean(elem)) ||
		   checker.is_type_different_to_arch_endianness(elem) ||
		   checker.type_size_of(elem) > 8 ||
		   checker.type_size_of(t) > 32 {
			return lb_unsupported_builtin(p, expr, tv.type, builtin_id, .SIMD)
		}
		elems[i] = t.SimdVector.elem
	}

	ptrs: [3]lbValue
	for arg, i in args {
		value := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		if i + 1 < len(args) do value = lb_snapshot_value(p, value)
		assert(value.is_address)
		ptrs[i] = {
			node = value.node,
			type = checker.alloc_type_pointer(value.type),
		}
	}

	count := checker.get_array_type_count(checker.type_deref(ptrs[0].type))
	if is_mask_extract {
		result := lb_const_int(p, checker.t_u64, 0)
		one := lb_const_int(p, checker.t_u64, 1)
		for i in 0 ..< count {
			lane := lb_emit_int_cast_unsigned_bits(
				p,
				load_lane(p, ptrs[0], elems[0], i),
				checker.t_u64,
			)
			if is_msbs {
				lane = lb_emit_int_lshr_bits(
					p,
					lane,
					u64(8 * checker.type_size_of(elems[0]) - 1),
				)
			}
			bit := lb_emit_binop(p, .And, lane, one)
			bit = lb_emit_binop(p, .Shl, bit, lb_const_int(p, checker.t_u64, i))
			result = lb_emit_binop(p, .Or, result, bit)
		}
		return lb_emit_conv(p, result, tv.type)
	}

	if len(args) == 1 {
		result := load_lane(p, ptrs[0], elems[0], 0)
		for i in 1 ..< count {
			lane := load_lane(p, ptrs[0], elems[0], i)
			#partial switch op {
			case .Token_And, .Token_Or, .Token_Add, .Token_Mul:
				result = lb_emit_arith(p, op, result, lane, tv.type)
			case .Token_Lt, .Token_Gt:
				result = lb_emit_select(
					p,
					lb_emit_comp(p, op, result, lane),
					result,
					lane,
				)
			case:
				unreachable()
			}
		}
		return result
	}

	slot := lb_add_local_generated(p, tv.type, false)
	dst := lb_addr_get_ptr(p, slot)
	elem := checker.base_array_type(tv.type)
	for i in 0 ..< count {
		x := load_lane(p, ptrs[0], elems[0], i)
		y := load_lane(p, ptrs[1], elems[1], i)
		lane: lbValue
		if is_select {
			z := load_lane(p, ptrs[2], elems[2], i)
			lane = lb_emit_select(p, x, y, z)
		} else if shift != .Token_Invalid {
			if masked {
				bits := 8 * checker.type_size_of(elems[0]) - 1
				y = lb_emit_arith(
					p,
					.Token_And,
					y,
					lb_const_int(p, elems[1], bits),
					elems[1],
				)
			}
			lane = lb_emit_arith(p, shift, x, y, elems[0])
		} else {
			// The pinned comparisons sign-extend their i1 predicates to mask lanes.
			cond := lb_emit_comp(p, op, x, y)
			lane = lb_emit_int_neg(p, lb_emit_conv(p, cond, elem))
		}
		ptr := lb_offset_pointer(p, dst, elem, i * checker.type_size_of(elem))
		lb_emit_store(p, {node = ptr.node, type = elem}, lane)
	}
	return {node = slot.node, type = tv.type, is_address = true}

	load_lane :: proc(
		p: ^lbProcedure,
		ptr: lbValue,
		elem: ^Type,
		i: i64,
	) -> lbValue {
		lane := lb_offset_pointer(p, ptr, elem, i * checker.type_size_of(elem))
		return lb_emit_load_storage(p, {node = lane.node, type = elem})
	}
}

// 3559–5551; B5 fresh: E7 builtin dispatcher.
lb_build_builtin_proc :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	tv: checker.TypeAndValue,
	id: checker.BuiltinProcId,
) -> lbValue {
	assert(expr.kind == checker.Ast_CallExpr)
	ce := &expr.CallExpr
	args := ce.args

	if .BuiltinProc__simd_begin < id && id < .BuiltinProc__simd_end {
		return lb_build_builtin_simd_proc(p, expr, tv, id)
	}

	#partial switch id {
	case .BuiltinProc_DIRECTIVE:
		assert(ce.proc_.kind == checker.Ast_BasicDirective)
		name := ce.proc_.BasicDirective.name.string
		switch name {
		case "location":
			procedure := ""
			if p.entity != nil {
				procedure = p.entity.token.string
			}
			pos := checker.ast_token(ce.proc_).pos
			if len(args) > 0 {
				ident := checker.unselector_expr(args[0])
				assert(ident.kind == checker.Ast_Ident)
				e := checker.entity_of_node(ident)
				assert(e != nil)
				parent := sync.atomic_load_explicit(&e.parent_proc_decl, .Relaxed)
				procedure = ""
				if parent != nil {
					if parent_entity := sync.atomic_load_explicit(
						&parent.entity,
						.Relaxed,
					); parent_entity != nil {
						procedure = parent_entity.token.string
					}
				}
				pos = e.token.pos
			}
			return lb_emit_source_code_location_as_global(p, procedure, pos)
		case "load_directory":
			m := p.module
			cache := checker.map_must_get(&m.info.load_directory_map, expr)^
			elem := checker.t_load_directory_file
			stride := int(checker.type_size_of(elem))
			name_offset := int(checker.type_offset_of(elem, 0))
			data_offset := int(checker.type_offset_of(elem, 1))
			array_type := checker.alloc_type_array(elem, i64(len(cache.files)))
			backing := lb_data_image(m, array_type)
			for file, i in cache.files {
				offset := i * stride
				file_name := checker.filename_without_directory(file.path)
				lb_data_write_string(
					m,
					&backing,
					offset + name_offset,
					transmute([]u8)file_name,
					checker.t_u8,
					false,
				)
				lb_data_write_string(
					m,
					&backing,
					offset + data_offset,
					transmute([]u8)file.data,
					checker.t_u8,
					false,
				)
			}
			array := lb_data_declare_image(m, array_type, backing)

			image := lb_data_image(m, tv.type)
			lb_data_write_reloc(&image, 0, array)
			lb_data_write_bits(&image, 8, 8, u128(len(cache.files)))
			return lb_materialize_static_value(p, lb_static_value(m, tv.type, image))
		}
		fmt.panicf("UNKNOWN DIRECTIVE: %s", name)

	case .BuiltinProc_type_info_of:
		arg := args[0]
		tav := checker.type_and_value_of_expr(arg)
		if tav.mode == checker.Addressing_Type {
			return lb_type_info(p, checker.default_type(tav.type))
		}
		assert(checker.is_type_typeid(tav.type))
		value := lb_build_expr(p, arg)
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_runtime_call(p, "__type_info_of", {value})

	case .BuiltinProc_typeid_of:
		tav := checker.type_and_value_of_expr(args[0])
		assert(tav.mode == checker.Addressing_Type)
		return lb_const_int(
			p,
			tv.type,
			transmute(i64)lb_typeid(checker.default_type(tav.type)),
		)

	case .BuiltinProc_len, .BuiltinProc_cap:
		return lb_build_builtin_len_cap(p, args[0], id)

	case .BuiltinProc_swizzle:
		if checker.is_type_simd_vector(tv.type) {
			return lb_build_builtin_simd_swizzle(p, args, tv.type)
		}
		swizzle_tv := tv
		addr := lb_build_array_swizzle_addr(p, ce, &swizzle_tv)
		if lb_builtin_path_ended(p) do return {}
		return lb_addr_load(p, addr)

	case .BuiltinProc_complex, .BuiltinProc_quaternion:
		return lb_build_builtin_complex(p, expr, tv.type, id)

	case .BuiltinProc_real,
	     .BuiltinProc_imag,
	     .BuiltinProc_jmag,
	     .BuiltinProc_kmag:
		val := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		index: i32
		if checker.is_type_complex(val.type) {
			assert(id == .BuiltinProc_real || id == .BuiltinProc_imag)
			index = 1 if id == .BuiltinProc_imag else 0
		} else {
			assert(checker.is_type_quaternion(val.type))
			// @QuaternionLayout
			#partial switch id {
			case .BuiltinProc_real:
				index = 3
			case .BuiltinProc_imag:
				index = 0
			case .BuiltinProc_jmag:
				index = 1
			case .BuiltinProc_kmag:
				index = 2
			}
		}
		return lb_emit_conv(p, lb_emit_struct_ev(p, val, index), tv.type)

	case .BuiltinProc_conj, .BuiltinProc_expand_values:
		val := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		if id == .BuiltinProc_conj {
			return lb_emit_conjugate(p, val, tv.type)
		}
		return lb_expand_values(p, val, tv.type)

	case .BuiltinProc_compress_values:
		return lb_build_builtin_compress_values(p, args, tv.type)

	case .BuiltinProc_min, .BuiltinProc_max, .BuiltinProc_clamp:
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		if id == .BuiltinProc_clamp {
			minimum := lb_build_expr(p, args[1])
			if lb_builtin_path_ended(p) do return {}
			maximum := lb_build_expr(p, args[2])
			if lb_builtin_path_ended(p) do return {}
			return lb_emit_clamp(p, tv.type, x, minimum, maximum)
		}
		combine := lb_emit_min if id == .BuiltinProc_min else lb_emit_max
		for arg in args[1:] {
			y := lb_build_expr(p, arg)
			if lb_builtin_path_ended(p) do return {}
			x = combine(p, tv.type, x, y)
		}
		return x

	case .BuiltinProc_abs:
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		return lb_build_builtin_abs(p, x)

	case .BuiltinProc_soa_zip:
		return lb_soa_zip(p, ce, tv)
	case .BuiltinProc_soa_unzip:
		return lb_soa_unzip(p, ce, tv)

	case .BuiltinProc_transpose, .BuiltinProc_matrix_flatten:
		m := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		if id == .BuiltinProc_transpose {
			return lb_emit_matrix_transpose(p, m, tv.type)
		}
		return lb_emit_matrix_flatten(p, m, tv.type)
	case .BuiltinProc_outer_product, .BuiltinProc_hadamard_product:
		a := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		b := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		if id == .BuiltinProc_outer_product {
			return lb_emit_outer_product(p, a, b, tv.type)
		}
		if checker.is_type_array(tv.type) {
			return lb_emit_arith(p, checker.Token_Mul, a, b, tv.type)
		}
		assert(checker.is_type_matrix(tv.type))
		return lb_emit_arith_matrix(p, checker.Token_Mul, a, b, tv.type, true)

	case .BuiltinProc_unreachable, .BuiltinProc_trap, .BuiltinProc_debug_trap:
		lb_emit_trap(p)
		return {}

	case .BuiltinProc_raw_data:
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		t := checker.base_type(x.type)
		#partial switch t.kind {
		case .Type_Slice:
			x = lb_slice_elem(p, x)
		case .Type_DynamicArray:
			x = lb_dynamic_array_elem(p, x)
		case .Type_Basic:
			#partial switch t.Basic.kind {
			case .Basic_string, .Basic_string16:
				x = lb_string_elem(p, x)
			case .Basic_cstring, .Basic_cstring16:
			case:
				panic("invalid type for raw_data")
			}
		case .Type_Pointer, .Type_MultiPointer:
		case:
			panic("invalid type for raw_data")
		}
		return lb_emit_conv(p, x, tv.type)

	case .BuiltinProc_type_soa_field_sizes:
		table := lb_gen_soa_field_sizes_ptr(
			p.module,
			checker.type_of_expr(args[0]),
		)
		table.type = tv.type
		return table
	case .BuiltinProc_soa_copy_from_slice:
		lb_build_builtin_soa_copy_from_slice(p, args)
		return {}

	case .BuiltinProc_cpu_relax:
		return {}

	case .BuiltinProc_count_trailing_zeros,
	     .BuiltinProc_count_leading_zeros,
	     .BuiltinProc_count_trailing_ones,
	     .BuiltinProc_count_leading_ones,
	     .BuiltinProc_count_ones,
	     .BuiltinProc_count_zeros,
	     .BuiltinProc_reverse_bits,
	     .BuiltinProc_byte_swap:
		if checker.is_type_simd_vector(tv.type) {
			return lb_unsupported_builtin(p, expr, tv.type, id, .SIMD)
		}
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		#partial switch id {
		case .BuiltinProc_count_trailing_zeros:
			return lb_emit_count_trailing_zeros(p, x, tv.type)
		case .BuiltinProc_count_leading_zeros:
			return lb_emit_count_leading_zeros(p, x, tv.type)
		case .BuiltinProc_count_trailing_ones:
			return lb_emit_count_trailing_ones(p, x, tv.type)
		case .BuiltinProc_count_leading_ones:
			return lb_emit_count_leading_ones(p, x, tv.type)
		case .BuiltinProc_count_ones:
			return lb_emit_count_ones(p, x, tv.type)
		case .BuiltinProc_count_zeros:
			return lb_emit_count_zeros(p, x, tv.type)
		case .BuiltinProc_reverse_bits:
			return lb_emit_reverse_bits(p, x, tv.type)
		case .BuiltinProc_byte_swap:
			return lb_emit_byte_swap(p, lb_emit_conv(p, x, tv.type), tv.type)
		}

	case .BuiltinProc_overflow_add,
	     .BuiltinProc_overflow_sub,
	     .BuiltinProc_overflow_mul,
	     .BuiltinProc_saturating_add,
	     .BuiltinProc_saturating_sub:
		return lb_build_builtin_overflow(p, args, tv.type, id)

	case .BuiltinProc_sqrt, .BuiltinProc_fused_mul_add:
		if checker.is_type_simd_vector(tv.type) {
			return lb_unsupported_builtin(p, expr, tv.type, id, .SIMD)
		}
		return lb_build_builtin_math(p, args, tv.type, id)

	case .BuiltinProc_mem_copy, .BuiltinProc_mem_copy_non_overlapping:
		dst := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		src := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		len := lb_build_expr(p, args[2])
		if lb_builtin_path_ended(p) do return {}
		overlapping := id == .BuiltinProc_mem_copy
		if lb_can_inline_small_mem_copy(p, len) {
			lb_mem_copy_small_inline(p, dst, src, len, overlapping)
		} else if overlapping {
			lb_mem_copy_overlapping(p, dst, src, len)
		} else {
			lb_mem_copy_non_overlapping(p, dst, src, len)
		}
		return {}
	case .BuiltinProc_mem_zero:
		ptr := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		len := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		ptr = lb_emit_conv(p, ptr, checker.t_rawptr)
		len = lb_emit_conv(p, len, checker.t_int)
		lb_mem_zero_ptr_internal(
			p,
			lbAddr{node = ptr.node, type = checker.t_u8},
			len,
			1,
			false,
		)
		return {}

	case .BuiltinProc_ptr_offset:
		ptr := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		index := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_ptr_offset(p, ptr, lb_emit_conv(p, index, checker.t_int))
	case .BuiltinProc_ptr_sub:
		elem := checker.type_deref(checker.type_of_expr(args[0]), true)
		assert(
			checker.are_types_identical(
				elem,
				checker.type_deref(checker.type_of_expr(args[1]), true),
			),
		)
		ptr0 := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		ptr1 := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		ptr0 = lb_emit_conv(
			p,
			lb_emit_conv(p, ptr0, checker.t_uintptr),
			checker.t_int,
		)
		ptr1 = lb_emit_conv(
			p,
			lb_emit_conv(p, ptr1, checker.t_uintptr),
			checker.t_int,
		)
		diff := lb_emit_arith(p, checker.Token_Sub, ptr0, ptr1, checker.t_int)
		size := lb_const_int(p, checker.t_int, checker.type_size_of(elem))
		return lb_emit_arith(p, checker.Token_Quo, diff, size, checker.t_int)

	case .BuiltinProc_unaligned_load, .BuiltinProc_unaligned_store:
		return lb_build_builtin_unaligned(p, expr, id)

	case .BuiltinProc_atomic_thread_fence,
	     .BuiltinProc_atomic_signal_fence,
	     .BuiltinProc_atomic_load,
	     .BuiltinProc_atomic_load_explicit,
	     .BuiltinProc_atomic_store,
	     .BuiltinProc_atomic_store_explicit,
	     .BuiltinProc_atomic_add,
	     .BuiltinProc_atomic_add_explicit,
	     .BuiltinProc_atomic_sub,
	     .BuiltinProc_atomic_sub_explicit,
	     .BuiltinProc_atomic_and,
	     .BuiltinProc_atomic_and_explicit,
	     .BuiltinProc_atomic_nand,
	     .BuiltinProc_atomic_nand_explicit,
	     .BuiltinProc_atomic_or,
	     .BuiltinProc_atomic_or_explicit,
	     .BuiltinProc_atomic_xor,
	     .BuiltinProc_atomic_xor_explicit,
	     .BuiltinProc_atomic_exchange,
	     .BuiltinProc_atomic_exchange_explicit,
	     .BuiltinProc_atomic_compare_exchange_strong,
	     .BuiltinProc_atomic_compare_exchange_strong_explicit,
	     .BuiltinProc_atomic_compare_exchange_weak,
	     .BuiltinProc_atomic_compare_exchange_weak_explicit:
		return lb_build_builtin_atomic(p, expr, tv.type, id)

	case .BuiltinProc_type_equal_proc:
		symbol := lb_equal_proc_for_type(p.module, checker.type_of_expr(args[0]))
		return lb_emit_symbol_value(p, symbol)
	case .BuiltinProc_type_hasher_proc:
		symbol := lb_hasher_proc_for_type(p.module, checker.type_of_expr(args[0]))
		return lb_emit_symbol_value(p, symbol)
	case .BuiltinProc_type_map_info:
		symbol := lb_gen_map_info_ptr(p.module, checker.type_of_expr(args[0]))
		return lb_emit_symbol_value(p, symbol)
	case .BuiltinProc_type_map_cell_info:
		return lb_gen_map_cell_info_ptr(p.module, checker.type_of_expr(args[0]))

	case .BuiltinProc_fixed_point_mul,
	     .BuiltinProc_fixed_point_div,
	     .BuiltinProc_fixed_point_mul_sat,
	     .BuiltinProc_fixed_point_div_sat:
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		y := lb_build_expr(p, args[1])
		if lb_builtin_path_ended(p) do return {}
		platform_type := checker.integer_endian_type_to_platform_type(tv.type)
		x = lb_emit_conv(p, x, platform_type)
		y = lb_emit_conv(p, y, platform_type)
		amount := checker.exact_value_to_i64(
			checker.type_and_value_of_expr(args[2]).value,
		)
		scale := lb_const_int(p, checker.t_i32, amount)
		is_sat :=
			id == .BuiltinProc_fixed_point_mul_sat ||
			id == .BuiltinProc_fixed_point_div_sat
		res: lbValue
		if id == .BuiltinProc_fixed_point_div ||
		   id == .BuiltinProc_fixed_point_div_sat {
			res = lb_integer_division_fixed_point_intrinsics(
				p,
				x,
				y,
				scale,
				platform_type,
				is_sat,
			)
		} else {
			res = lb_fixed_point_wide(
				p,
				x,
				y,
				scale,
				!checker.is_type_unsigned(platform_type),
				is_sat,
				false,
			)
		}
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_conv(p, res, tv.type)

	case .BuiltinProc_expect, .BuiltinProc_likely, .BuiltinProc_unlikely:
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		return lb_emit_conv(p, x, checker.default_type(tv.type))
	case .BuiltinProc_prefetch_read_instruction,
	     .BuiltinProc_prefetch_read_data,
	     .BuiltinProc_prefetch_write_instruction,
	     .BuiltinProc_prefetch_write_data:
		lb_build_expr(p, args[0])
		return {}

	case .BuiltinProc___entry_point:
		if e := p.module.info.entry_point; e != nil {
			entry_point := lb_emit_symbol_value(
				p,
				lb_find_symbol_from_entity(p.module, e),
			)
			lb_emit_call_value(p, entry_point, {})
		}
		return {}

	case .BuiltinProc_syscall:
		if checker.build_context.metrics.os != checker.TargetOs_linux ||
		   checker.build_context.metrics.arch != checker.TargetArch_amd64 {
			return lb_unsupported_builtin(p, expr, tv.type, id, .Syscall)
		}
		return lb_build_builtin_syscall(p, args)
	case .BuiltinProc_syscall_bsd:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Syscall)

	case .BuiltinProc_objc_send,
	     .BuiltinProc_objc_find_selector,
	     .BuiltinProc_objc_find_class,
	     .BuiltinProc_objc_register_selector,
	     .BuiltinProc_objc_register_class,
	     .BuiltinProc_objc_ivar_get,
	     .BuiltinProc_objc_block,
	     .BuiltinProc_objc_super:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Objective_C)
	case .BuiltinProc_c_va_start,
	     .BuiltinProc_c_va_end,
	     .BuiltinProc_c_va_copy,
	     .BuiltinProc_c_va_arg:
		return lb_unsupported_builtin(p, expr, tv.type, id, .C_Varargs)
	case .BuiltinProc_constant_utf16_cstring:
		arg := checker.type_and_value_of_expr(args[0]).value
		assert(arg.kind == .ExactValue_String)
		text := checker.string_to_string16(
			checker.temporary_allocator(),
			arg.value_string,
		)
		value := lb_emit_const_value(
			p,
			checker.t_cstring16,
			checker.exact_value_string16(text),
		)
		value.type = tv.type
		return value
	case .BuiltinProc_wasm_memory_grow,
	     .BuiltinProc_wasm_memory_size,
	     .BuiltinProc_wasm_memory_atomic_wait32,
	     .BuiltinProc_wasm_memory_atomic_notify32:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Wasm_Intrinsic)
	case .BuiltinProc_volatile_load, .BuiltinProc_volatile_store:
		return lb_build_builtin_volatile(p, expr, tv.type, id)
	case .BuiltinProc_mem_zero_volatile:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Volatile)
	case .BuiltinProc_non_temporal_load, .BuiltinProc_non_temporal_store:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Non_Temporal)
	case .BuiltinProc_alloca:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Alloca)
	case .BuiltinProc_return_address, .BuiltinProc_address_of_return_address:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Return_Address)
	case .BuiltinProc_frame_address:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Frame_Address)
	case .BuiltinProc_stack_pointer:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Stack_Address)
	case .BuiltinProc_x86_cpuid, .BuiltinProc_x86_xgetbv:
		return lb_build_builtin_x86_query(p, args, tv.type, id)
	case .BuiltinProc_read_cycle_counter,
	     .BuiltinProc_read_cycle_counter_frequency:
		return lb_unsupported_builtin(p, expr, tv.type, id, .Inline_Asm)
	case .BuiltinProc_valgrind_client_request:
		// Valgrind integration is unsupported: outside valgrind the client
		// request sequence is a no-op that leaves the default in RDX.
		x := lb_build_expr(p, args[0])
		if lb_builtin_path_ended(p) do return {}
		for arg in args[1:] {
			lb_build_expr(p, arg)
			if lb_builtin_path_ended(p) do return {}
		}
		return lb_emit_conv(p, x, checker.t_uintptr)
	}

	return lb_unsupported_builtin(p, expr, tv.type, id, .Builtin)
}

// 5554–5644
lb_handle_param_value :: proc(
	p: ^lbProcedure,
	parameter_type: ^Type,
	param_value: checker.ParameterValue,
	procedure_type: ^checker.TypeProc,
	call_expression: ^checker.Ast,
) -> lbValue {
	#partial switch param_value.kind {
	case .ParameterValue_Constant:
		if param_value.proc_entity != nil && checker.is_type_proc(parameter_type) {
			symbol := lb_find_symbol_from_entity(p.module, param_value.proc_entity)
			if symbol.type != nil {
				v := lb_emit_symbol_value(p, symbol)
				return lb_emit_conv(p, v, parameter_type)
			}
		}
		if checker.is_type_constant_type(parameter_type) {
			res := lb_emit_const_value(p, parameter_type, param_value.value)
			return res
		} else {
			ev := param_value.value
			arg: lbValue
			type := checker.type_of_expr(param_value.original_ast_expr)
			if type != nil {
				arg = lb_emit_const_value(p, type, ev)
			} else {
				arg = lb_emit_const_value(p, parameter_type, param_value.value)
			}
			return lb_emit_conv(p, arg, parameter_type)
		}

	case .ParameterValue_Nil:
		return lb_emit_const_nil(p, parameter_type)
	case .ParameterValue_Location:
		proc_name: string
		if p.entity != nil {
			proc_name = p.entity.token.string
		}

		if call_expression.kind != checker.Ast_CallExpr {
			fmt.panicf(
				"expected '%s' got '%s'",
				checker.ast_strings[checker.Ast_CallExpr],
				checker.ast_strings[call_expression.kind],
			)
		}
		ce := &call_expression.CallExpr
		pos := checker.ast_token(ce.proc_).pos

		return lb_emit_source_code_location_as_global(p, proc_name, pos)
	case .ParameterValue_Expression:
		orig := param_value.original_ast_expr
		if orig.kind == checker.Ast_BasicDirective {
			expr := checker.expr_to_string_exact(
				call_expression,
				checker.permanent_allocator(),
			)
			return lb_emit_const_value(
				p,
				checker.t_string,
				checker.exact_value_string(checker.make_string_c(expr)),
			)
		}

		param_idx := -1
		param_str: string
		{
			call := checker.unparen_expr(orig)
			assert(call.kind == checker.Ast_CallExpr)
			ce := &call.CallExpr
			assert(ce.proc_.kind == checker.Ast_BasicDirective)
			assert(len(ce.args) == 1)
			target := ce.args[0]
			assert(target.kind == checker.Ast_Ident)
			target_str := target.Ident.token.string

			param_idx = checker.lookup_procedure_parameter(
				procedure_type,
				target_str,
			)
			param_str = target_str
		}
		assert(param_idx >= 0)

		target_expr: ^checker.Ast
		if call_expression.kind != checker.Ast_CallExpr {
			fmt.panicf(
				"expected '%s' got '%s'",
				checker.ast_strings[checker.Ast_CallExpr],
				checker.ast_strings[call_expression.kind],
			)
		}
		ce := &call_expression.CallExpr

		if len(ce.split_args.positional) > param_idx {
			target_expr = ce.split_args.positional[param_idx]
		}

		for arg in ce.split_args.named {
			if arg.kind != checker.Ast_FieldValue {
				fmt.panicf(
					"expected '%s' got '%s'",
					checker.ast_strings[checker.Ast_FieldValue],
					checker.ast_strings[arg.kind],
				)
			}
			fv := &arg.FieldValue
			assert(fv.field.kind == checker.Ast_Ident)
			name := fv.field.Ident.token.string
			if name == param_str {
				target_expr = fv.value
				break
			}
		}

		expr := checker.expr_to_string_exact(
			target_expr,
			checker.permanent_allocator(),
		)
		return lb_emit_const_value(
			p,
			checker.t_string,
			checker.exact_value_string(checker.make_string_c(expr)),
		)

	case .ParameterValue_Value:
		return lb_snapshot_value(p, lb_build_expr(p, param_value.ast_value))
	}
	return lb_emit_const_nil(p, parameter_type)
}

// 5649–5661
lb_build_call_expr :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	sret_dst: ^lbValue = nil,
) -> lbValue {
	expr := checker.unparen_expr(expr)
	if expr.kind != checker.Ast_CallExpr {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_CallExpr],
			checker.ast_strings[expr.kind],
		)
	}
	ce := &expr.CallExpr

	res := lb_build_call_expr_internal(p, expr, sret_dst)

	if p.current != nil && !p.current.terminated && ce.optional_ok_one {
		assert(checker.is_type_tuple(res.type))
		assert(len(res.type.Tuple.variables) == 2)
		return lb_emit_struct_ev(p, res, 0)
	}
	return res
}

// 5663–5680
lb_add_values_to_array :: proc(
	p: ^lbProcedure,
	args: ^[dynamic]lbValue,
	value: lbValue,
	c_vararg_type: ^Type = nil,
) {
	if checker.is_type_tuple(value.type) {
		for _, i in value.type.Tuple.variables {
			sub_value := lb_emit_struct_ev(p, value, i32(i))
			if c_vararg_type != nil {
				append(
					args,
					lb_snapshot_value(p, lb_emit_c_vararg(p, sub_value, c_vararg_type)),
				)
			} else {
				append(args, lb_snapshot_value(p, sub_value))
			}
		}
	} else {
		if c_vararg_type != nil {
			append(
				args,
				lb_snapshot_value(p, lb_emit_c_vararg(p, value, c_vararg_type)),
			)
		} else {
			append(args, lb_snapshot_value(p, value))
		}
	}
}

// 5682–5753
lb_build_variadic_slice :: proc(
	p: ^lbProcedure,
	slice_type: ^Type,
	var_args: []lbValue,
) -> lbValue {
	assert(checker.is_type_slice(slice_type))
	if len(var_args) == 0 {
		return lb_emit_const_nil(p, slice_type)
	}

	elem_type := slice_type.Slice.elem
	slice: lbAddr

	for vr in p.variadic_reuses {
		if checker.are_types_identical(vr.slice_type, slice_type) {
			slice = vr.slice_addr
			break
		}
	}

	d := checker.decl_info_of_entity(p.entity)
	if d != nil && slice.node == 0 {
		for vr in d.proc_.variadic_reuses {
			if checker.are_types_identical(vr.slice_type, slice_type) {
				// NOTE(bill): No point wasting even more memory, just reuse this stack variable too
				if len(p.variadic_reuses) > 0 {
					slice = p.variadic_reuses[0].slice_addr
				} else {
					slice = lb_add_local_generated(p, slice_type, true)
				}
				// NOTE(bill): Change the underlying type to match the specific type
				slice.type = slice_type
				p.variadic_reuses.allocator = p.allocator
				append(&p.variadic_reuses, lbVariadicReuseSlices{slice_type, slice})
				break
			}
		}
	}

	array_type := checker.alloc_type_array(elem_type, i64(len(var_args)))
	base_array := p.variadic_reuse_base_array_ptr
	if base_array.node == 0 {
		if d != nil {
			max_bytes := d.proc_.variadic_reuse_max_bytes
			max_align := max(d.proc_.variadic_reuse_max_align, 16)
			type := checker.alloc_type_array(checker.t_u8, max_bytes)
			p.variadic_reuse_base_array_ptr = lb_add_local_generated_temp(
				p,
				type,
				max_align,
			)
			lb_mem_zero_ptr(p, p.variadic_reuse_base_array_ptr, type, u32(max_align))
			base_array = p.variadic_reuse_base_array_ptr
		} else {
			base_array = lb_add_local_generated(p, array_type, true)
		}
	}

	if slice.node == 0 {
		slice = lb_add_local_generated(p, slice_type, true)
	}

	assert(base_array.node != 0)
	assert(slice.node != 0)

	base_array_ptr := lb_emit_conv(
		p,
		lb_addr_get_ptr(p, base_array),
		checker.alloc_type_pointer(array_type),
	)

	for var_arg, i in var_args {
		addr := lb_emit_array_epi(p, base_array_ptr, i)
		var_arg := lb_emit_conv(p, var_arg, elem_type)
		lb_emit_store(p, {node = addr.node, type = elem_type}, var_arg)
	}

	// A later argument can pack another variadic slice before this call consumes its backing.
	if base_array.node == p.variadic_reuse_base_array_ptr.node {
		backing := lb_snapshot_value(p, lb_emit_load_ptr(p, base_array_ptr))
		assert(backing.is_address)
		base_array_ptr.node = backing.node
	}

	base_elem := lb_emit_array_epi(p, base_array_ptr, 0)
	len := lb_const_int(p, checker.t_int, i64(len(var_args)))
	lb_fill_slice(p, slice, base_elem, len)

	return lb_snapshot_value(p, lb_addr_load(p, slice))
}

// 5755–6086; forward declaration (default) at 5647.
lb_add_c_vararg_call_arg :: proc(
	p: ^lbProcedure,
	args: ^[dynamic]lbValue,
	arg: lbValue,
	elem_type: ^Type,
) {
	arg, c_vararg_type := arg, elem_type
	if checker.is_type_any(elem_type) {
		if checker.is_type_untyped_nil(arg.type) {
			arg = lb_emit_const_nil(p, checker.t_rawptr)
		}
		c_vararg_type = arg.type
	}
	lb_add_values_to_array(p, args, lb_snapshot_value(p, arg), c_vararg_type)
}

lb_build_call_expr_internal :: proc(
	p: ^lbProcedure,
	expr: ^checker.Ast,
	sret_dst: ^lbValue = nil,
) -> lbValue {
	tv := checker.type_and_value_of_expr(expr)

	assert(expr.kind == checker.Ast_CallExpr)
	ce := &expr.CallExpr

	proc_tv := checker.type_and_value_of_expr(ce.proc_)
	proc_mode := proc_tv.mode
	if proc_mode == checker.Addressing_Type {
		assert(len(ce.args) == 1)
		x := lb_build_expr(p, ce.args[0])
		if p.current == nil || p.current.terminated do return {}
		y := lb_emit_conv(p, x, tv.type)
		y.type = tv.type
		return y
	}

	proc_expr := checker.unparen_expr(ce.proc_)
	proc_entity := checker.entity_of_node(proc_expr)

	// NOTE(bill): -internal-by-value: an `any` boxed while building a call's arguments is tied to that call.
	// A builtin such as `append` may keep an `any` it is given: what it boxes is tied to no call.
	if checker.build_context.internal_by_value {
		call: i32
		if proc_mode != checker.Addressing_Builtin {
			p.call_count += 1
			call = p.call_count
		}
		append(&p.call_stack, call)
	}
	defer if checker.build_context.internal_by_value {
		pop(&p.call_stack)
	}

	if proc_mode == checker.Addressing_Builtin {
		id := checker.BuiltinProc_Invalid
		if proc_entity != nil {
			id = checker.BuiltinProcId(proc_entity.Builtin.id)
		} else {
			id = checker.BuiltinProc_DIRECTIVE
		}
		return lb_build_builtin_proc(p, expr, tv, id)
	}

	is_objc_call :=
		proc_entity != nil &&
		proc_entity.kind == checker.Entity_Procedure &&
		proc_entity.Procedure.is_objc_impl_or_import

	// NOTE(bill): Regular call
	value: lbValue
	asm_template: ^checker.Entity

	if proc_entity != nil {
		if (sync.atomic_load(&proc_entity.flags) & checker.EntityFlag_Disabled) != 0 {
			assert(tv.type == nil)
			return {}
		}
	}

	if proc_expr.tav.mode == checker.Addressing_Constant {
		v := checker.AstTypeAndValue_value(&proc_expr.tav)^
		#partial switch v.kind {
		case checker.ExactValue_Integer:
			u := checker.big_int_to_u64(&v.value_integer)
			x := lb_const_int(p, checker.t_uintptr, transmute(i64)u)
			x = lb_emit_conv(p, x, checker.t_rawptr)
			value = lb_emit_conv(p, x, proc_expr.tav.type)
		case checker.ExactValue_Pointer:
			u := u64(v.value_pointer)
			x := lb_const_int(p, checker.t_uintptr, transmute(i64)u)
			x = lb_emit_conv(p, x, checker.t_rawptr)
			value = lb_emit_conv(p, x, proc_expr.tav.type)
		}
	}
	proc_value_type: ^Type

	if is_objc_call {
		value.type = proc_tv.type
		proc_value_type = value.type
	} else if value.node == 0 {
		found := checker.entity_of_node(proc_expr)
		if found != nil && found.kind == checker.Entity_AsmTemplate {
			asm_template = found
			proc_value_type = asm_template.type
		} else {
			value = lb_build_expr(p, proc_expr)
			if p.current == nil || p.current.terminated do return {}
			proc_value_type = value.type
		}
	}

	callee_type := proc_expr.tav.type
	if value.node != 0 &&
	   callee_type != nil &&
	   callee_type != value.type &&
	   checker.is_type_proc(callee_type) &&
	   (checker.base_type(callee_type).Proc.is_poly_specialized ||
			   checker.are_types_identical(callee_type, value.type)) {
		// NOTE(bill): identical proc types may differ in parameter names which named arguments use
		value.type = callee_type
		proc_value_type = callee_type
	}

	assert(value.node != 0 || is_objc_call || asm_template != nil)
	proc_type_ := checker.base_type(proc_value_type)
	assert(proc_type_.kind == checker.Type_Proc)
	pt := &proc_type_.Proc

	assert(ce.split_args != nil)

	args := make(
		[dynamic]lbValue,
		0,
		int(pt.param_count),
		checker.permanent_allocator(),
	)

	vari_expand := ce.ellipsis.pos.line != 0
	is_c_vararg := pt.c_vararg
	has_tuple_positional_arg := false
	if pt.variadic && !is_c_vararg && !vari_expand {
		for arg in ce.split_args.positional {
			tav := checker.type_and_value_of_expr(arg)
			if checker.is_type_tuple(tav.type) {
				has_tuple_positional_arg = true
				break
			}
		}
	}

	if has_tuple_positional_arg {
		flat_args := make([dynamic]lbValue, checker.heap_allocator())
		defer delete(flat_args)

		for arg_expr, i in ce.split_args.positional {
			e := pt.params.Tuple.variables[min(i, int(pt.variadic_index))]
			if e.kind == checker.Entity_TypeName {
				append(&flat_args, lb_emit_const_nil(p, e.type))
			} else if e.kind == checker.Entity_Constant {
				append(&flat_args, lb_emit_const_value(p, e.type, e.Constant.value))
			} else {
				assert(e.kind == checker.Entity_Variable)
				arg := lb_build_expr(p, arg_expr)
				if p.current == nil || p.current.terminated do return {}
				lb_add_values_to_array(p, &flat_args, lb_snapshot_value(p, arg))
			}
		}

		fixed_count := int(pt.variadic_index)
		supplied_fixed_count := min(fixed_count, len(flat_args))
		for i in 0 ..< supplied_fixed_count {
			append(&args, flat_args[i])
		}
		resize(&args, fixed_count)

		slice_type := pt.params.Tuple.variables[pt.variadic_index].type
		var_args := flat_args[supplied_fixed_count:]
		variadic_args := lb_build_variadic_slice(p, slice_type, var_args)
		if p.current == nil || p.current.terminated do return {}
		append(&args, lb_snapshot_value(p, variadic_args))
	} else {
		for arg_expr, i in ce.split_args.positional {
			e := pt.params.Tuple.variables[i]
			if e.kind == checker.Entity_TypeName {
				append(&args, lb_emit_const_nil(p, e.type))
				continue
			} else if e.kind == checker.Entity_Constant {
				append(&args, lb_emit_const_value(p, e.type, e.Constant.value))
				continue
			}

			assert(e.kind == checker.Entity_Variable)

			if pt.variadic && int(pt.variadic_index) == i {
				variadic_args := lb_emit_const_nil(p, e.type)
				variadic := ce.split_args.positional[pt.variadic_index:]
				if len(variadic) != 0 {
					// variadic call argument generation
					slice_type := e.type
					assert(slice_type.kind == checker.Type_Slice)

					if is_c_vararg {
						assert(!vari_expand)

						elem_type := slice_type.Slice.elem

						for var_arg in variadic {
							arg := lb_build_expr(p, var_arg)
							if p.current == nil || p.current.terminated do return {}
							lb_add_c_vararg_call_arg(p, &args, arg, elem_type)
							if p.current == nil || p.current.terminated do return {}
						}
						break
					} else if vari_expand {
						assert(len(variadic) == 1)
						variadic_args = lb_build_expr(p, variadic[0])
						if p.current == nil || p.current.terminated do return {}
						variadic_args = lb_emit_conv(p, variadic_args, slice_type)
					} else {
						var_args := make(
							[dynamic]lbValue,
							0,
							len(variadic),
							checker.heap_allocator(),
						)
						defer delete(var_args)
						for var_arg in variadic {
							v := lb_build_expr(p, var_arg)
							if p.current == nil || p.current.terminated do return {}
							lb_add_values_to_array(p, &var_args, lb_snapshot_value(p, v))
						}
						variadic_args = lb_build_variadic_slice(p, slice_type, var_args[:])
					}
					if p.current == nil || p.current.terminated do return {}
				}
				append(&args, lb_snapshot_value(p, variadic_args))

				break
			} else {
				value := lb_build_expr(p, arg_expr)
				if p.current == nil || p.current.terminated do return {}
				lb_add_values_to_array(p, &args, lb_snapshot_value(p, value))
			}
		}
	}

	if !is_c_vararg {
		resize(&args, int(pt.param_count))
	}

	for arg in ce.split_args.named {
		assert(arg.kind == checker.Ast_FieldValue)
		fv := &arg.FieldValue
		assert(fv.field.kind == checker.Ast_Ident)
		name := fv.field.Ident.token.string
		param_index := checker.lookup_procedure_parameter(pt, name)
		assert(param_index >= 0)

		e := pt.params.Tuple.variables[param_index]
		if e.kind == checker.Entity_TypeName {
			value := lb_emit_const_nil(p, e.type)
			args[param_index] = value
		} else if is_c_vararg &&
		   pt.variadic &&
		   int(pt.variadic_index) == param_index {
			assert(param_index == int(pt.param_count) - 1)
			slice_type := e.type
			assert(slice_type.kind == checker.Type_Slice)
			elem_type := slice_type.Slice.elem

			if fv.value.kind == checker.Ast_CompoundLit {
				literal := &fv.value.CompoundLit
				for var_arg in literal.elems {
					arg := lb_build_expr(p, var_arg)
					if p.current == nil || p.current.terminated do return {}
					lb_add_c_vararg_call_arg(p, &args, arg, elem_type)
					if p.current == nil || p.current.terminated do return {}
				}
			} else {
				value := lb_build_expr(p, fv.value)
				if p.current == nil || p.current.terminated do return {}
				assert(!checker.is_type_tuple(value.type))
				lb_add_values_to_array(
					p,
					&args,
					lb_snapshot_value(p, value),
					value.type,
				)
				if p.current == nil || p.current.terminated do return {}
			}
		} else {
			value := lb_build_expr(p, fv.value)
			if p.current == nil || p.current.terminated do return {}
			assert(!checker.is_type_tuple(value.type))
			args[param_index] = lb_snapshot_value(p, value)
		}
	}

	if pt.params != nil {
		min_count := len(pt.params.Tuple.variables)
		if is_c_vararg {
			min_count -= 1
		}
		assert(len(args) >= min_count)
		for e, arg_index in pt.params.Tuple.variables {
			if pt.variadic && arg_index == int(pt.variadic_index) {
				if !is_c_vararg && args[arg_index].node == 0 {
					args[arg_index] = lb_emit_const_nil(p, e.type)
				}
				continue
			}

			arg := args[arg_index]
			if arg.node == 0 && arg.type == nil {
				#partial switch e.kind {
				case checker.Entity_TypeName:
					args[arg_index] = lb_emit_const_nil(p, e.type)
				case checker.Entity_Variable:
					value := lb_handle_param_value(
						p,
						e.type,
						e.Variable.param_value,
						pt,
						expr,
					)
					if p.current == nil || p.current.terminated do return {}
					args[arg_index] = lb_snapshot_value(p, value)

				case checker.Entity_Constant:
					args[arg_index] = lb_emit_const_value(p, e.type, e.Constant.value)
				case:
					fmt.panicf(
						"Unknown entity kind %s\n",
						checker.entity_strings[e.kind],
					)
				}
			} else {
				args[arg_index] = lb_emit_conv(p, arg, e.type)
				if p.current == nil || p.current.terminated do return {}
			}
		}
	}

	final_count := is_c_vararg ? len(args) : int(pt.param_count)
	call_args := args[:final_count]

	if is_objc_call {
		return lb_emit_unsupported_value(
			p,
			.Objective_C,
			checker.ast_token(expr).pos,
			tv.type,
		)
	}

	inlining := ce.inlining
	tailing := ce.tailing

	if tailing == checker.ProcTailing_none &&
	   proc_entity != nil &&
	   proc_entity.kind == checker.Entity_Procedure &&
	   proc_entity.decl_info != nil &&
	   proc_entity.decl_info.proc_lit != nil {
		assert(proc_entity.decl_info.proc_lit.kind == checker.Ast_ProcLit)
		pl := &proc_entity.decl_info.proc_lit.ProcLit

		if pl.inlining != checker.ProcInlining_none {
			inlining = pl.inlining
		}

		if pl.tailing != checker.ProcTailing_none {
			tailing = pl.tailing
		}
	}

	if asm_template != nil {
		assert(value.node == 0)
		return lb_emit_unsupported_value(
			p,
			.Asm_Template,
			checker.ast_token(expr).pos,
			tv.type,
		)
	} else {
		if tailing == checker.ProcTailing_must_tail {
			return lb_emit_unsupported_value(
				p,
				.Must_Tail,
				checker.ast_token(expr).pos,
				tv.type,
			)
		}
		result := lb_emit_call_value(
			p,
			value,
			call_args,
			inlining,
			tailing,
			sret_dst,
		)
		if proc_entity != nil &&
		   proc_entity.kind == checker.Entity_Procedure &&
		   checker.entity_has_deferred_procedure(proc_entity) {
			lb_add_deferred_procedure_call(p, proc_entity, pt, call_args, result)
		}
		return result
	}
}

// Odin/src/llvm_backend_proc.cpp:1828-1890
lb_add_deferred_procedure_call :: proc(
	p: ^lbProcedure,
	e: ^checker.Entity,
	pt: ^checker.TypeProc,
	args: []lbValue,
	result: lbValue,
) {
	kind := e.Procedure.deferred_procedure.kind
	deferred := lb_find_procedure_value_from_entity(
		p.module,
		e.Procedure.deferred_procedure.entity,
	)

	by_ptr := false
	in_args := make([dynamic]lbValue, 0, len(args), p.allocator)
	for arg, i in args {
		if i >= int(pt.param_count) ||
		   pt.params.Tuple.variables[i].kind == checker.Entity_Variable {
			append(&in_args, arg)
		}
	}
	if kind == checker.DeferredProcedure_in ||
	   kind == checker.DeferredProcedure_in_out {
		// NOTE(bill): A deferred procedure takes the arguments as they were at the call, like its results.
		// An argument passed by address would otherwise be read at the end of the scope.
		for &arg in in_args {
			if lb_is_plain_load(p, arg) {
				lb_copy_loaded_value_to_local(p, &arg, false)
			}
		}
	}

	result_as_args: [dynamic]lbValue
	switch kind {
	case checker.DeferredProcedure_none:
	case checker.DeferredProcedure_in_by_ptr:
		by_ptr = true
		fallthrough
	case checker.DeferredProcedure_in:
		result_as_args = in_args
	case checker.DeferredProcedure_out_by_ptr:
		by_ptr = true
		fallthrough
	case checker.DeferredProcedure_out:
		result_as_args = lb_value_to_array(p, p.allocator, result)
	case checker.DeferredProcedure_in_out_by_ptr:
		by_ptr = true
		fallthrough
	case checker.DeferredProcedure_in_out:
		out_args := lb_value_to_array(p, p.allocator, result)
		result_as_args = make(
			[dynamic]lbValue,
			0,
			len(in_args) + len(out_args),
			p.allocator,
		)
		append(&result_as_args, ..in_args[:])
		append(&result_as_args, ..out_args[:])
	}
	if by_ptr {
		for &arg in result_as_args {
			arg = lb_address_from_load_or_generate_local(p, arg)
		}
	}

	lb_add_defer_proc(
		p,
		int(p.scope_index),
		deferred,
		result_as_args,
		e.token.pos,
	)
}
