package backend

import "../checker"
import "base:builtin"
import "core:fmt"
import "core:strings"
import "core:sync"

// Odin/src/llvm_backend_general.cpp:412-598
lb_init_generator :: proc(gen: ^lbGenerator, c: ^checker.Checker) -> bool {
	gen.info = &c.info
	m := &gen.default_module
	m.checker = c
	m.gen = gen
	m.info = gen.info
	m.module_name = checker.build_context.ODIN_BUILD_PROJECT_NAME
	m.allocator = context.allocator
	m.abi_opt_flags = {.Sccp, .Local_Peeps, .Mem_Opt, .Loop_Opt, .Widen}
	m.abi_regalloc_mode = .with_coloring
	m.procedures_to_generate.allocator = m.allocator
	m.global_procedures_to_create.allocator = m.allocator
	m.global_variables.allocator = m.allocator
	m.generated_procedures.allocator = m.allocator
	m.elf_procs.allocator = m.allocator
	m.elf_data.allocator = m.allocator
	gen.global_init_procedures.allocator = m.allocator
	gen.foreign_libraries.allocator = m.allocator
	return true
}

// Odin/src/llvm_backend_general.cpp:602-605
lb_global_type_info_data_ptr :: proc(p: ^lbProcedure) -> lbValue {
	symbol, found := lb_lookup_member(p.module, LB_TYPE_INFO_DATA_NAME)
	assert(found)
	return lb_emit_symbol_value(p, symbol)
}

// Odin/src/llvm_backend_general.cpp:608-614
lbLoopData :: struct {
	idx_addr: lbAddr,
	idx:      lbValue,
	body:     ^lbBlock,
	done:     ^lbBlock,
	loop:     ^lbBlock,
}

// Odin/src/llvm_backend_general.cpp:616-622
lbCompoundLitElemTempData :: struct {
	expr:        ^checker.Ast,
	value:       lbValue,
	elem_index:  i64,
	elem_length: i64,
	gep:         lbValue,
}

// Odin/src/llvm_backend_general.cpp:625-646
lb_loop_start :: proc(
	p: ^lbProcedure,
	count: int,
	index_type: ^Type,
) -> lbLoopData {
	data: lbLoopData

	max := lb_const_int(p, checker.t_int, i64(count))

	data.idx_addr = lb_add_local_generated(p, index_type, true)

	data.body = lb_create_block(p, "loop.body")
	data.done = lb_create_block(p, "loop.done")
	data.loop = lb_create_block(p, "loop.loop", is_loop = true)

	lb_emit_jump(p, data.loop)
	lb_start_block(p, data.loop)

	data.idx = lb_addr_load(p, data.idx_addr)

	cond := lb_emit_comp(p, checker.Token_Lt, data.idx, max)
	lb_emit_if(p, cond, data.body, data.done)
	lb_start_block(p, data.body)

	return data
}

// Odin/src/llvm_backend_general.cpp:648-669
lb_loop_start_runtime :: proc(p: ^lbProcedure, count: lbValue) -> lbLoopData {
	data: lbLoopData

	max := count

	data.idx_addr = lb_add_local_generated(p, count.type, true)

	data.body = lb_create_block(p, "loop.body")
	data.done = lb_create_block(p, "loop.done")
	data.loop = lb_create_block(p, "loop.loop", is_loop = true)

	lb_emit_jump(p, data.loop)
	lb_start_block(p, data.loop)

	data.idx = lb_addr_load(p, data.idx_addr)

	cond := lb_emit_comp(p, checker.Token_Lt, data.idx, max)
	lb_emit_if(p, cond, data.body, data.done)
	lb_start_block(p, data.body)

	return data
}

// Odin/src/llvm_backend_general.cpp:671-677
lb_loop_end :: proc(p: ^lbProcedure, data: lbLoopData) {
	if data.idx_addr.node != 0 {
		lb_emit_increment(p, lb_addr_get_ptr(p, data.idx_addr))
		lb_emit_jump(p, data.loop)
		lb_start_block(p, data.done)
	}
}

// Odin/src/llvm_backend_general.cpp:818-822
llvm_cstring :: proc(m: ^lbModule, str: string) -> lbValue {
	value := lb_find_or_add_entity_string(m, str, false)
	image := lb_data_image(m, checker.t_cstring)
	lb_data_copy_range(&image, 0, value.static_value.image, 0, 8)
	return lb_static_value(m, checker.t_cstring, image)
}

// Odin/src/llvm_backend_general.cpp:924-934
lb_addr_map :: proc(
	addr: lbValue,
	map_key: lbValue,
	map_type, map_result: ^Type,
) -> lbAddr {
	assert(checker.is_type_pointer(addr.type))
	mt := checker.type_deref(addr.type)
	assert(checker.is_type_map(mt))

	v := lbAddr {
		node = addr.node,
		type = mt,
	}
	v.kind = lbAddr_Map
	v.map_.key = map_key
	v.map_.type = map_type
	v.map_.result = map_result
	return v
}

// Odin/src/llvm_backend_general.cpp:937-944
lb_addr_soa_variable :: proc(
	addr, index: lbValue,
	index_expr: ^checker.Ast,
) -> lbAddr {
	v := lbAddr {
		node = addr.node,
		type = checker.type_deref(addr.type),
	}
	v.kind = lbAddr_SoaVariable
	v.soa.index = index
	v.soa.index_expr = index_expr
	v.soa.column = 0
	v.soa.elem = nil
	return v
}

// Odin/src/llvm_backend_general.cpp:951-954
// lbAddr_SoaVariable for the element pointed by an #soa pointer,
// unpacked from the ptr's {^container, index} pair
//
// the nullptr index_expr is deliberate, there is no source index expression,
// the index was already bounds checked when the pointer was formed (e.g. p := &soa[i])
lb_addr_soa_variable_from_soa_ptr :: proc(
	p: ^lbProcedure,
	soa_ptr: lbValue,
) -> lbAddr {
	if !checker.is_type_soa_pointer(soa_ptr.type) {
		fmt.assertf(false, "%s", checker.type_to_string(soa_ptr.type))
	}
	return lb_addr_soa_variable(
		lb_emit_struct_ev(p, soa_ptr, 0),
		lb_emit_struct_ev(p, soa_ptr, 1),
		nil,
	)
}

// Odin/src/llvm_backend_general.cpp:957-963
// The type of the value an lbAddr_SoaVariable denotes
lb_soa_variable_elem_type :: proc(addr: lbAddr) -> ^Type {
	assert(addr.kind == lbAddr_SoaVariable)
	if addr.soa.elem != nil {
		return addr.soa.elem
	}
	return checker.base_type(addr.type).Struct.soa_elem
}

// Odin/src/llvm_backend_general.cpp:972-981
// pointer to the index element of the field_index component
//
// the returned pointer type depends on the soa kind (because the field types do):
// ^T for the kinds with inline fields (field is [N]T array), but [^]T for the slice and dynamic
// kinds (field is the [^]T this offsets);
// loads and stores work with either, but an lbAddr must not hold the multipointer,
// so use lb_addr_soa_field_elem to build an lbAddr from this
lb_soa_field_elem_ptr :: proc(
	p: ^lbProcedure,
	soa_ptr: lbValue,
	field_index: i32,
	index: lbValue,
) -> lbValue {
	t := checker.base_type(checker.type_deref(soa_ptr.type))
	if t.kind != checker.Type_Struct ||
	   t.Struct.soa_kind == checker.StructSoa_None {
		fmt.assertf(false, "%s", checker.type_to_string(t))
	}

	field := lb_emit_struct_ep(p, soa_ptr, field_index)
	if checker.soa_has_inline_fields(t) {
		return lb_emit_array_ep(p, field, index)
	}
	return lb_emit_ptr_offset(p, lb_emit_load_ptr(p, field), index)
}

// Odin/src/llvm_backend_general.cpp:987-1015
// the same address as lb_soa_field_elem_ptr, for a component index only known at runtime,
// this is array-element #soa only, unlike lb_soa_field_elem_ptr which serves any soa kind
//
// Note: the caller bounds checks component_index if needed
lb_soa_array_component_elem_ptr :: proc(
	p: ^lbProcedure,
	soa_addr: lbAddr,
	component_index: lbValue,
	component_count: i64,
) -> lbValue {
	elem := checker.base_type(lb_soa_variable_elem_type(soa_addr))
	if elem.kind != checker.Type_Array {
		fmt.assertf(
			false,
			"indexing a component at runtime needs uniformly typed fields, got element %s",
			checker.type_to_string(elem),
		)
	}
	if component_count == 0 {
		// a [0]T element has no components, nor does its soa struct have a field to get a ptr to;
		// emit a typed nil so that code is well formed;
		// callers either check bounds (driect indexing) or skip the code (e.g. range loop over array element),
		// so this is never dereferenced when bounds checks are on;
		// with bounds checks off the access is out of bounds by definition
		return lb_const_int(p, checker.alloc_type_pointer(elem.Array.elem), 0)
	}
	// do chain select between the component pointers;
	// an element array holds at most 4 components, so this is at most 3 compares and 3 selects (branchless),
	// and it is folded if j is resolved to constant after inlining/unrolling;
	// TODO: more efficient codegen can be done, most definitely for fixed kind, possibly for slice/dynamic,
	// (but this works for both kinds)
	//
	// lb_emit_select evaluates both arms, so every candidate address is
	// formed; only the selected one is dereferenced
	soa_ptr := lbValue {
		node = soa_addr.node,
		type = checker.alloc_type_pointer(soa_addr.type),
	}
	ptr := lb_soa_field_elem_ptr(
		p,
		soa_ptr,
		soa_addr.soa.column,
		soa_addr.soa.index,
	)
	for component: i64 = 1; component < component_count; component += 1 {
		candidate := lb_soa_field_elem_ptr(
			p,
			soa_ptr,
			soa_addr.soa.column + i32(component),
			soa_addr.soa.index,
		)
		is_component := lb_emit_comp(
			p,
			checker.Token_CmpEq,
			component_index,
			lb_const_int(p, checker.t_int, component),
		)
		ptr = lb_emit_select(p, is_component, candidate, ptr)
	}
	return ptr
}

// Odin/src/llvm_backend_general.cpp:1018-1030
// Pointer to the field (or lane) of the element at `elem_ptr` that #soa column `column` stores
lb_emit_soa_column_elem_ep :: proc(
	p: ^lbProcedure,
	elem_ptr: lbValue,
	column: i32,
) -> lbValue {
	elem_ptr := elem_ptr
	column := column
	for {
		t := checker.base_type(checker.type_deref(elem_ptr.type))
		if t.kind == checker.Type_Array {
			return lb_emit_array_epi(p, elem_ptr, int(column))
		}
		i := checker.soa_split_column_field(t, &column)
		elem_ptr = lb_emit_struct_ep(p, elem_ptr, i)
		if !checker.is_soa_split_field(t.Struct.fields[i]) {
			return elem_ptr
		}
	}
}

// Odin/src/llvm_backend_general.cpp:1033-1047
// Loads element `index` of the columns from `column` on into `dst`, a pointer to their split value
lb_soa_load_columns :: proc(
	p: ^lbProcedure,
	dst, soa_ptr: lbValue,
	column: i32,
	index: lbValue,
) {
	column := column
	t := checker.base_type(checker.type_deref(dst.type))
	count :=
		int(t.Array.count) if t.kind == checker.Type_Array else len(t.Struct.fields)
	for i in 0 ..< count {
		dst_field := lb_emit_struct_ep(p, dst, i32(i))
		if t.kind == checker.Type_Struct &&
		   checker.is_soa_split_field(t.Struct.fields[i]) {
			lb_soa_load_columns(p, dst_field, soa_ptr, column, index)
			column += checker.soa_split_column_count(t.Struct.fields[i].type)
			continue
		}
		src := lb_emit_load_ptr(
			p,
			lb_soa_field_elem_ptr(p, soa_ptr, column, index),
		)
		lb_emit_store(
			p,
			{node = dst_field.node, type = checker.type_deref(dst_field.type)},
			src,
		)
		column += 1
	}
}

// Odin/src/llvm_backend_general.cpp:1050-1070
// Stores the split `value` into element `index` of the columns from `column` on
lb_soa_store_columns :: proc(
	p: ^lbProcedure,
	soa_ptr: lbValue,
	column: i32,
	index, value: lbValue,
) {
	column := column
	soa := checker.base_type(checker.type_deref(soa_ptr.type))
	t := checker.base_type(value.type)
	count :=
		int(t.Array.count) if t.kind == checker.Type_Array else len(t.Struct.fields)
	for i in 0 ..< count {
		if t.kind == checker.Type_Struct &&
		   checker.is_soa_split_field(t.Struct.fields[i]) {
			lb_soa_store_columns(
				p,
				soa_ptr,
				column,
				index,
				lb_emit_struct_ev(p, value, i32(i)),
			)
			column += checker.soa_split_column_count(t.Struct.fields[i].type)
			continue
		}
		dst := lb_emit_struct_ep(p, soa_ptr, column)
		src := lb_emit_struct_ev(p, value, i32(i))
		if checker.soa_has_inline_fields(soa) {
			dst = lb_emit_array_ep(p, dst, index)
		} else {
			dst = lb_emit_ptr_offset(p, lb_emit_load_ptr(p, dst), index)
		}
		lb_emit_store(
			p,
			{node = dst.node, type = checker.type_deref(dst.type, true)},
			src,
		)
		column += 1
	}
}

// Odin/src/llvm_backend_general.cpp:1073-1078
// lbAddr over an lb_soa_field_elem_ptr pointer, retyped ^T when it came as [^]T
lb_addr_soa_field_elem :: proc(ptr: lbValue) -> lbAddr {
	ptr := ptr
	if checker.is_type_multi_pointer(ptr.type) {
		ptr.type = checker.alloc_type_multi_pointer_to_pointer(ptr.type)
	}
	return {node = ptr.node, type = checker.type_deref(ptr.type)}
}

// Odin/src/llvm_backend_general.cpp:1081-1098
// bounds check for an #soa element index
lb_emit_soa_index_bounds_check :: proc(
	p: ^lbProcedure,
	soa_ptr, index: lbValue,
	index_expr: ^checker.Ast,
) {
	if index_expr == nil {
		return
	}
	t := checker.base_type(checker.type_deref(soa_ptr.type))
	assert(
		t.kind == checker.Type_Struct &&
		t.Struct.soa_kind != checker.StructSoa_None,
	)
	if lb_is_const(index) && t.Struct.soa_kind == checker.StructSoa_Fixed {
		return
	}

	len: lbValue
	if t.Struct.soa_kind == checker.StructSoa_Fixed {
		len = lb_const_int(p, checker.t_int, i64(t.Struct.soa_count))
	} else {
		len = lb_soa_struct_len(p, soa_ptr)
	}
	lb_emit_bounds_check(p, checker.ast_token(index_expr), index, len)
}

// Odin/src/llvm_backend_general.cpp:1100-1108
lb_addr_swizzle :: proc(
	addr: lbValue,
	array_type: ^Type,
	swizzle_count: u8,
	swizzle_indices: [4]u8,
) -> lbAddr {
	assert(
		checker.is_type_array(array_type) ||
		checker.is_type_simd_vector(array_type),
	)
	assert(1 < swizzle_count && swizzle_count <= 4)
	v := lbAddr {
		node = addr.node,
		type = checker.type_deref(addr.type),
		kind = lbAddr_Swizzle,
	}
	v.swizzle.type = array_type
	v.swizzle.count = swizzle_count
	swizzle_indices := swizzle_indices
	copy(v.swizzle.indices[:swizzle_count], swizzle_indices[:swizzle_count])
	return v
}

lb_build_builtin_simd_swizzle :: proc(
	p: ^lbProcedure,
	args: []^checker.Ast,
	type: ^Type,
) -> lbValue {
	vector := lb_build_expr(p, args[0])
	if lb_builtin_path_ended(p) do return {}

	indices: [checker.SIMD_ELEMENT_COUNT_MAX]u32
	mask := indices[:len(args) - 1]
	for arg, i in args[1:] {
		index := checker.type_and_value_of_expr(arg).value
		assert(index.kind == .ExactValue_Integer)
		mask[i] = u32(checker.big_int_to_i64(&index.value_integer))
	}
	return llvm_basic_shuffle(p, vector, mask, type)
}

// Odin/src/llvm_backend_general.cpp:1110-1116
lb_addr_swizzle_large :: proc(
	addr: lbValue,
	array_type: ^Type,
	swizzle_indices: []i32,
) -> lbAddr {
	if !checker.is_type_array(array_type) {
		fmt.panicf("%s", strings.to_string(checker.type_to_string(array_type)))
	}
	v := lbAddr {
		node = addr.node,
		type = checker.type_deref(addr.type),
		kind = lbAddr_SwizzleLarge,
	}
	v.swizzle_large.type = array_type
	v.swizzle_large.indices = swizzle_indices
	return v
}

// Odin/src/llvm_backend_general.cpp:1118-1126
lb_addr_swizzle_soa :: proc(
	addr, index: lbValue,
	index_expr: ^checker.Ast,
	type: ^Type,
	swizzle_indices: []i32,
) -> lbAddr {
	assert(len(swizzle_indices) > 0)
	v := lbAddr {
		node = addr.node,
		type = checker.type_deref(addr.type),
		kind = lbAddr_SwizzleSoa,
	}
	v.swizzle_soa.index = index
	v.swizzle_soa.index_expr = index_expr
	v.swizzle_soa.type = type
	v.swizzle_soa.indices = swizzle_indices
	return v
}

// Odin/src/llvm_backend_general.cpp:1128-1138
lb_addr_bit_field :: proc(
	addr: lbValue,
	type: ^Type,
	bit_offset, bit_size: i64,
) -> lbAddr {
	assert(checker.is_type_pointer(addr.type))
	mt := checker.type_deref(addr.type)
	if !checker.is_type_bit_field(mt) {
		fmt.panicf("%s", strings.to_string(checker.type_to_string(mt)))
	}

	v := lbAddr {
		node = addr.node,
		type = mt,
		kind = lbAddr_BitField,
	}
	v.bitfield.type = type
	v.bitfield.bit_offset = bit_offset
	v.bitfield.bit_size = bit_size
	return v
}

// Odin/src/llvm_backend_general.cpp:1141-1175
lb_addr_type :: proc(addr: lbAddr) -> ^Type {
	if addr.node == 0 {
		return nil
	}
	#partial switch addr.kind {
	case lbAddr_Map:
		t := checker.base_type(addr.map_.type)
		assert(checker.is_type_map(t))
		return t.Map.value
	case lbAddr_Swizzle:
		return addr.swizzle.type
	case lbAddr_SwizzleLarge:
		return addr.swizzle_large.type
	case lbAddr_SwizzleSoa:
		return addr.swizzle_soa.type
	case lbAddr_SoaVariable:
		// deliberately the container type (#soa[N]T), not the element type the addr denotes;
		// lb_soa_variable_make_pointer and lb_build_assign_stmt depend on this,
		// if this gets changed to Struct.soa_elem, these must be fixed with it.
		return addr.type
	case lbAddr_Context:
		if len(addr.ctx.sel.index) > 0 {
			t := checker.t_context
			for i in 0 ..< len(addr.ctx.sel.index) {
				assert(checker.is_type_struct(t))
				t = checker.base_type(t).Struct.fields[addr.ctx.sel.index[i]].type
			}
			return t
		}
	}
	return addr.type
}

// Odin/src/llvm_backend_general.cpp:1177-1185
lb_make_soa_pointer :: proc(
	p: ^lbProcedure,
	type: ^Type,
	addr, index: lbValue,
) -> lbValue {
	v := lb_add_local_generated(p, type, false)
	v_ptr := lb_addr_get_ptr(p, v)
	ptr := lb_emit_struct_ep(p, v_ptr, 0)
	idx := lb_emit_struct_ep(p, v_ptr, 1)
	lb_emit_store(
		p,
		{node = ptr.node, type = checker.type_deref(ptr.type)},
		addr,
	)
	lb_emit_store(
		p,
		{node = idx.node, type = checker.type_deref(idx.type)},
		lb_emit_conv(p, index, checker.t_int),
	)

	return lb_addr_load(p, v)
}

// Odin/src/llvm_backend_general.cpp:1189-1196
// the soa pointer denoting an lbAddr_SoaVariable element is the only pointer the
// soa element can have; the generic lb_addr_get_ptr deliberately panics for this kind
lb_soa_variable_make_pointer :: proc(
	p: ^lbProcedure,
	addr: lbAddr,
) -> lbValue {
	assert(addr.kind == lbAddr_SoaVariable)
	// lb_addr_type on an SoaVariable returns the container type
	// (see the SoaVariable case in lb_addr_type),
	// which is what the soa pointer is parameterized by
	soa_ptr_type := checker.alloc_type_soa_pointer(lb_addr_type(addr))
	return lb_make_soa_pointer(
		p,
		soa_ptr_type,
		{node = addr.node, type = checker.alloc_type_pointer(addr.type)},
		addr.soa.index,
	)
}

// Odin/src/llvm_backend_general.cpp:1198-1232
lb_addr_get_ptr :: proc(p: ^lbProcedure, addr: lbAddr) -> lbValue {
	if addr.node == 0 {
		panic("Illegal addr -> nullptr")
	}

	#partial switch addr.kind {
	case lbAddr_Map:
		return lb_internal_dynamic_map_get_ptr(
			p,
			{node = addr.node, type = checker.alloc_type_pointer(addr.type)},
			addr.map_.key,
		)

	case lbAddr_SoaVariable:
		// use lb_addr_load/lb_addr_store or lb_soa_field_elem_ptr for a single component;
		// callers that need the soa pointer get it via lb_soa_variable_make_pointer
		panic("lbAddr_SoaVariable should be handled elsewhere")

	case lbAddr_Context:
		panic("lbAddr_Context should be handled elsewhere")

	case lbAddr_Swizzle:
		panic("lbAddr_Swizzle should be handled elsewhere")

	case lbAddr_SwizzleLarge:
		panic("lbAddr_SwizzleLarge should be handled elsewhere")

	case lbAddr_SwizzleSoa:
		panic("lbAddr_SwizzleSoa should be handled elsewhere")
	}

	return {node = addr.node, type = checker.alloc_type_pointer(addr.type)}
}

// Odin/src/llvm_backend_general.cpp:1235-1238
lb_build_addr_ptr :: proc(p: ^lbProcedure, expr: ^checker.Ast) -> lbValue {
	addr := lb_build_addr(p, expr)
	if p.current == nil || p.current.terminated {
		return {type = checker.alloc_type_pointer(addr.type)}
	}
	return lb_addr_get_ptr(p, addr)
}

// Odin/src/llvm_backend_general.cpp:1240-1267
lb_set_file_line_col :: proc(
	p: ^lbProcedure,
	arr: [dynamic]lbValue,
	pos: checker.TokenPos,
) {
	file := checker.get_file_path_string(pos.file_id)
	line := pos.line
	col := pos.column

	switch checker.build_context.source_code_location_info {
	case checker.SourceCodeLocationInfo_Normal:
		file = checker.path_prefix_map_apply(file)
	case checker.SourceCodeLocationInfo_Obfuscated:
		file = checker.obfuscate_string(file, "F")
		line = checker.obfuscate_i32(line)
		col = checker.obfuscate_i32(col)
	case checker.SourceCodeLocationInfo_Filename:
		file = checker.last_path_element(file)
	case checker.SourceCodeLocationInfo_None:
		file = ""
		line = 0
		col = 0
	}

	arr[0] = lb_emit_const_value(
		p,
		checker.t_string,
		checker.exact_value_string(file),
	)
	arr[1] = lb_const_int(p, checker.t_i32, i64(line))
	arr[2] = lb_const_int(p, checker.t_i32, i64(col))
}

// Odin/src/llvm_backend_general.cpp:1269-1277
lb_bounds_check_disabled :: proc(p: ^lbProcedure) -> bool {
	if checker.build_context.no_bounds_check {
		return true
	}
	if (p.state_flags & checker.StateFlag_no_bounds_check) != 0 {
		return true
	}
	return false
}

// Odin/src/llvm_backend_general.cpp:1279-1311
lb_bounds_check_short_circuit :: proc(
	p: ^lbProcedure,
	index, len: lbValue,
) -> bool {
	if lb_bounds_check_disabled(p) {
		return true
	}

	i, index_is_constant := lb_signed_immediate_integer(p, index)
	n, len_is_constant := lb_signed_immediate_integer(p, len)
	if index_is_constant && len_is_constant {
		if 0 <= i && i < n {
			return true
		}
	}

	if divisor, ok := lb_integer_binop_rhs(p, index, .U_Rem); ok {
		if divisor.node == len.node {
			return true
		}
	} else if mask, ok := lb_integer_binop_rhs(p, index, .And); ok {
		m, mask_is_constant := lb_signed_immediate_integer(p, mask)
		if mask_is_constant && len_is_constant {
			l := n
			if l > 0 && (l & (l - 1)) == 0 && m == l - 1 {
				return true
			}
		}
	}
	return false
}

// Odin/src/llvm_backend_general.cpp:1313-1321
lb_emit_bounds_check_handler_call :: proc(
	p: ^lbProcedure,
	handler, old_handler: cstring,
	args: [dynamic]lbValue,
) {
	scope := p.module.info.runtime_package.scope
	hash: u32
	interned := checker.string_interner_insert(string(handler), 0, &hash)
	e := checker.scope_lookup_current(scope, interned, hash)
	if e == nil {
		interned = checker.string_interner_insert(string(old_handler), 0, &hash)
		e = checker.scope_lookup_current(scope, interned, hash)
	}
	if e == nil {
		fmt.panicf("Runtime procedure not found: %s", handler)
	}
	lb_emit_call_value(
		p,
		lb_emit_symbol_value(p, lb_find_symbol_from_entity(p.module, e)),
		args[:],
	)
}

// Odin/src/llvm_backend_general.cpp:1323-1343
lb_emit_bounds_check :: proc(
	p: ^lbProcedure,
	token: checker.Token,
	index, len: lbValue,
) {
	if lb_bounds_check_short_circuit(p, index, len) {
		return
	}

	index := lb_emit_conv(p, index, checker.t_int)
	len := lb_emit_conv(p, len, checker.t_int)

	args := make([dynamic]lbValue, 5, checker.temporary_allocator())
	defer delete(args)
	lb_set_file_line_col(p, args, token.pos)
	args[3] = index
	args[4] = len

	handler: cstring = "bounds_check_error_contextless"
	if has_context(p) {
		handler = "bounds_check_error_with_context"
	}
	lb_emit_bounds_check_handler_call(p, handler, "bounds_check_error", args)

	has_context :: proc(p: ^lbProcedure) -> bool {
		return len(p.context_stack) > 0
	}
}

// Odin/src/llvm_backend_general.cpp:1345-1369
lb_emit_matrix_bounds_check :: proc(
	p: ^lbProcedure,
	token: checker.Token,
	row_index, column_index, row_count, column_count: lbValue,
) {
	if lb_bounds_check_disabled(p) {
		return
	}

	row_index := lb_emit_conv(p, row_index, checker.t_int)
	column_index := lb_emit_conv(p, column_index, checker.t_int)
	row_count := lb_emit_conv(p, row_count, checker.t_int)
	column_count := lb_emit_conv(p, column_count, checker.t_int)

	args := make([dynamic]lbValue, 7, checker.temporary_allocator())
	defer delete(args)
	lb_set_file_line_col(p, args, token.pos)
	args[3] = row_index
	args[4] = column_index
	args[5] = row_count
	args[6] = column_count

	handler: cstring = "matrix_bounds_check_error_contextless"
	if len(p.context_stack) > 0 {
		handler = "matrix_bounds_check_error_with_context"
	}
	lb_emit_bounds_check_handler_call(
		p,
		handler,
		"matrix_bounds_check_error",
		args,
	)
}

// Odin/src/llvm_backend_general.cpp:1372-1399
lb_emit_multi_pointer_slice_bounds_check :: proc(
	p: ^lbProcedure,
	token: checker.Token,
	low, high: lbValue,
) {
	if lb_bounds_check_disabled(p) {
		return
	}

	i, low_is_constant := lb_signed_immediate_integer(p, low)
	n, high_is_constant := lb_signed_immediate_integer(p, high)
	if low_is_constant && high_is_constant {
		if i < n {
			return
		}
	}

	low := lb_emit_conv(p, low, checker.t_int)
	high := lb_emit_conv(p, high, checker.t_int)

	args := make([dynamic]lbValue, 5, checker.permanent_allocator())
	lb_set_file_line_col(p, args, token.pos)
	args[3] = low
	args[4] = high

	handler: cstring = "multi_pointer_slice_expr_error_contextless"
	if len(p.context_stack) > 0 {
		handler = "multi_pointer_slice_expr_error_with_context"
	}
	lb_emit_bounds_check_handler_call(
		p,
		handler,
		"multi_pointer_slice_expr_error",
		args,
	)
}

// Odin/src/llvm_backend_general.cpp:1401-1444
lb_emit_slice_bounds_check :: proc(
	p: ^lbProcedure,
	token: checker.Token,
	low, high, len: lbValue,
	lower_value_used: bool,
) {
	if lb_bounds_check_disabled(p) {
		return
	}
	if !lower_value_used && lb_bounds_check_short_circuit(p, high, len) {
		return
	}
	// if (lower_value_used &&
	//     lb_bounds_check_short_circuit(p, low,  high) &&
	//     lb_bounds_check_short_circuit(p, low,  len) &&
	//     lb_bounds_check_short_circuit(p, high, len)) {
	// 	return;
	// }

	high := lb_emit_conv(p, high, checker.t_int)

	if !lower_value_used {
		args := make([dynamic]lbValue, 5, checker.permanent_allocator())
		lb_set_file_line_col(p, args, token.pos)
		args[3] = high
		args[4] = len

		handler: cstring = "slice_expr_error_hi_contextless"
		if builtin.len(p.context_stack) > 0 {
			handler = "slice_expr_error_hi_with_context"
		}
		lb_emit_bounds_check_handler_call(p, handler, "slice_expr_error_hi", args)
	} else {
		// No need to convert unless used
		low := lb_emit_conv(p, low, checker.t_int)

		args := make([dynamic]lbValue, 6, checker.permanent_allocator())
		lb_set_file_line_col(p, args, token.pos)
		args[3] = low
		args[4] = high
		args[5] = len

		handler: cstring = "slice_expr_error_lo_hi_contextless"
		if builtin.len(p.context_stack) > 0 {
			handler = "slice_expr_error_lo_hi_with_context"
		}
		lb_emit_bounds_check_handler_call(
			p,
			handler,
			"slice_expr_error_lo_hi",
			args,
		)
	}
}

// Odin/src/llvm_backend_general.cpp:1641-1726
lb_copy_bits :: proc(
	p: ^lbProcedure,
	dst, src: lbValue,
	buf_bytes, dst_bit, src_bit, size_bits: u64,
) {
	if size_bits == 0 {
		return
	}
	assert(size_bits <= 64) // this routine assembles the field in a single u64

	dst := lb_emit_conv(p, dst, checker.t_u8_ptr)
	src := lb_emit_conv(p, src, checker.t_u8_ptr)

	src_byte := src_bit >> 3
	dst_byte := dst_bit >> 3
	src_shift := src_bit & 7
	dst_shift := dst_bit & 7

	src_need_bytes := (src_shift + size_bits + 7) >> 3 // 1..9, exact span of the field
	dst_need_bytes := (dst_shift + size_bits + 7) >> 3 // 1..9, exact span of the field

	// These spans are exactly the bytes the field occupies, so they are in bounds
	// whenever the field is. (buf_bytes must bound the buffer each pointer refers to.)
	assert(src_byte + src_need_bytes <= buf_bytes)
	assert(dst_byte + dst_need_bytes <= buf_bytes)

	mask := ~u64(0)
	if size_bits < 64 {
		mask = (u64(1) << size_bits) - 1
	}

	// Gather: read exactly src_need_bytes bytes, pack the field into the low size_bits of `bits` ---
	bits := lb_const_int(p, checker.t_u64, 0)
	for i := u64(0); i < src_need_bytes; i += 1 {
		byte := lb_emit_load_ptr(p, ptr_offset(p, src, src_byte + i))
		byte = lb_emit_conv(p, byte, checker.t_u64)

		// byte i sits at frame bit i*8; the field starts at frame bit src_shift
		if i * 8 >= src_shift {
			sh := i * 8 - src_shift // 0..63 (sh==64 only needs i==8, which requires src_shift>=1)
			byte = lb_emit_binop(
				p,
				.Shl,
				byte,
				lb_const_int(p, checker.t_u64, i64(sh)),
			)
		} else {
			sh := src_shift - i * 8 // 1..7
			byte = lb_emit_binop(
				p,
				.U_Shr,
				byte,
				lb_const_int(p, checker.t_u64, i64(sh)),
			)
		}
		bits = lb_emit_binop(p, .Or, bits, byte)
	}
	bits = lb_emit_binop(
		p,
		.And,
		bits,
		lb_const_int(p, checker.t_u64, transmute(i64)mask),
	)

	// Scatter: write exactly dst_need_bytes bytes, each a masked read-modify-write ---
	for i := u64(0); i < dst_need_bytes; i += 1 {
		contrib: lbValue
		byte_mask := u64(0) // which bits (0..7) of this byte belong to the field

		if i * 8 >= dst_shift {
			sh := i * 8 - dst_shift
			contrib = lb_emit_binop(
				p,
				.U_Shr,
				bits,
				lb_const_int(p, checker.t_u64, i64(sh)),
			)
			byte_mask = (mask >> sh) & 0xff
		} else {
			sh := dst_shift - i * 8 // 1..7
			contrib = lb_emit_binop(
				p,
				.Shl,
				bits,
				lb_const_int(p, checker.t_u64, i64(sh)),
			)
			byte_mask = (mask << sh) & 0xff
		}
		contrib = lb_emit_conv(p, contrib, checker.t_u8)
		contrib = lb_emit_binop(
			p,
			.And,
			contrib,
			lb_const_int(p, checker.t_u8, i64(byte_mask)),
		)

		old := lb_emit_load_ptr(p, ptr_offset(p, dst, dst_byte + i))
		old = lb_emit_binop(
			p,
			.And,
			old,
			lb_const_int(p, checker.t_u8, i64((~byte_mask) & 0xff)),
		)

		merged := lb_emit_binop(p, .Or, old, contrib)
		ptr := ptr_offset(p, dst, dst_byte + i)
		lb_emit_store(p, {node = ptr.node, type = checker.t_u8}, merged)
	}

	ptr_offset :: proc(p: ^lbProcedure, ptr: lbValue, offset: u64) -> lbValue {
		return lb_emit_ptr_offset(
			p,
			ptr,
			lb_const_int(p, checker.t_u64, i64(offset)),
		)
	}
}

// Odin/src/llvm_backend_general.cpp:1728-1906
lb_addr_store :: proc(p: ^lbProcedure, addr: lbAddr, value: lbValue) {
	if p.current == nil || p.current.terminated || addr.node == 0 {
		return
	}
	assert(value.type != nil)
	value := value
	if checker.is_type_untyped_uninit(value.type) {
		value = lb_emit_const_undef(p, lb_addr_type(addr))
	} else if checker.is_type_untyped_nil(value.type) {
		value = lb_emit_const_nil(p, lb_addr_type(addr))
	} else if value.node == 0 && value.static_value != nil {
		value = lb_materialize_static_value(p, value)
	}

	switch addr.kind {
	case lbAddr_BitField:
		dst := base_ptr(addr)
		src: lbValue
		if checker.is_type_endian_big(addr.bitfield.type) {
			size := checker.type_size_of(value.type)
			shift_amount := 8 * size - addr.bitfield.bit_size
			unsigned_types := [9]^Type {
				1 = checker.t_u8,
				2 = checker.t_u16,
				4 = checker.t_u32,
				8 = checker.t_u64,
			}
			assert(size == 1 || size == 2 || size == 4 || size == 8)
			bits_type := unsigned_types[size]
			// Shift the stored bits before copying the field; numeric conversion would swap them.
			bits := lb_emit_transmute(p, value, bits_type)
			shifted_value := lb_emit_binop(
				p,
				.U_Shr,
				bits,
				lb_const_int(p, bits_type, shift_amount),
			)
			src = lb_address_from_load_or_generate_local(p, shifted_value)
		} else {
			src = lb_address_from_load_or_generate_local(p, value)
		}

		buf_bytes := u64(checker.type_size_of(addr.type))
		dst_bit := u64(addr.bitfield.bit_offset)
		src_bit := u64(0)
		size_bits := u64(addr.bitfield.bit_size)

		lb_copy_bits(p, dst, src, buf_bytes, dst_bit, src_bit, size_bits)

	case lbAddr_Map:
		lb_internal_dynamic_map_set(
			p,
			base_ptr(addr),
			addr.map_.type,
			addr.map_.key,
			value,
			p.curr_stmt,
		)

	case lbAddr_Context:
		old_addr := lb_find_or_generate_context_ptr(p)

		// IMPORTANT NOTE(bill, 2021-04-22): reuse unused 'context' variables to minimize stack usage
		// This has to be done manually since the optimizer cannot determine when this is possible
		create_new := true
		for &ctx_data in p.context_stack {
			if ctx_data.ctx.node == old_addr.node {
				if ctx_data.uses > 0 {
					create_new = true
				} else if int(p.scope_index) > ctx_data.scope_index {
					create_new = true
				} else {
					// gb_printf_err("%.*s (curr:%td) (ctx:%td) (uses:%td)\n", LIT(p->name), p->scope_index, ctx_data->scope_index, ctx_data->uses);
					create_new = false
				}
				break
			}
		}

		next: lbAddr
		if create_new {
			old := lb_addr_load(p, old_addr)
			next_addr := lb_add_local_generated(p, checker.t_context, true)
			lb_addr_store(p, next_addr, old)
			lb_push_context_onto_stack(p, next_addr)
			next = next_addr
		} else {
			next = old_addr
		}

		if len(addr.ctx.sel.index) > 0 {
			lhs := lb_emit_deep_field_gep(p, base_ptr(next), addr.ctx.sel)
			type := checker.type_deref(lhs.type)
			rhs := lb_emit_conv(p, value, type)
			lb_emit_store(p, {node = lhs.node, type = type}, rhs)
		} else {
			rhs := lb_emit_conv(p, value, lb_addr_type(addr))
			lb_emit_store(p, next, rhs)
		}

	case lbAddr_SoaVariable:
		t := checker.base_type(addr.type)
		assert(
			t.kind == checker.Type_Struct &&
			t.Struct.soa_kind != checker.StructSoa_None,
		)
		value = lb_emit_conv(p, value, lb_soa_variable_elem_type(addr))

		soa_ptr := base_ptr(addr)
		index := addr.soa.index
		_, is_const := lb_immediate_integer(p, index)
		if !is_const || t.Struct.soa_kind != checker.StructSoa_Fixed {
			len := lb_soa_struct_len(p, soa_ptr)
			if addr.soa.index_expr != nil {
				lb_emit_bounds_check(
					p,
					checker.ast_token(addr.soa.index_expr),
					index,
					len,
				)
			}
		}

		// Stores to an earlier column can alias source fields for later columns.
		if value.is_address {
			value = lb_snapshot_value(p, value)
		}
		lb_soa_store_columns(p, soa_ptr, addr.soa.column, index, value)

	case lbAddr_Swizzle:
		assert(addr.swizzle.count <= 4)

		assert(value.node != 0)
		if checker.is_type_simd_vector(addr.type) {
			lb_emit_store_simd_swizzle(p, addr, value)
			return
		}
		value = lb_emit_conv(p, value, lb_addr_type(addr))

		dst := base_ptr(addr)
		src := lb_address_from_load_or_generate_local(p, value)
		{
			src_ptrs: [4]lbValue
			src_loads: [4]lbValue
			dst_ptrs: [4]lbValue

			for i in 0 ..< int(addr.swizzle.count) {
				src_ptrs[i] = lb_emit_array_epi(p, src, i)
			}
			for i in 0 ..< int(addr.swizzle.count) {
				dst_ptrs[i] = lb_emit_array_epi(p, dst, int(addr.swizzle.indices[i]))
			}
			for i in 0 ..< int(addr.swizzle.count) {
				src_loads[i] = load_component(p, src_ptrs[i])
			}

			for i in 0 ..< int(addr.swizzle.count) {
				ptr := dst_ptrs[i]
				lb_emit_store(
					p,
					{node = ptr.node, type = checker.type_deref(ptr.type)},
					src_loads[i],
				)
			}
		}

	case lbAddr_SwizzleSoa:
		assert(value.node != 0)
		value = lb_emit_conv(p, value, lb_addr_type(addr))

		soa_ptr := base_ptr(addr)
		lb_emit_soa_index_bounds_check(
			p,
			soa_ptr,
			addr.swizzle_soa.index,
			addr.swizzle_soa.index_expr,
		)

		n := len(addr.swizzle_soa.indices)
		src := lb_address_from_load_or_generate_local(p, value)
		src_loads := make([]lbValue, n, checker.temporary_allocator())
		defer delete(src_loads, checker.temporary_allocator())
		dst_ptrs := make([]lbValue, n, checker.temporary_allocator())
		defer delete(dst_ptrs, checker.temporary_allocator())
		for i in 0 ..< n {
			src_loads[i] = load_component(p, lb_emit_array_epi(p, src, i))
		}
		for i in 0 ..< n {
			dst_ptrs[i] = lb_soa_field_elem_ptr(
				p,
				soa_ptr,
				addr.swizzle_soa.indices[i],
				addr.swizzle_soa.index,
			)
		}
		for i in 0 ..< n {
			lb_emit_store(p, lb_addr_soa_field_elem(dst_ptrs[i]), src_loads[i])
		}

	case lbAddr_SwizzleLarge:
		assert(value.node != 0)
		value = lb_emit_conv(p, value, lb_addr_type(addr))

		// NOTE(bill): `src` may be the destination itself, e.g. `swizzle(a, 7, 6, 5, 4, 3, 2, 1, 0) = a`.
		// Load every element before any store.
		n := len(addr.swizzle_large.indices)
		dst := base_ptr(addr)
		src := lb_address_from_load_or_generate_local(p, value)
		src_loads := make([]lbValue, n, checker.temporary_allocator())
		defer delete(src_loads, checker.temporary_allocator())
		for i in 0 ..< n {
			src_loads[i] = load_component(p, lb_emit_array_epi(p, src, i))
		}
		for i in 0 ..< n {
			dst_ptr := lb_emit_array_epi(p, dst, int(addr.swizzle_large.indices[i]))
			lb_emit_store(
				p,
				{node = dst_ptr.node, type = checker.type_deref(dst_ptr.type)},
				src_loads[i],
			)
		}

	case lbAddr_Default:
		assert(value.node != 0)
		value = lb_emit_conv(p, value, lb_addr_type(addr))

		lb_emit_store(p, addr, value)
	}

	base_ptr :: proc(addr: lbAddr) -> lbValue {
		return {node = addr.node, type = checker.alloc_type_pointer(addr.type)}
	}

	load_component :: proc(p: ^lbProcedure, ptr: lbValue) -> lbValue {
		value := lb_emit_load_ptr(p, ptr)
		if value.is_address {
			value = lb_snapshot_value(p, value)
		}
		return value
	}
}

// Odin/src/llvm_backend_general.cpp:2342-2590
lb_addr_load :: proc(p: ^lbProcedure, addr: lbAddr) -> lbValue {
	if p.current == nil || p.current.terminated do return {type = addr.type}
	assert(addr.node != 0)

	switch addr.kind {
	case lbAddr_BitField:
		ct := checker.core_type(addr.bitfield.type)
		do_mask := false
		if checker.is_type_unsigned(ct) || checker.is_type_boolean(ct) {
			// Mask
			if addr.bitfield.bit_size != 8 * checker.type_size_of(ct) {
				do_mask = true
			}
		}

		dst_byte_size := checker.type_size_of(addr.bitfield.type)
		dst := lb_add_local_generated(p, addr.bitfield.type, true)
		src := base_ptr(addr)

		assert(dst_byte_size >= (addr.bitfield.bit_size + 7) / 8)

		buf_bytes := u64(checker.type_size_of(addr.type))
		dst_bit := u64(0)
		src_bit := u64(addr.bitfield.bit_offset)
		size_bits := u64(addr.bitfield.bit_size)

		lb_copy_bits(p, base_ptr(dst), src, buf_bytes, dst_bit, src_bit, size_bits)
		r := lb_addr_load(p, dst)
		if checker.is_type_endian_big(addr.bitfield.type) {
			r = lb_emit_storage_shl(p, r, 8 * dst_byte_size - addr.bitfield.bit_size)
		}

		t := addr.bitfield.type
		if do_mask {
			assert(addr.bitfield.bit_size <= 8 * checker.type_size_of(ct))
			mask := bitfield_const(p, t, (u64(1) << size_bits) - 1)
			r = lb_emit_arith(p, checker.Token_And, r, mask, t)
		}

		if !checker.is_type_unsigned(ct) && !checker.is_type_boolean(ct) {
			// Sign extension
			// m := 1<<(bit_size-1)
			// r = (r XOR m) - m
			m := bitfield_const(p, t, u64(1) << (size_bits - 1))
			r = lb_emit_arith(p, checker.Token_Xor, r, m, t)
			r = lb_emit_arith(p, checker.Token_Sub, r, m, t)
		}
		return r

	case lbAddr_Map:
		map_type := checker.base_type(addr.type)
		assert(map_type.kind == checker.Type_Map)
		v := lb_add_local_generated(p, map_type.Map.lookup_result_type, true)
		v_ptr := base_ptr(v)

		ptr := lb_internal_dynamic_map_get_ptr(p, base_ptr(addr), addr.map_.key)
		ok := lb_emit_conv(
			p,
			lb_emit_comp_against_nil(p, checker.Token_NotEq, ptr),
			checker.t_bool,
		)
		gep1 := lb_emit_struct_ep(p, v_ptr, 1)
		lb_emit_store(
			p,
			{node = gep1.node, type = checker.type_deref(gep1.type)},
			ok,
		)

		then := lb_create_block(p, "map.get.then")
		done := lb_create_block(p, "map.get.done")
		lb_emit_if(p, ok, then, done)
		lb_start_block(p, then)
		{
			// TODO(bill): mem copy it instead?
			gep0 := lb_emit_struct_ep(p, v_ptr, 0)
			value := lb_emit_conv(p, ptr, gep0.type)
			lb_emit_store(
				p,
				{node = gep0.node, type = checker.type_deref(gep0.type)},
				lb_emit_load_ptr(p, value),
			)
		}
		lb_emit_jump(p, done)
		lb_start_block(p, done)

		if checker.is_type_tuple(addr.map_.result) {
			return lb_addr_load(p, v)
		} else {
			single := lb_emit_struct_ep(p, v_ptr, 0)
			return lb_emit_load_ptr(p, single)
		}

	case lbAddr_Context:
		for &ctx_data in p.context_stack {
			if ctx_data.ctx.node == addr.node {
				ctx_data.uses += 1
				break
			}
		}
		a := lbValue {
			node = addr.node,
			type = checker.t_context_ptr,
		}

		if len(addr.ctx.sel.index) > 0 {
			b := lb_emit_deep_field_gep(p, a, addr.ctx.sel)
			return lb_emit_load_ptr(p, b)
		} else {
			return lb_emit_load_ptr(p, a)
		}

	case lbAddr_SoaVariable:
		t := checker.base_type(addr.type)
		assert(
			t.kind == checker.Type_Struct &&
			t.Struct.soa_kind != checker.StructSoa_None,
		)
		elem := lb_soa_variable_elem_type(addr)
		soa_ptr := base_ptr(addr)

		len: lbValue
		if t.Struct.soa_kind == checker.StructSoa_Fixed {
			len = lb_const_int(p, checker.t_int, i64(t.Struct.soa_count))
		} else {
			len = lb_soa_struct_len(p, soa_ptr)
		}

		_, is_const := lb_immediate_integer(p, addr.soa.index)
		bounds_check :=
			addr.soa.index_expr != nil &&
			(!is_const || t.Struct.soa_kind != checker.StructSoa_Fixed)

		if checker.is_type_array(elem) &&
		   checker.is_type_numeric(checker.base_type(elem).Array.elem) {
			// NOTE(bill): each lane of an array of numbers is a column, and the value is built from them directly: arithmetic
			// on a load of a local holding it would be done as a vector, which a loop over the elements cannot vectorize.
			// Numbers have no padding the local would have zeroed.
			if bounds_check {
				lb_emit_bounds_check(
					p,
					checker.ast_token(addr.soa.index_expr),
					addr.soa.index,
					len,
				)
			}
			res := lb_add_local_generated(p, elem, false)
			res_ptr := base_ptr(res)
			for i in 0 ..< checker.base_type(elem).Array.count {
				lane := lb_emit_load_ptr(
					p,
					lb_soa_field_elem_ptr(
						p,
						soa_ptr,
						addr.soa.column + i32(i),
						addr.soa.index,
					),
				)
				ptr := lb_emit_array_epi(p, res_ptr, int(i))
				lb_emit_store(p, {node = ptr.node, type = lane.type}, lane)
			}
			return {node = res.node, type = elem, is_address = true}
		}

		res := lb_add_local_generated(p, elem, true)
		if bounds_check {
			lb_emit_bounds_check(
				p,
				checker.ast_token(addr.soa.index_expr),
				addr.soa.index,
				len,
			)
		}

		lb_soa_load_columns(
			p,
			base_ptr(res),
			soa_ptr,
			addr.soa.column,
			addr.soa.index,
		)
		return lb_addr_load(p, res)

	case lbAddr_Swizzle:
		array_type := checker.base_type(addr.swizzle.type)
		if array_type.kind == checker.Type_SimdVector {
			vec := lb_emit_load(p, {node = addr.node, type = addr.type})
			index_count := int(addr.swizzle.count)
			if index_count == 0 do return vec

			mask: [4]u32
			for i in 0 ..< index_count {
				mask[i] = u32(addr.swizzle.indices[i])
			}
			return llvm_basic_shuffle(p, vec, mask[:index_count], addr.swizzle.type)
		}

		assert(array_type.kind == checker.Type_Array)
		res := lb_add_local_generated(p, addr.swizzle.type, false)
		ptr := lb_addr_get_ptr(p, res)
		assert(checker.is_type_pointer(ptr.type))

		src_ptr := base_ptr(addr)
		for i in 0 ..< int(addr.swizzle.count) {
			index := addr.swizzle.indices[i]
			dst := lb_emit_array_epi(p, ptr, i)
			src := lb_emit_array_epi(p, src_ptr, int(index))
			lb_emit_store(
				p,
				{node = dst.node, type = checker.type_deref(dst.type)},
				lb_emit_load_ptr(p, src),
			)
		}
		return lb_addr_load(p, res)

	case lbAddr_SwizzleSoa:
		soa_ptr := base_ptr(addr)
		lb_emit_soa_index_bounds_check(
			p,
			soa_ptr,
			addr.swizzle_soa.index,
			addr.swizzle_soa.index_expr,
		)

		// gather one component per field, no vector path like for lbAddr_Swizzle;
		res := lb_add_local_generated(p, addr.swizzle_soa.type, false)
		res_ptr := base_ptr(res)
		for index, i in addr.swizzle_soa.indices {
			src := lb_soa_field_elem_ptr(p, soa_ptr, index, addr.swizzle_soa.index)
			dst := lb_emit_array_epi(p, res_ptr, i)
			lb_emit_store(
				p,
				{node = dst.node, type = checker.type_deref(dst.type)},
				lb_emit_load_ptr(p, src),
			)
		}
		return lb_addr_load(p, res)

	case lbAddr_SwizzleLarge:
		array_type := checker.base_type(addr.swizzle_large.type)
		assert(array_type.kind == checker.Type_Array)

		res := lb_add_local_generated(p, addr.swizzle_large.type, false)
		ptr := lb_addr_get_ptr(p, res)
		assert(checker.is_type_pointer(ptr.type))

		src_ptr := base_ptr(addr)
		for index, i in addr.swizzle_large.indices {
			dst := lb_emit_array_epi(p, ptr, i)
			src := lb_emit_array_epi(p, src_ptr, int(index))
			lb_emit_store(
				p,
				{node = dst.node, type = checker.type_deref(dst.type)},
				lb_emit_load_ptr(p, src),
			)
		}
		return lb_addr_load(p, res)

	case lbAddr_Default:
	}
	assert(addr.kind == lbAddr_Default)
	return lb_emit_load(p, addr)

	base_ptr :: proc(addr: lbAddr) -> lbValue {
		return {node = addr.node, type = checker.alloc_type_pointer(addr.type)}
	}

	bitfield_const :: proc(p: ^lbProcedure, t: ^Type, bits: u64) -> lbValue {
		platform_type := checker.integer_endian_type_to_platform_type(
			checker.core_type(t),
		)
		value: lbValue
		if checker.type_size_of(platform_type) <= 8 {
			value = lb_const_int(p, platform_type, i64(bits))
		} else {
			exact :=
				checker.exact_value_u64(bits) if checker.is_type_unsigned(platform_type) else checker.exact_value_i64(i64(bits))
			value = lb_emit_const_value(p, platform_type, exact)
		}
		value.type = t
		return value
	}
}

// Odin/src/llvm_backend_general.cpp:2592-2594
lb_const_union_tag :: proc(m: ^lbModule, u, v: ^Type) -> lbValue {
	return lb_const_value(
		m,
		checker.union_tag_type(u),
		checker.exact_value_i64(checker.union_variant_index_checked(u, v)),
	)
}

// Odin/src/llvm_backend_general.cpp:2596-2621
lb_emit_union_tag_ptr :: proc(p: ^lbProcedure, u: lbValue) -> lbValue {
	t := u.type
	if !checker.is_type_pointer(t) ||
	   !checker.is_type_union(checker.type_deref(t)) {
		fmt.panicf("%s", checker.type_to_string(t))
	}
	ut := checker.type_deref(t)

	assert(!checker.is_type_union_maybe_pointer_original_alignment(ut))
	assert(!checker.is_type_union_maybe_pointer(ut))
	assert(checker.type_size_of(ut) > 0)

	tag_type := checker.union_tag_type(ut)
	tag_offset := sync.atomic_load(&checker.base_type(ut).Union.variant_block_size)
	ptr := lb_emit_conv(p, u, checker.t_u8_ptr)
	tag_ptr := lb_emit_ptr_offset(
		p,
		ptr,
		lb_const_int(p, checker.t_int, tag_offset),
	)
	return lb_emit_conv(p, tag_ptr, checker.alloc_type_pointer(tag_type))
}

// Odin/src/llvm_backend_general.cpp:2623-2627
lb_emit_union_tag_value :: proc(p: ^lbProcedure, u: lbValue) -> lbValue {
	ptr := lb_address_from_load_or_generate_local(p, u)
	tag_ptr := lb_emit_union_tag_ptr(p, ptr)
	return lb_emit_load_ptr(p, tag_ptr)
}

// Odin/src/llvm_backend_general.cpp:2630-2651
// pointer to the variant data at the start of the union
lb_emit_union_variant_ptr :: proc(
	p: ^lbProcedure,
	u: lbValue,
	variant_type: ^Type,
) -> lbValue {
	ut := checker.base_type(checker.type_deref(u.type))
	assert(ut.kind == checker.Type_Union)
	ptr_type := checker.alloc_type_pointer(variant_type)

	// constant GEPs can't have metadata,
	// lb_known_address_alignment resolves it from the global's alignment and the GEP offsets
	if ut.Union.custom_align == 0 || lb_is_const(u) {
		return lb_emit_conv(p, u, ptr_type)
	}

	// a union #align(N) can be below the variant's alignment,
	// so the ptr is a zero-offset GEP with N as its max align metadata
	// (a ptr cast wouldn't work, no instruction to put the metadata on)
	return lb_emit_ptr_with_max_alignment(
		p,
		u,
		variant_type,
		ut.Union.custom_align,
	)
}

// Odin/src/llvm_backend_general.cpp:2654-2665
lb_emit_store_union_variant_tag :: proc(
	p: ^lbProcedure,
	parent: lbValue,
	variant_type: ^Type,
) {
	t := checker.type_deref(parent.type)
	assert(checker.is_type_union(t))

	if checker.is_type_union_maybe_pointer(t) || checker.type_size_of(t) == 0 {
		// No tag needed!
	} else {
		tag_ptr := lb_emit_union_tag_ptr(p, parent)
		tag_type := checker.type_deref(tag_ptr.type)
		tag := lb_emit_const_value(
			p,
			tag_type,
			checker.exact_value_i64(
				checker.union_variant_index_checked(t, variant_type),
			),
		)
		lb_emit_store(p, {node = tag_ptr.node, type = tag_type}, tag)
	}
}

// Odin/src/llvm_backend_general.cpp:2667-2706
lb_emit_store_union_variant :: proc(
	p: ^lbProcedure,
	parent, variant: lbValue,
	variant_type: ^Type,
) {
	pt := checker.base_type(checker.type_deref(parent.type))
	assert(pt.kind == checker.Type_Union)

	if !checker.union_is_variant_of(pt, variant_type) {
		fmt.panicf(
			"%s %s",
			checker.type_to_string(pt),
			checker.type_to_string(variant_type),
		)
	}

	if pt.Union.kind == checker.UnionType_shared_nil {
		assert(checker.type_size_of(variant_type) != 0)

		if_nil := lb_create_block(p, "shared_nil.if_nil")
		if_not_nil := lb_create_block(p, "shared_nil.if_not_nil")
		done := lb_create_block(p, "shared_nil.done")

		cond_is_nil := lb_emit_comp_against_nil(p, checker.Token_CmpEq, variant)
		lb_emit_if(p, cond_is_nil, if_nil, if_not_nil)

		lb_start_block(p, if_nil)
		t := checker.type_deref(parent.type)
		lb_emit_store(p, {node = parent.node, type = t}, lb_emit_const_nil(p, t))
		lb_emit_jump(p, done)

		lb_start_block(p, if_not_nil)
		underlying := lb_emit_union_variant_ptr(p, parent, variant_type)
		lb_emit_store(p, {node = underlying.node, type = variant_type}, variant)
		lb_emit_store_union_variant_tag(p, parent, variant_type)
		lb_emit_jump(p, done)

		lb_start_block(p, done)
	} else {
		if checker.type_size_of(variant_type) == 0 {
			alignment: u32 = 1
			checker.type_size_of(pt)
			lb_mem_zero_ptr_internal(
				p,
				{node = parent.node, type = pt},
				uint(sync.atomic_load(&pt.Union.variant_block_size)),
				alignment,
				false,
			)
		} else {
			underlying := lb_emit_union_variant_ptr(p, parent, variant_type)
			lb_emit_store(p, {node = underlying.node, type = variant_type}, variant)
		}
		lb_emit_store_union_variant_tag(p, parent, variant_type)
	}
}

// Odin/src/llvm_backend_general.cpp:2717-2724
lb_enclosing_proc_decl :: proc(decl: ^checker.DeclInfo) -> ^checker.DeclInfo {
	for d := decl.parent; d != nil; d = d.parent {
		if d.proc_lit != nil {
			return d
		}
	}
	return nil
}

// Odin/src/llvm_backend_general.cpp:2726-2783
lb_local_proc_name :: proc(m: ^lbModule, decl: ^checker.DeclInfo) -> string {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	if cached := sync.atomic_load(&decl.proc_.local_proc_name); cached != nil {
		return cached^
	}

	prefix := "_proclit"
	if enclosing := lb_enclosing_proc_decl(decl); enclosing != nil {
		pe := sync.atomic_load(&enclosing.entity)
		if pe != nil &&
		   !pe.Procedure.is_anonymous &&
		   lb_enclosing_proc_decl(enclosing) == nil {
			prefix = lb_get_entity_name(m, pe)
		} else {
			prefix = lb_local_proc_name(m, enclosing)
		}
	}

	context.allocator = m.allocator
	name: string
	e := sync.atomic_load(&decl.entity)
	if e != nil && !e.Procedure.is_anonymous {
		// NOTE(bill): parent.name-guid, named by declaration position (and type, for polymorphic instances, which share it)
		pd_name :=
			e.Procedure.link_name if sync.atomic_load(&e.flags) & checker.EntityFlag_CustomLinkName != 0 else e.token.string
		guid := e.token.pos.offset
		if decl.proc_.para_poly_original != nil {
			hash := checker.type_hash_canonical_type(
				checker.proc_entity_full_type(e),
			)
			name = fmt.aprintf(
				"%s%s%s-%d-%x",
				prefix,
				ABI_PKG_NAME_SEPARATOR,
				pd_name,
				guid,
				hash,
			)
		} else {
			name = fmt.aprintf(
				"%s%s%s-%d",
				prefix,
				ABI_PKG_NAME_SEPARATOR,
				pd_name,
				guid,
			)
		}
	} else {
		// NOTE(bill): parent$anon-pkg:file:offset, named by position rather than a counter, as the order these are generated in varies
		// A literal in a specialized polymorphic signature (e.g. a parameter's default) also gets that signature's type hash,
		// as every specialization checks its own copy of it at the same position
		pos := checker.ast_token(decl.proc_lit).pos
		lit_file :=
			checker.thread_safe_get_ast_file_from_id(pos.file_id) if pos.file_id != 0 else nil
		lit_pkg, lit_name: string
		if lit_file != nil {
			lit_name = checker.path_last_element_spelled(lit_file.fullpath)
			if lit_file.pkg != nil {
				lit_pkg = lit_file.pkg.name
			}
		}
		signature := decl.proc_.enclosing_signature
		if signature != nil &&
		   signature.kind == checker.Type_Proc &&
		   signature.Proc.is_poly_specialized {
			hash := checker.type_hash_canonical_type(signature)
			name = fmt.aprintf(
				"%s$anon-%s:%s:%d-%x",
				prefix,
				lit_pkg,
				lit_name,
				pos.offset,
				hash,
			)
		} else {
			name = fmt.aprintf(
				"%s$anon-%s:%s:%d",
				prefix,
				lit_pkg,
				lit_name,
				pos.offset,
			)
		}
	}
	s := new(string, m.allocator)
	s^ = name
	sync.atomic_store(&decl.proc_.local_proc_name, s)
	return name
}

// Odin/src/llvm_backend_general.cpp:2785-2817
lb_get_entity_name :: proc(m: ^lbModule, e: ^checker.Entity) -> string {
	assert(m != nil && e != nil)
	if e.kind == checker.Entity_Procedure {
		if !e.Procedure.is_foreign &&
		   e.decl_info != nil &&
		   e.decl_info.proc_lit != nil &&
		   lb_enclosing_proc_decl(e.decl_info) != nil {
			return lb_local_proc_name(m, e.decl_info)
		}
		if e.Procedure.link_name != "" {
			// NOTE: a name given by the checker (e.g. `@(link_name)` or `foreign`), so it is set before code generation
			return e.Procedure.link_name
		}
	}
	if cached := sync.atomic_load(&e.ir_mangled_name); cached != nil {
		return cached^
	}
	if e.pkg == nil {
		return e.token.string
	}

	// NOTE: with `-use-separate-modules`, modules are generated in parallel and may name the same entity at the same time,
	// so publish the whole name at once, and leave `link_name` alone as other threads read it whilst canonicalizing names
	name := new(string, m.allocator)
	name^ = strings.to_string(
		checker.string_canonical_entity_name(m.allocator, e),
	)
	sync.atomic_store(&e.ir_mangled_name, name)
	return name^
}

// Odin/src/llvm_backend_general.cpp:3779-3785
lb_add_entity_symbol :: proc(m: ^lbModule, e: ^checker.Entity, val: lbSymbol) {
	if e != nil {
		context.allocator = m.allocator
		sync.rw_mutex_lock(&m.values_mutex)
		defer sync.rw_mutex_unlock(&m.values_mutex)
		checker.map_set(&m.values, e, val)
	}
}

lb_lookup_entity_symbol :: proc(m: ^lbModule, e: ^checker.Entity) -> (lbSymbol, bool) {
	sync.rw_mutex_shared_lock(&m.values_mutex)
	defer sync.rw_mutex_shared_unlock(&m.values_mutex)
	if found := checker.map_get(&m.values, e); found != nil do return found^, true
	return {}, false
}

lb_find_symbol_from_entity :: proc(
	m: ^lbModule,
	e: ^checker.Entity,
) -> lbSymbol {
	e := checker.strip_entity_wrapping(e)
	assert(e != nil)
	if found, ok := lb_lookup_entity_symbol(m, e); ok {
		return found
	}
	if e.kind == checker.Entity_Procedure {
		lb_lock_symbols(m)
		defer lb_unlock_symbols(m)
		if found, ok := lb_lookup_entity_symbol(m, e); ok {
			return found
		}
		use_libgcc := false
		if e.pkg == m.info.runtime_package {
			// The runtime versions reach the amd64 udivmod128 assembly template.
			switch e.Procedure.link_name {
			case "__divti3", "__udivti3", "__modti3", "__umodti3":
				use_libgcc = true
			}
		}
		p := lb_create_procedure(m, e, ignore_body = use_libgcc)
		if p == nil {
			// This is an unspecialized polymorphic procedure, which should not be codegen'd
			return {}
		}
		lb_add_entity_symbol(m, e, p.value)
		lb_enqueue_procedure(m, p)
		return p.value
	}

	fmt.panicf(
		"\n\tError in: %s, missing value '%s' in module %s\n",
		string(checker.token_pos_to_string(e.token.pos)),
		e.token.string,
		m.module_name,
	)
}

lb_add_entity_local :: proc(
	p: ^lbProcedure,
	e: ^checker.Entity,
	val: lbValue,
) {
	if e != nil {
		context.allocator = p.allocator
		checker.map_set(&p.values, e, val)
	}
}

// Odin/src/llvm_backend_general.cpp:3786-3792
lb_add_member :: proc(m: ^lbModule, name: string, val: lbSymbol) {
	if name != "" {
		sync.rw_mutex_lock(&m.values_mutex)
		defer sync.rw_mutex_unlock(&m.values_mutex)
		checker.string_map_set(&m.members, name, val)
	}
}

lb_lookup_member :: proc(m: ^lbModule, name: string) -> (lbSymbol, bool) {
	sync.rw_mutex_shared_lock(&m.values_mutex)
	defer sync.rw_mutex_shared_unlock(&m.values_mutex)
	if found := checker.string_map_get(&m.members, name); found != nil do return found^, true
	return {}, false
}

// Odin/src/llvm_backend_general.cpp:3793-3800
lb_add_procedure_value :: proc(m: ^lbModule, p: ^lbProcedure) {
	sync.rw_mutex_lock(&m.values_mutex)
	defer sync.rw_mutex_unlock(&m.values_mutex)
	checker.string_map_set(&m.procedures, p.name, p)
}

lb_lookup_procedure :: proc(m: ^lbModule, name: string) -> ^lbProcedure {
	sync.rw_mutex_shared_lock(&m.values_mutex)
	defer sync.rw_mutex_shared_unlock(&m.values_mutex)
	if found := checker.string_map_get(&m.procedures, name); found != nil do return found^
	return nil
}

// Odin/src/llvm_backend_general.cpp:4151-4186
lb_find_or_add_entity_string_ptr :: proc(
	m: ^lbModule,
	str: string,
	custom_link_section: bool,
) -> lbValue {
	backing := lb_data_string_backing(
		m,
		transmute([]u8)str,
		checker.t_u8,
		custom_link_section,
	)
	return lb_static_symbol(m, checker.t_u8_ptr, backing)
}

// Odin/src/llvm_backend_general.cpp:4188-4237
lb_find_or_add_entity_string16_ptr :: proc(
	m: ^lbModule,
	str: checker.String16,
	custom_link_section: bool,
) -> lbValue {
	backing := lb_data_string_backing(
		m,
		([^]u8)(str.text)[:2 * str.len],
		checker.t_u16,
		custom_link_section,
	)
	return lb_static_symbol(m, checker.t_u16_ptr, backing)
}

// Odin/src/llvm_backend_general.cpp:4239-4252
lb_find_or_add_entity_string :: proc(
	m: ^lbModule,
	str: string,
	custom_link_section: bool,
) -> lbValue {
	if !custom_link_section do return lb_const_string(m, str)
	image := lb_data_image(m, checker.t_string)
	lb_data_write_string(
		m,
		&image,
		0,
		transmute([]u8)str,
		checker.t_u8,
		false,
		true,
	)
	return lb_static_value(m, checker.t_string, image)
}

// Odin/src/llvm_backend_general.cpp:4254-4301
lb_find_or_add_entity_string_byte_slice_with_type :: proc(
	m: ^lbModule,
	str: string,
	slice_type: ^Type,
) -> lbValue {
	assert(checker.is_type_slice(slice_type))
	return lb_const_value(m, slice_type, checker.exact_value_string(str))
}

// Odin/src/llvm_backend_general.cpp:4303-4360
lb_find_or_add_entity_string16_slice_with_type :: proc(
	m: ^lbModule,
	str: checker.String16,
	slice_type: ^Type,
) -> lbValue {
	assert(checker.is_type_slice(slice_type))
	return lb_const_value(m, slice_type, checker.exact_value_string16(str))
}

// Odin/src/llvm_backend_general.cpp:4363-4418
lb_find_ident :: proc(
	p: ^lbProcedure,
	m: ^lbModule,
	e: ^checker.Entity,
	expr: ^checker.Ast,
) -> lbValue {
	// NOTE(bill): Bypass the stack copied variable for
	// direct parameters as there is no need for the direct load
	if sync.atomic_load(&e.flags) & checker.EntityFlag_Param != 0 {
		if found := checker.map_get(&p.direct_parameters, e); found != nil {
			return found^
		}
	}
	if found, ok := lb_lookup_entity_symbol(m, e); ok {
		// NOTE(bill): This is because pointers are already pointers in LLVM
		value := lb_emit_symbol_value(p, found)
		return value if found.kind == .Proc else lb_emit_load_ptr(p, value)
	}
	if e.kind == checker.Entity_Variable {
		return lb_addr_load(p, lb_build_addr(p, expr))
	}
	assert(e.kind == checker.Entity_Procedure)
	return lb_find_procedure_value_from_entity(m, e)
}

// Odin/src/llvm_backend_general.cpp:4421-4477
lb_find_procedure_value_from_entity :: proc(
	m: ^lbModule,
	e: ^checker.Entity,
) -> lbValue {
	// NOTE(bill): Until the modules are generated in parallel, a procedure may be referenced before it is created
	// (e.g. an @(init) procedure by the startup procedure), but after that it was missed by the frontend
	assert(e != nil && checker.is_type_proc(e.type))
	symbol := lb_find_symbol_from_entity(m, e)
	return(
		lb_emit_symbol_value(lb_curr_procedure, symbol) if symbol.type != nil else {} \
	)
}

// Odin/src/llvm_backend_general.cpp:4498-4577
lb_generate_anonymous_proc_lit :: proc(
	m: ^lbModule,
	expr: ^checker.Ast,
	parent: ^lbProcedure = nil,
) -> lbValue {
	assert(expr.kind == checker.Ast_ProcLit)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	pl := &expr.ProcLit
	e := sync.atomic_load(&pl.decl.entity)
	if e == nil {
		pos := checker.ast_token(expr).pos
		token := checker.Token {
			pos    = pos,
			kind   = checker.Token_Ident,
			string = lb_local_proc_name(m, pl.decl),
		}
		e = checker.alloc_entity_procedure(
			nil,
			token,
			checker.type_of_expr(expr),
			pl.tags,
		)
		e.file = checker.thread_safe_get_ast_file_from_id(pos.file_id)
		e.scope = e.file.scope
		e.decl_info = pl.decl
		sync.atomic_store(&e.parent_proc_decl, pl.decl.parent)
		e.Procedure.is_anonymous = true
		sync.atomic_or(&e.flags, checker.EntityFlag_ProcBodyChecked)
		sync.atomic_store(&pl.decl.entity, e)
	}
	caller := parent if parent != nil else lb_curr_procedure
	if found, ok := lb_lookup_entity_symbol(m, e); ok {
		if caller == nil {
			return lb_static_symbol(m, found.type, found)
		}
		return lb_emit_symbol_value(caller, found)
	}

	symbol := lb_find_symbol_from_entity(m, e)
	assert(symbol.type != nil)
	m.elf_procs[symbol.id].binding = .Local
	if parent != nil {
		p := lb_lookup_procedure(m, lb_get_entity_name(m, e))
		assert(p != nil)
		append(&parent.children, p)
	} else {
		lb_add_member(m, lb_get_entity_name(m, e), symbol)
	}
	if caller == nil {
		return lb_static_symbol(m, symbol.type, symbol)
	}
	return lb_emit_symbol_value(caller, symbol)
}

// Odin/src/llvm_backend_general.cpp:4580-4612
lb_add_global_generated_with_name :: proc(
	m: ^lbModule,
	type: ^Type,
	value: lbValue,
	name: string,
	entity_: ^^checker.Entity = nil,
) -> lbSymbol {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	symbol := lb_data_declare(m, type, name)
	if value.type != nil do lb_data_write_initializer(m, symbol, value)
	if entity_ != nil {
		entity_^ = checker.alloc_entity_variable(
			nil,
			checker.make_token_ident(name),
			type,
			.EntityState_Resolved,
		)
		lb_add_entity_symbol(m, entity_^, symbol)
	}
	return symbol
}

// Odin/src/llvm_backend_general.cpp:4615-4629
lb_add_global_generated_from_procedure :: proc(
	p: ^lbProcedure,
	type: ^Type,
	value: lbValue = {},
) -> lbAddr {
	// s = gb_string_appendc(s, p->module->module_name);
	// s = gb_string_appendc(s, "$");
	context.allocator = p.module.allocator
	name := fmt.aprintf("%s$ggv-%d", p.name, p.global_generated_index)
	p.global_generated_index += 1
	value := value
	if value.type != nil do value = lb_capture_static_value(p, value)
	symbol := lb_add_global_generated_with_name(p.module, type, value, name)
	return {node = lb_emit_symbol_value(p, symbol).node, type = type}
}

// Odin/src/llvm_backend_general.cpp:4633-4637
lb_find_runtime_value :: proc(m: ^lbModule, name: string) -> lbSymbol {
	hash: u32
	interned := checker.string_interner_insert(name, 0, &hash)
	e := checker.scope_lookup_current(
		m.info.runtime_package.scope,
		interned,
		hash,
	)
	return lb_find_symbol_from_entity(m, e)
}

// Odin/src/llvm_backend_general.cpp:4638-4641
lb_find_package_value :: proc(m: ^lbModule, pkg, name: string) -> lbSymbol {
	return lb_find_symbol_from_entity(
		m,
		checker.find_entity_in_pkg(m.info, pkg, name),
	)
}

// Odin/src/llvm_backend_general.cpp:4643-4646
lb_generate_local_array :: proc(
	p: ^lbProcedure,
	elem_type: ^Type,
	count: i64,
	zero_init: bool = true,
) -> lbValue {
	addr := lb_add_local_generated(
		p,
		checker.alloc_type_array(elem_type, count),
		zero_init,
	)
	return lb_addr_get_ptr(p, addr)
}

// Odin/src/llvm_backend_general.cpp:4649-4702
lb_find_value_from_entity :: proc(
	m: ^lbModule,
	e: ^checker.Entity,
) -> lbSymbol {
	return lb_find_symbol_from_entity(m, e)
}

// Odin/src/llvm_backend_general.cpp:4704-4725
lb_generate_global_array :: proc(
	m: ^lbModule,
	elem_type: ^Type,
	count: i64,
	prefix: string,
	id: i64,
) -> lbValue {
	context.allocator = m.allocator
	type := checker.alloc_type_array(elem_type, count)
	symbol := lb_data_declare(m, type, fmt.aprintf("%s%d", prefix, id))
	return lb_static_symbol(m, checker.alloc_type_pointer(type), symbol)
}

// Odin/src/llvm_backend_general.cpp:4729-4781
lb_build_cond :: proc(
	p: ^lbProcedure,
	cond: ^checker.Ast,
	true_block, false_block: ^lbBlock,
) -> lbValue {
	assert(cond != nil)
	assert(true_block != nil)
	assert(false_block != nil)

	if p.current == nil || p.current.terminated do return {}

	// Use to signal not to do compile time short circuit for consts
	no_comptime_short_circuit: lbValue

	#partial switch cond.kind {
	case .Ast_ParenExpr:
		pe := &cond.ParenExpr
		return lb_build_cond(p, pe.expr, true_block, false_block)

	case .Ast_UnaryExpr:
		ue := &cond.UnaryExpr
		if ue.op.kind == .Token_Not {
			cond_val := lb_build_cond(p, ue.expr, false_block, true_block)
			if bits, ok := lb_immediate_integer(p, cond_val); ok {
				return lb_const_int(p, cond_val.type, i64(bits == 0))
			}
			return no_comptime_short_circuit
		}

	case .Ast_BinaryExpr:
		be := &cond.BinaryExpr
		if be.op.kind == .Token_CmpAnd {
			block := lb_create_block(p, "cmp.and")
			lb_build_cond(p, be.left, block, false_block)
			build_rhs(p, block, be.right, true_block, false_block)
			return no_comptime_short_circuit
		} else if be.op.kind == .Token_CmpOr {
			block := lb_create_block(p, "cmp.or")
			lb_build_cond(p, be.left, true_block, block)
			build_rhs(p, block, be.right, true_block, false_block)
			return no_comptime_short_circuit
		}
	}

	v: lbValue
	if lb_is_expr_untyped_const(cond) {
		tv := checker.type_and_value_of_expr(cond)
		v = lb_emit_const_value(p, checker.t_llvm_bool, tv.value)
	} else {
		v = lb_build_expr(p, cond)
	}

	if p.current == nil || p.current.terminated {
		return no_comptime_short_circuit
	}

	if bits, ok := lb_immediate_integer(p, v); ok {
		if checker.base_type(v.type) == checker.t_llvm_bool {
			v = lb_const_int(p, checker.t_llvm_bool, bits & 1)
		} else {
			v = lb_const_int(p, checker.t_llvm_bool, i64(bits != 0))
		}
	} else if checker.base_type(v.type) != checker.t_llvm_bool {
		v = lb_emit_conv(p, v, checker.t_llvm_bool)
	}

	lb_emit_if(p, v, true_block, false_block)

	return v

	build_rhs :: proc(
		p: ^lbProcedure,
		block: ^lbBlock,
		right: ^checker.Ast,
		true_block, false_block: ^lbBlock,
	) {
		for pred in block.incoming {
			if pred.enabled {
				lb_start_block(p, block)
				lb_build_cond(p, right, true_block, false_block)
				break
			}
		}
	}
}
