package backend

import "../host"
import "../checker"
import "base:runtime"
import "core:fmt"
import "core:slice"
import "core:strings"
import "core:sync"

// Source: Odin/src/llvm_backend.cpp at 709b1cf51.

// 146–158. B5: driver foreign dependencies.
lb_add_foreign_library_path :: proc(m: ^lbModule, e: ^checker.Entity) {
	if e == nil {return}
	assert(e.kind == checker.Entity_LibraryName)
	assert(sync.atomic_load(&e.flags) & checker.EntityFlag_Used != 0)
	sync.mutex_lock(&m.gen.foreign_mutex)
	defer sync.mutex_unlock(&m.gen.foreign_mutex)
	if !checker.ptr_set_update(&m.gen.foreign_libraries_set, e) {
		append(&m.gen.foreign_libraries, e)
	}
}

// 160–200. B5: driver foreign dependency ordering.
foreign_library_cmp :: proc(a, b: rawptr) -> i32 {
	x, y := (^^checker.Entity)(a)^, (^^checker.Entity)(b)^
	if x == y {return 0}
	assert(
		x.kind == checker.Entity_LibraryName &&
		y.kind == checker.Entity_LibraryName,
	)
	x_index, y_index :=
		x.LibraryName.priority_index, y.LibraryName.priority_index
	if x_index != y_index {return -1 if x_index < y_index else 1}
	if x.pkg != y.pkg {
		x_order := x.pkg.order if x.pkg != nil else 0
		y_order := y.pkg.order if y.pkg != nil else 0
		if x_order != y_order {return -1 if x_order < y_order else 1}
	}
	if x.file != y.file {
		x_file :=
			checker.path_last_element_spelled(x.file.fullpath) if x.file != nil else ""
		y_file :=
			checker.path_last_element_spelled(y.file.fullpath) if y.file != nil else ""
		if cmp := strings.compare(x_file, y_file); cmp != 0 {return i32(cmp)}
	}
	if x.order_in_src != y.order_in_src {
		return -1 if x.order_in_src < y.order_in_src else 1
	}
	return x.token.pos.offset - y.token.pos.offset
}

// 234–243. B4: startup.
lb_emit_init_context :: proc(p: ^lbProcedure, addr: lbAddr) {
	assert(addr.kind == lbAddr_Context)
	assert(len(addr.ctx.sel.index) == 0)

	args: [1]lbValue
	args[0] = {
		node = addr.node,
		type = checker.t_context_ptr,
	}
	lb_emit_runtime_call(p, "__init_context", args[:])
}

// 245–270. B5: E5 implicit context parameter.
lb_push_context_onto_stack_from_implicit_parameter :: proc(
	p: ^lbProcedure,
) -> ^lbContextData {
	// make sure it has been used already
	assert(
		p.abi_context.node != 0 && p.abi_context.type == checker.t_context_ptr,
	)
	entry := lb_push_context_onto_stack(
		p,
		{node = p.abi_context.node, type = checker.t_context},
	)
	entry.scope_index = -1
	entry.uses = 1
	return entry
}

// 272–278. B4: context stack.
lb_push_context_onto_stack :: proc(
	p: ^lbProcedure,
	ctx: lbAddr,
) -> ^lbContextData {
	ctx := ctx
	ctx.kind = lbAddr_Context
	append(
		&p.context_stack,
		lbContextData{ctx = ctx, scope_index = int(p.scope_index)},
	)
	return &p.context_stack[len(p.context_stack) - 1]
}

// 281–288. B5: generated symbol naming.
lb_internal_gen_name_from_type :: proc(
	prefix: cstring,
	type: ^Type,
) -> string {
	allocator := checker.permanent_allocator()
	canonical := checker.type_to_canonical_string(
		checker.temporary_allocator(),
		type,
	)
	defer delete(canonical, checker.temporary_allocator())
	return strings.concatenate({string(prefix), "$$", canonical}, allocator)
}

// 290–423. B4: equality; union case target edges can be added after their bodies (E4).
lb_equal_proc_generate_body :: proc(m: ^lbModule, p: ^lbProcedure) {
	type := p.internal_gen_type
	pt := checker.alloc_type_pointer(type)

	lb_begin_procedure_body(p)

	lb_set_proc_local(p)
	// lb_add_attribute_to_proc(m, p->value, "readonly");

	lhs := lb_emit_conv(p, p.raw_input_parameters[0], pt)
	rhs := lb_emit_conv(p, p.raw_input_parameters[1], pt)

	block_same_ptr := lb_create_block(p, "same_ptr")
	block_diff_ptr := lb_create_block(p, "diff_ptr")

	same_ptr := lb_emit_comp(p, .Token_CmpEq, lhs, rhs)
	lb_emit_if(p, same_ptr, block_same_ptr, block_diff_ptr)
	lb_start_block(p, block_same_ptr)
	lb_emit_return(p, lb_const_int(p, checker.t_bool, 1))

	lb_start_block(p, block_diff_ptr)

	if type.kind == .Type_Struct {
		checker.type_set_offsets(type)

		block_false := lb_create_block(p, "bfalse")

		for _, i in type.Struct.fields {
			next_block := lb_create_block(p, "btrue")

			pleft := lb_emit_struct_ep(p, lhs, i32(i))
			pright := lb_emit_struct_ep(p, rhs, i32(i))
			left := lb_emit_load_ptr(p, pleft)
			right := lb_emit_load_ptr(p, pright)
			ok := lb_emit_comp(p, .Token_CmpEq, left, right)

			lb_emit_if(p, ok, next_block, block_false)

			lb_emit_jump(p, next_block)
			lb_start_block(p, next_block)
		}

		lb_emit_return(p, lb_const_int(p, checker.t_bool, 1))

		lb_start_block(p, block_false)

		lb_emit_return(p, lb_const_int(p, checker.t_bool, 0))
	} else if type.kind == .Type_Union {
		if checker.type_size_of(type) == 0 {
			lb_emit_return(p, lb_const_int(p, checker.t_bool, 1))
		} else if checker.is_type_union_maybe_pointer(type) {
			v := type.Union.variants[0]
			pv := checker.alloc_type_pointer(v)

			left := lb_emit_load_ptr(p, lb_emit_conv(p, lhs, pv))
			right := lb_emit_load_ptr(p, lb_emit_conv(p, rhs, pv))

			ok := lb_emit_comp(p, .Token_CmpEq, left, right)
			ok = lb_emit_conv(p, ok, checker.t_bool)
			lb_emit_return(p, ok)
		} else {
			block_false := lb_create_block(p, "bfalse")
			block_switch := lb_create_block(p, "bswitch")

			left_tag := lb_emit_load_ptr(p, lb_emit_union_tag_ptr(p, lhs))
			right_tag := lb_emit_load_ptr(p, lb_emit_union_tag_ptr(p, rhs))

			tag_eq := lb_emit_comp(p, .Token_CmpEq, left_tag, right_tag)
			lb_emit_if(p, tag_eq, block_switch, block_false)

			lb_start_block(p, block_switch)

			variant_count := len(type.Union.variants)
			if type.Union.kind != .UnionType_no_nil {
				variant_count += 1
			}
			cases := make(
				[dynamic]lbSwitchCase,
				0,
				variant_count,
				checker.temporary_allocator(),
			)
			defer delete(cases)

			if type.Union.kind != .UnionType_no_nil {
				case_block := lb_create_block(p, "bcase")
				lb_start_block(p, case_block)

				case_tag := lb_const_int(p, checker.union_tag_type(type), 0)

				lb_emit_return(p, lb_const_int(p, checker.t_bool, 1))

				append(&cases, lbSwitchCase{case_tag, case_block})
			}

			for v in type.Union.variants {
				case_block := lb_create_block(p, "bcase")
				lb_start_block(p, case_block)

				case_tag := lb_const_int(
					p,
					checker.union_tag_type(type),
					checker.union_variant_index_checked(type, v),
				)

				vp := checker.alloc_type_pointer(v)

				left := lb_emit_load_ptr(p, lb_emit_conv(p, lhs, vp))
				right := lb_emit_load_ptr(p, lb_emit_conv(p, rhs, vp))
				ok := lb_emit_comp(p, .Token_CmpEq, left, right)
				ok = lb_emit_conv(p, ok, checker.t_bool)

				lb_emit_return(p, ok)

				append(&cases, lbSwitchCase{case_tag, case_block})
			}

			lb_start_block(p, block_switch)
			lb_emit_switch(p, left_tag, cases[:], block_false)

			lb_start_block(p, block_false)

			lb_emit_return(p, lb_const_int(p, checker.t_bool, 0))
		}

	} else {
		left := lb_emit_load_ptr(p, lhs)
		right := lb_emit_load_ptr(p, rhs)
		ok := lb_emit_comp(p, .Token_CmpEq, left, right)
		ok = lb_emit_conv(p, ok, checker.t_bool)
		lb_emit_return(p, ok)
	}

	lb_end_procedure_body(p)
}

// 425–446. B4: equality.
lb_equal_proc_for_type :: proc(m: ^lbModule, type: ^Type) -> lbSymbol {
	type := checker.base_type(type)
	assert(checker.is_type_comparable(type))

	proc_name := lb_internal_gen_name_from_type("__$equal", type)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	if found := checker.string_map_get(&m.gen_procs, proc_name); found != nil {
		assert(found^ != nil)
		return found^.value
	}

	p := lb_create_dummy_procedure(m, proc_name, checker.t_equal_proc)
	checker.string_map_set(&m.gen_procs, proc_name, p)
	p.internal_gen_type = type
	p.generate_body = lb_equal_proc_generate_body

	// p->generate_body(m, p);
	lb_enqueue_procedure(m, p)
	return p.value
}

// 448–458. B4: hashing; E3 checker layout.
lb_simple_compare_hash :: proc(
	p: ^lbProcedure,
	type: ^Type,
	data, seed: lbValue,
) -> lbValue {
	if !checker.is_type_simple_compare(type) {
		fmt.panicf("%s", checker.type_to_string(type))
	}

	args: [3]lbValue
	args[0] = data
	args[1] = seed
	args[2] = lb_const_int(p, checker.t_int, checker.type_size_of(type))
	return lb_emit_runtime_call(
		p,
		checker.runtime_default_hasher_fixed_name(p.module.info),
		args[:],
	)
}

// 464–707. B4: hashing; preserve late union case target edges (E4).
lb_hasher_proc_for_type :: proc(m: ^lbModule, type: ^Type) -> lbSymbol {
	type := checker.core_type(type)
	if !checker.is_type_comparable(type) {
		fmt.assertf(false, "%s", strings.to_string(checker.type_to_string(type)))
	}

	pt := checker.alloc_type_pointer(type)

	proc_name := lb_internal_gen_name_from_type("__$hasher", type)
	p, created := lb_get_or_create_eager_helper(m, proc_name, checker.t_hasher_proc)
	if !created do return p.value
	lb_begin_procedure_body(p)
	defer lb_end_procedure_body(p)

	lb_set_proc_local(p)
	// lb_add_attribute_to_proc(m, p->value, "readonly");
	x := p.raw_input_parameters[0]
	y := p.raw_input_parameters[1]
	assert(x.type == checker.t_rawptr && y.type == checker.t_uintptr)
	data := x
	seed := y

	// lb_add_proc_attribute_at_index(p, 1+0, "readonly");

	if checker.is_type_simple_compare(type) {
		res := lb_simple_compare_hash(p, type, data, seed)
		lb_emit_return(p, res)
		return p.value
	}

	if type.kind == checker.Type_Struct {
		checker.type_set_offsets(type)
		data = lb_emit_conv(p, data, checker.t_u8_ptr)

		args: [2]lbValue
		for field, i in type.Struct.fields {
			assert(type.Struct.offsets != nil)
			offset := ([^]i64)(type.Struct.offsets)[i]
			field_hasher := lb_emit_symbol_value(
				p,
				lb_hasher_proc_for_type(m, field.type),
			)
			ptr := lb_emit_ptr_offset(
				p,
				data,
				lb_const_int(p, checker.t_uintptr, offset),
			)

			args[0] = ptr
			args[1] = seed
			seed = lb_emit_call_value(p, field_hasher, args[:])
		}
		lb_emit_return(p, seed)
	} else if type.kind == checker.Type_Union {
		args: [2]lbValue

		if checker.is_type_union_maybe_pointer(type) {
			v := type.Union.variants[0]
			variant_hasher := lb_emit_symbol_value(p, lb_hasher_proc_for_type(m, v))

			args[0] = data
			args[1] = seed
			res := lb_emit_call_value(p, variant_hasher, args[:])
			lb_emit_return(p, res)
			lb_start_block(p, lb_create_block(p, "bdead"))
		}

		end_block := lb_create_block(p, "bend")
		data = lb_emit_conv(p, data, pt)

		tag_ptr := lb_emit_union_tag_ptr(p, data)
		tag := lb_emit_load_ptr(p, tag_ptr)
		switch_block := p.current

		allocator := checker.temporary_allocator()
		cases := make([]lbSwitchCase, len(type.Union.variants), allocator)
		defer delete(cases, allocator)
		for v, i in type.Union.variants {
			case_block := lb_create_block(p, "bcase")
			lb_start_block(p, case_block)

			case_tag := lb_const_int(
				p,
				tag.type,
				checker.union_variant_index_checked(type, v),
			)

			variant_hasher := lb_emit_symbol_value(p, lb_hasher_proc_for_type(m, v))

			args[0] = data
			args[1] = seed
			res := lb_emit_call_value(p, variant_hasher, args[:])
			lb_emit_return(p, res)

			cases[i] = {case_tag, case_block}
		}

		lb_start_block(p, switch_block)
		lb_emit_switch(p, tag, cases, end_block)

		lb_start_block(p, end_block)
		lb_emit_return(p, seed)
	} else if type.kind == checker.Type_Array {
		pres := lb_add_local_generated(p, checker.t_uintptr, false)
		lb_addr_store(p, pres, seed)

		args: [2]lbValue
		elem_hasher := lb_emit_symbol_value(
			p,
			lb_hasher_proc_for_type(m, type.Array.elem),
		)

		loop_data := lb_loop_start(p, int(type.Array.count), checker.t_i32)

		data = lb_emit_conv(p, data, pt)

		ptr := lb_emit_array_ep(p, data, loop_data.idx)
		args[0] = ptr
		args[1] = lb_addr_load(p, pres)
		new_seed := lb_emit_call_value(p, elem_hasher, args[:])
		lb_addr_store(p, pres, new_seed)

		lb_loop_end(p, loop_data)

		res := lb_addr_load(p, pres)
		lb_emit_return(p, res)
	} else if type.kind == checker.Type_EnumeratedArray {
		res := lb_add_local_generated(p, checker.t_uintptr, false)
		lb_addr_store(p, res, seed)

		args: [2]lbValue
		elem_hasher := lb_emit_symbol_value(
			p,
			lb_hasher_proc_for_type(m, type.EnumeratedArray.elem),
		)

		loop_data := lb_loop_start(
			p,
			int(type.EnumeratedArray.count),
			checker.t_i32,
		)

		data = lb_emit_conv(p, data, pt)

		ptr := lb_emit_array_ep(p, data, loop_data.idx)
		args[0] = ptr
		args[1] = lb_addr_load(p, res)
		new_seed := lb_emit_call_value(p, elem_hasher, args[:])
		lb_addr_store(p, res, new_seed)

		lb_loop_end(p, loop_data)

		vres := lb_addr_load(p, res)
		lb_emit_return(p, vres)
	} else if type.kind == checker.Type_Matrix ||
	   type.kind == checker.Type_SimdVector {
		// NOTE: only reached when the element type is not simple compare (e.g. floats), so hash each
		// element with its own hasher, which keeps `+0` and `-0` hashing the same as they compare equal
		elem := checker.base_array_type(type)
		count: i64 = 0
		if type.kind == checker.Type_Matrix {
			// matrices have no padding between columns (rows if #row_major)
			count = checker.matrix_type_total_internal_elems(type)
		} else {
			count = type.SimdVector.count
		}

		res := lb_add_local_generated(p, checker.t_uintptr, false)
		lb_addr_store(p, res, seed)

		args: [2]lbValue
		elem_hasher := lb_emit_symbol_value(p, lb_hasher_proc_for_type(m, elem))

		loop_data := lb_loop_start(p, int(count), checker.t_i32)

		elem_ptr := lb_emit_conv(p, data, checker.alloc_type_pointer(elem))
		args[0] = lb_emit_ptr_offset(p, elem_ptr, loop_data.idx)
		args[1] = lb_addr_load(p, res)
		new_seed := lb_emit_call_value(p, elem_hasher, args[:])
		lb_addr_store(p, res, new_seed)

		lb_loop_end(p, loop_data)

		vres := lb_addr_load(p, res)
		lb_emit_return(p, vres)
	} else if checker.is_type_cstring(type) {
		args: [2]lbValue
		args[0] = data
		args[1] = seed
		res := lb_emit_runtime_call(p, "default_hasher_cstring", args[:])
		lb_emit_return(p, res)
	} else if checker.is_type_cstring16(type) || checker.is_type_string16(type) {
		// the length of these counts u16 units, not bytes
		args: [2]lbValue
		args[0] = data
		args[1] = seed
		res := lb_emit_runtime_call(
			p,
			"default_hasher_cstring16" if checker.is_type_cstring16(type) else "default_hasher_string16",
			args[:],
		)
		lb_emit_return(p, res)
	} else if checker.is_type_string(type) {
		args: [2]lbValue
		args[0] = data
		args[1] = seed
		res := lb_emit_runtime_call(p, "default_hasher_string", args[:])
		lb_emit_return(p, res)
	} else if checker.is_type_float(type) {
		ptr := lb_emit_conv(p, data, pt)
		v := lb_emit_load_ptr(p, ptr)
		v = lb_emit_conv(p, v, checker.t_f64)

		args: [2]lbValue
		args[0] = v
		args[1] = seed
		res := lb_emit_runtime_call(p, "default_hasher_f64", args[:])
		lb_emit_return(p, res)
	} else if checker.is_type_complex(type) {
		ptr := lb_emit_conv(p, data, pt)
		xp := lb_emit_struct_ep(p, ptr, 0)
		yp := lb_emit_struct_ep(p, ptr, 1)

		x := lb_emit_conv(p, lb_emit_load_ptr(p, xp), checker.t_f64)
		y := lb_emit_conv(p, lb_emit_load_ptr(p, yp), checker.t_f64)

		args: [3]lbValue
		args[0] = x
		args[1] = y
		args[2] = seed
		res := lb_emit_runtime_call(p, "default_hasher_complex128", args[:])
		lb_emit_return(p, res)
	} else if checker.is_type_quaternion(type) {
		ptr := lb_emit_conv(p, data, pt)
		xp := lb_emit_struct_ep(p, ptr, 0)
		yp := lb_emit_struct_ep(p, ptr, 1)
		zp := lb_emit_struct_ep(p, ptr, 2)
		wp := lb_emit_struct_ep(p, ptr, 3)

		x := lb_emit_conv(p, lb_emit_load_ptr(p, xp), checker.t_f64)
		y := lb_emit_conv(p, lb_emit_load_ptr(p, yp), checker.t_f64)
		z := lb_emit_conv(p, lb_emit_load_ptr(p, zp), checker.t_f64)
		w := lb_emit_conv(p, lb_emit_load_ptr(p, wp), checker.t_f64)

		args: [5]lbValue
		args[0] = x
		args[1] = y
		args[2] = z
		args[3] = w
		args[4] = seed
		res := lb_emit_runtime_call(p, "default_hasher_quaternion256", args[:])
		lb_emit_return(p, res)
	} else {
		fmt.panicf(
			"Unhandled type for hasher: %s",
			strings.to_string(checker.type_to_string(type)),
		)
	}

	return p.value
}

lb_set_proc_local :: proc(p: ^lbProcedure) {
	assert(p.value.kind == .Proc)
	lb_lock_symbols(p.module)
	defer lb_unlock_symbols(p.module)
	p.module.elf_procs[p.value.id].binding = .Local
}

lb_proc_binding :: proc(m: ^lbModule, id: u32) -> Elf_Binding {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	return m.elf_procs[id].binding
}

lb_get_or_create_eager_helper :: proc(m: ^lbModule, name: string, type: ^Type) -> (^lbProcedure, bool) {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	if found := checker.string_map_get(&m.gen_procs, name); found != nil {
		assert(found^ != nil)
		return found^, false
	}
	p := lb_create_dummy_procedure(m, name, type)
	checker.string_map_set(&m.gen_procs, name, p)
	return p, true
}

// 712–717. B4: map storage pointers and capacity mask.
lbMapKVH :: struct {
	mask: lbValue, // capacity-1
	ks:   lbValue, // ^Key
	vs:   lbValue, // ^Value
	hs:   lbValue, // ^uintptr
}

// 719–746. B4: map storage; E3 Odin field indices.
lb_map_kvh_data_static :: proc(
	p: ^lbProcedure,
	type: ^Type,
	map_: lbValue,
) -> lbMapKVH {
	// NOTE(bill): This assumes that the map has been allocated already (i.e. `data != 0`)

	one := lb_const_int(p, checker.t_uintptr, 1)

	data := lb_emit_struct_ev(p, map_, 0)
	log2_cap := lb_emit_arith(
		p,
		checker.Token_And,
		data,
		lb_const_int(p, checker.t_uintptr, runtime.MAP_CACHE_LINE_SIZE - 1),
		checker.t_uintptr,
	)
	capacity := lb_emit_arith(
		p,
		checker.Token_Shl,
		one,
		log2_cap,
		checker.t_uintptr,
	)

	res: lbMapKVH
	res.mask = lb_emit_arith(
		p,
		checker.Token_Sub,
		capacity,
		one,
		checker.t_uintptr,
	)

	ks := lb_map_data_uintptr(p, map_)
	vs := lb_map_cell_index_static(p, type.Map.key, ks, capacity)
	hs := lb_map_cell_index_static(p, type.Map.value, vs, capacity)

	res.ks = lb_emit_conv(p, ks, checker.alloc_type_pointer(type.Map.key))
	res.vs = lb_emit_conv(p, vs, checker.alloc_type_pointer(type.Map.value))
	res.hs = lb_emit_conv(p, hs, checker.alloc_type_pointer(checker.t_uintptr))

	return res
}

// 749–891. B4: map lookup; E4 marks "loop" as a loop header (790).
lb_map_get_proc_for_type :: proc(m: ^lbModule, type: ^Type) -> lbSymbol {
	assert(!checker.build_context.dynamic_map_calls)
	type := checker.base_type(type)
	assert(type.kind == checker.Type_Map)

	proc_name := lb_internal_gen_name_from_type("__$map_get", type)
	p, created := lb_get_or_create_eager_helper(m, proc_name, checker.t_map_get_proc)
	if !created do return p.value

	p.internal_gen_type = type

	lb_begin_procedure_body(p)
	defer lb_end_procedure_body(p)

	map_ptr := p.raw_input_parameters[0]
	h := p.raw_input_parameters[1]
	key_ptr := p.raw_input_parameters[2]

	loop_block := lb_create_block(p, "loop", is_loop = true)
	hash_block := lb_create_block(p, "hash")
	key_compare_block := lb_create_block(p, "key_compare")
	empty_block := lb_create_block(p, "empty")
	probe_block := lb_create_block(p, "probe")
	increment_block := lb_create_block(p, "increment")
	value_block := lb_create_block(p, "value")
	nil_block := lb_create_block(p, "nil")

	map_ptr = lb_emit_conv(p, map_ptr, checker.t_raw_map_ptr)
	map_ := lb_emit_load_ptr(p, map_ptr)
	length := lb_map_len(p, map_)

	lb_emit_if(
		p,
		lb_emit_comp(
			p,
			checker.Token_CmpEq,
			length,
			lb_const_int(p, checker.t_int, 0),
		),
		nil_block,
		hash_block,
	)
	lb_start_block(p, hash_block)

	key_ptr = lb_emit_conv(p, key_ptr, checker.alloc_type_pointer(type.Map.key))
	key := lb_emit_load_ptr(p, key_ptr)

	pos := lb_add_local_generated(p, checker.t_uintptr, false)
	distance := lb_add_local_generated(p, checker.t_uintptr, true)

	// NOTE(bill): length != 0, so the map has been allocated
	kvh := lb_map_kvh_data_static(p, type, map_)
	mask := kvh.mask
	ks := kvh.ks
	vs := kvh.vs
	hs := kvh.hs

	lb_addr_store(
		p,
		pos,
		lb_emit_arith(p, checker.Token_And, h, mask, checker.t_uintptr),
	)

	zero_uintptr := lb_const_int(p, checker.t_uintptr, 0)
	one_uintptr := lb_const_int(p, checker.t_uintptr, 1)

	lb_emit_jump(p, loop_block)
	lb_start_block(p, loop_block)

	element_hash := lb_emit_load_ptr(
		p,
		lb_emit_ptr_offset(p, hs, lb_addr_load(p, pos)),
	)

	// `h` is never empty nor a tombstone, so check for a match first
	lb_emit_if(
		p,
		lb_emit_comp(p, checker.Token_CmpEq, element_hash, h),
		key_compare_block,
		empty_block,
	)

	lb_start_block(p, empty_block)
	lb_emit_if(
		p,
		lb_emit_comp(p, checker.Token_CmpEq, element_hash, zero_uintptr),
		nil_block,
		probe_block,
	)

	lb_start_block(p, probe_block)
	{
		probe_distance := lb_emit_arith(
			p,
			checker.Token_Sub,
			lb_addr_load(p, pos),
			element_hash,
			checker.t_uintptr,
		)
		probe_distance = lb_emit_arith(
			p,
			checker.Token_And,
			probe_distance,
			mask,
			checker.t_uintptr,
		)

		cond := lb_emit_comp(
			p,
			checker.Token_Gt,
			lb_addr_load(p, distance),
			probe_distance,
		)
		lb_emit_if(p, cond, nil_block, increment_block)
	}

	lb_start_block(p, key_compare_block)
	{
		element_key := lb_map_cell_index_static(
			p,
			type.Map.key,
			ks,
			lb_addr_load(p, pos),
		)
		element_key = lb_emit_conv(p, element_key, ks.type)

		cond := lb_emit_comp(
			p,
			checker.Token_CmpEq,
			lb_emit_load_ptr(p, element_key),
			key,
		)
		lb_emit_if(p, cond, value_block, increment_block)
	}

	lb_start_block(p, value_block)
	{
		element_value := lb_map_cell_index_static(
			p,
			type.Map.value,
			vs,
			lb_addr_load(p, pos),
		)
		element_value = lb_emit_conv(p, element_value, checker.t_rawptr)
		lb_emit_return(p, element_value)
	}

	lb_start_block(p, increment_block)
	{
		pp := lb_addr_load(p, pos)
		pp = lb_emit_arith(
			p,
			checker.Token_Add,
			pp,
			one_uintptr,
			checker.t_uintptr,
		)
		pp = lb_emit_arith(p, checker.Token_And, pp, mask, checker.t_uintptr)
		lb_addr_store(p, pos, pp)
		lb_emit_increment(p, lb_addr_get_ptr(p, distance))
	}
	lb_emit_jump(p, loop_block)

	lb_start_block(p, nil_block)
	{
		res := lb_const_int(p, checker.t_rawptr, 0)
		lb_emit_return(p, res)
	}

	return p.value
}

// gb_internal void lb_debug_print(lbProcedure *p, String const &str) {
// 	auto args = array_make<lbValue>(heap_allocator(), 1);
// 	args[0] = lb_const_string(p->module, str);
// 	lb_emit_runtime_call(p, "print_string", args);
// }

// 899–1214. B4: map insertion; E4 marks "slot-loop", "scan-loop", and "swap-loop"
// as loop headers (1030, 1116, 1138).
lb_map_set_proc_for_type :: proc(m: ^lbModule, type: ^Type) -> lbSymbol {
	assert(!checker.build_context.dynamic_map_calls)
	type := checker.base_type(type)
	assert(type.kind == checker.Type_Map)

	proc_name := lb_internal_gen_name_from_type("__$map_set", type)
	p, created := lb_get_or_create_eager_helper(m, proc_name, checker.t_map_set_proc)
	if !created do return p.value
	lb_begin_procedure_body(p)
	defer lb_end_procedure_body(p)

	lb_set_proc_local(p)

	map_ptr := p.raw_input_parameters[0]
	hash_param := p.raw_input_parameters[1]
	key_ptr := p.raw_input_parameters[2]
	value_ptr := p.raw_input_parameters[3]
	location_ptr := lb_procedure_abi_param(
		p,
		4,
		checker.t_source_code_location_ptr,
	)

	map_ptr = lb_emit_conv(p, map_ptr, checker.alloc_type_pointer(type))
	key_ptr = lb_emit_conv(p, key_ptr, checker.alloc_type_pointer(type.Map.key))

	hash_addr := lb_add_local_generated(p, checker.t_uintptr, false)
	lb_addr_store(p, hash_addr, hash_param)

	////
	found_ptr: lbValue
	{
		map_get_proc := lb_emit_symbol_value(p, lb_map_get_proc_for_type(m, type))

		args: [3]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
		args[1] = lb_addr_load(p, hash_addr)
		args[2] = key_ptr

		found_ptr = lb_emit_call_value(p, map_get_proc, args[:])
	}

	found_block := lb_create_block(p, "found")
	check_grow_block := lb_create_block(p, "check-grow")
	grow_fail_block := lb_create_block(p, "grow-fail")
	insert_block := lb_create_block(p, "insert")
	check_has_grown_block := lb_create_block(p, "check-has-grown")
	rehash_block := lb_create_block(p, "rehash")

	// NOTE(bill): Unoptimized builds always insert through the runtime, keeping the code for each map type small
	slot_block: ^lbBlock
	if checker.build_context.optimization_level >=
	   i32(checker.OptimizationLevel_Size) {
		slot_block = lb_create_block(p, "slot")
	}

	lb_emit_if(
		p,
		lb_emit_comp_against_nil(p, checker.Token_NotEq, found_ptr),
		found_block,
		check_grow_block,
	)
	lb_start_block(p, found_block)
	{
		lb_mem_copy_non_overlapping(
			p,
			found_ptr,
			value_ptr,
			lb_const_int(p, checker.t_int, checker.type_size_of(type.Map.value)),
		)
		lb_emit_return(p, lb_emit_conv(p, found_ptr, checker.t_rawptr))
	}
	lb_start_block(p, check_grow_block)

	map_info := lb_emit_symbol_value(p, lb_gen_map_info_ptr(p.module, type))

	{
		args: [3]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
		args[1] = map_info
		args[2] = lb_emit_load_ptr(p, location_ptr)
		grow_err_and_has_grown := lb_emit_runtime_call(
			p,
			"__dynamic_map_check_grow",
			args[:],
		)
		grow_err := lb_emit_struct_ev(p, grow_err_and_has_grown, 0)
		has_grown := lb_emit_struct_ev(p, grow_err_and_has_grown, 1)

		lb_emit_if(
			p,
			lb_emit_comp_against_nil(p, checker.Token_NotEq, grow_err),
			grow_fail_block,
			check_has_grown_block,
		)

		lb_start_block(p, grow_fail_block)
		lb_emit_return(p, lb_const_int(p, checker.t_rawptr, 0))

		lb_start_block(p, check_has_grown_block)

		lb_emit_if(
			p,
			has_grown,
			rehash_block,
			slot_block if slot_block != nil else insert_block,
		)
		lb_start_block(p, rehash_block)
		key := lb_emit_load_ptr(p, key_ptr)
		new_hash := lb_gen_map_key_hash(p, map_ptr, key, nil)
		lb_addr_store(p, hash_addr, new_hash)
		lb_emit_jump(p, insert_block)
	}

	if slot_block != nil {
		slot_loop_block := lb_create_block(p, "slot-loop", is_loop = true)
		slot_used_block := lb_create_block(p, "slot-used")
		slot_probe_block := lb_create_block(p, "slot-probe")
		slot_next_block := lb_create_block(p, "slot-next")
		place_block := lb_create_block(p, "place")
		scan_block := lb_create_block(p, "scan")
		displace_block := lb_create_block(p, "displace")

		lb_start_block(p, slot_block)

		map_ := lb_emit_load_ptr(
			p,
			lb_emit_conv(p, map_ptr, checker.t_raw_map_ptr),
		)
		kvh := lb_map_kvh_data_static(p, type, map_)
		h := lb_addr_load(p, hash_addr)

		zero_uintptr := lb_const_int(p, checker.t_uintptr, 0)
		tombstone_mask := lb_const_int(
			p,
			checker.t_uintptr,
			transmute(i64)(u64(1) <<
				uint(8 * checker.type_size_of(checker.t_uintptr) - 1)),
		)
		key_size := lb_const_int(
			p,
			checker.t_int,
			checker.type_size_of(type.Map.key),
		)
		value_size := lb_const_int(
			p,
			checker.t_int,
			checker.type_size_of(type.Map.value),
		)

		hash_ptr_at :: proc(p: ^lbProcedure, hs, slot: lbValue) -> lbAddr {
			ptr := lb_emit_ptr_offset(p, hs, slot)
			return {node = ptr.node, type = checker.t_uintptr}
		}
		is_empty :: proc(p: ^lbProcedure, hash, zero_uintptr: lbValue) -> lbValue {
			return lb_emit_comp(p, checker.Token_CmpEq, hash, zero_uintptr)
		}
		is_tombstone :: proc(
			p: ^lbProcedure,
			hash, tombstone_mask, zero_uintptr: lbValue,
		) -> lbValue {
			return lb_emit_comp(
				p,
				checker.Token_NotEq,
				lb_emit_arith(
					p,
					checker.Token_And,
					hash,
					tombstone_mask,
					checker.t_uintptr,
				),
				zero_uintptr,
			)
		}
		// map_probe_distance inlined
		probe_distance_of :: proc(
			p: ^lbProcedure,
			hash, slot, mask: lbValue,
		) -> lbValue {
			return lb_emit_arith(
				p,
				checker.Token_And,
				lb_emit_arith(p, checker.Token_Sub, slot, hash, checker.t_uintptr),
				mask,
				checker.t_uintptr,
			)
		}
		next_slot :: proc(p: ^lbProcedure, slot: lbAddr, mask: lbValue) {
			next := lb_emit_arith(
				p,
				checker.Token_Add,
				lb_addr_load(p, slot),
				lb_const_int(p, checker.t_uintptr, 1),
				checker.t_uintptr,
			)
			lb_addr_store(
				p,
				slot,
				lb_emit_arith(p, checker.Token_And, next, mask, checker.t_uintptr),
			)
		}

		pos := lb_add_local_generated(p, checker.t_uintptr, false)
		distance := lb_add_local_generated(p, checker.t_uintptr, true)
		lb_addr_store(
			p,
			pos,
			lb_emit_arith(p, checker.Token_And, h, kvh.mask, checker.t_uintptr),
		)

		lb_emit_jump(p, slot_loop_block)
		lb_start_block(p, slot_loop_block)

		element_hash := lb_emit_load(
			p,
			hash_ptr_at(p, kvh.hs, lb_addr_load(p, pos)),
		)

		lb_emit_if(
			p,
			is_empty(p, element_hash, zero_uintptr),
			place_block,
			slot_used_block,
		)

		lb_start_block(p, slot_used_block)
		lb_emit_if(
			p,
			is_tombstone(p, element_hash, tombstone_mask, zero_uintptr),
			insert_block,
			slot_probe_block,
		)

		lb_start_block(p, slot_probe_block)
		{
			probe_distance := probe_distance_of(
				p,
				element_hash,
				lb_addr_load(p, pos),
				kvh.mask,
			)
			lb_emit_if(
				p,
				lb_emit_comp(
					p,
					checker.Token_Gt,
					lb_addr_load(p, distance),
					probe_distance,
				),
				scan_block,
				slot_next_block,
			)
		}

		lb_start_block(p, slot_next_block)
		{
			next_slot(p, pos, kvh.mask)
			lb_emit_increment(p, lb_addr_get_ptr(p, distance))
			lb_emit_jump(p, slot_loop_block)
		}

		lb_start_block(p, place_block)
		{
			slot := lb_addr_load(p, pos)
			key_dst := lb_map_cell_index_static(p, type.Map.key, kvh.ks, slot)
			value_dst := lb_map_cell_index_static(p, type.Map.value, kvh.vs, slot)
			lb_mem_copy_non_overlapping(p, key_dst, key_ptr, key_size)
			lb_mem_copy_non_overlapping(p, value_dst, value_ptr, value_size)
			lb_emit_store(p, hash_ptr_at(p, kvh.hs, slot), h)

			lb_emit_increment(p, lb_map_len_ptr(p, map_ptr))

			lb_emit_return(p, lb_emit_conv(p, value_dst, checker.t_rawptr))
		}

		// NOTE(bill): The entry takes over this slot.
		// If no tombstone comes before the next empty slot, do what map_insert_hash_dynamic` does without them:
		// carry each displaced entry on to the next slot whose entry it is poorer than, until an empty slot
		lb_start_block(p, scan_block)
		{
			scan_loop_block := lb_create_block(p, "scan-loop", is_loop = true)
			scan_used_block := lb_create_block(p, "scan-used")
			scan_next_block := lb_create_block(p, "scan-next")

			scan := lb_add_local_generated(p, checker.t_uintptr, false)
			lb_addr_store(p, scan, lb_addr_load(p, pos))

			lb_emit_jump(p, scan_loop_block)
			lb_start_block(p, scan_loop_block)
			scan_hash := lb_emit_load(
				p,
				hash_ptr_at(p, kvh.hs, lb_addr_load(p, scan)),
			)
			lb_emit_if(
				p,
				is_empty(p, scan_hash, zero_uintptr),
				displace_block,
				scan_used_block,
			)

			lb_start_block(p, scan_used_block)
			lb_emit_if(
				p,
				is_tombstone(p, scan_hash, tombstone_mask, zero_uintptr),
				insert_block,
				scan_next_block,
			)

			lb_start_block(p, scan_next_block)
			next_slot(p, scan, kvh.mask)
			lb_emit_jump(p, scan_loop_block)
		}

		lb_start_block(p, displace_block)
		{
			swap_loop_block := lb_create_block(p, "swap-loop", is_loop = true)
			swap_probe_block := lb_create_block(p, "swap-probe")
			swap_block := lb_create_block(p, "swap")
			swap_next_block := lb_create_block(p, "swap-next")
			swap_place_block := lb_create_block(p, "swap-place")

			value_dst := lb_map_cell_index_static(
				p,
				type.Map.value,
				kvh.vs,
				lb_addr_load(p, pos),
			)

			carried_key := lb_add_local_generated(p, type.Map.key, false)
			carried_value := lb_add_local_generated(p, type.Map.value, false)
			carried_hash := lb_add_local_generated(p, checker.t_uintptr, false)
			temp_key := lb_add_local_generated(p, type.Map.key, false)
			temp_value := lb_add_local_generated(p, type.Map.value, false)
			lb_mem_copy_non_overlapping(
				p,
				lb_addr_get_ptr(p, carried_key),
				key_ptr,
				key_size,
			)
			lb_mem_copy_non_overlapping(
				p,
				lb_addr_get_ptr(p, carried_value),
				value_ptr,
				value_size,
			)
			lb_addr_store(p, carried_hash, h)

			swap_memory :: proc(p: ^lbProcedure, a, b, temp, size: lbValue) {
				lb_mem_copy_non_overlapping(p, temp, a, size)
				lb_mem_copy_non_overlapping(p, a, b, size)
				lb_mem_copy_non_overlapping(p, b, temp, size)
			}

			lb_emit_jump(p, swap_loop_block)
			lb_start_block(p, swap_loop_block)
			slot := lb_addr_load(p, pos)
			key_cell := lb_map_cell_index_static(p, type.Map.key, kvh.ks, slot)
			value_cell := lb_map_cell_index_static(p, type.Map.value, kvh.vs, slot)
			slot_hash := lb_emit_load(p, hash_ptr_at(p, kvh.hs, slot))
			lb_emit_if(
				p,
				is_empty(p, slot_hash, zero_uintptr),
				swap_place_block,
				swap_probe_block,
			)

			lb_start_block(p, swap_probe_block)
			probe_distance := probe_distance_of(p, slot_hash, slot, kvh.mask)
			lb_emit_if(
				p,
				lb_emit_comp(
					p,
					checker.Token_Gt,
					lb_addr_load(p, distance),
					probe_distance,
				),
				swap_block,
				swap_next_block,
			)

			lb_start_block(p, swap_block)
			swap_memory(
				p,
				key_cell,
				lb_addr_get_ptr(p, carried_key),
				lb_addr_get_ptr(p, temp_key),
				key_size,
			)
			swap_memory(
				p,
				value_cell,
				lb_addr_get_ptr(p, carried_value),
				lb_addr_get_ptr(p, temp_value),
				value_size,
			)
			lb_emit_store(
				p,
				hash_ptr_at(p, kvh.hs, slot),
				lb_addr_load(p, carried_hash),
			)
			lb_addr_store(p, carried_hash, slot_hash)
			lb_addr_store(p, distance, probe_distance)
			lb_emit_jump(p, swap_next_block)

			lb_start_block(p, swap_next_block)
			next_slot(p, pos, kvh.mask)
			lb_emit_increment(p, lb_addr_get_ptr(p, distance))
			lb_emit_jump(p, swap_loop_block)

			lb_start_block(p, swap_place_block)
			lb_mem_copy_non_overlapping(
				p,
				key_cell,
				lb_addr_get_ptr(p, carried_key),
				key_size,
			)
			lb_mem_copy_non_overlapping(
				p,
				value_cell,
				lb_addr_get_ptr(p, carried_value),
				value_size,
			)
			lb_emit_store(
				p,
				hash_ptr_at(p, kvh.hs, slot),
				lb_addr_load(p, carried_hash),
			)

			lb_emit_increment(p, lb_map_len_ptr(p, map_ptr))

			lb_emit_return(p, lb_emit_conv(p, value_dst, checker.t_rawptr))
		}
	}

	lb_start_block(p, insert_block)
	{
		args: [5]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
		args[1] = map_info
		args[2] = lb_addr_load(p, hash_addr)
		args[3] = lb_emit_conv(p, key_ptr, checker.t_uintptr)
		args[4] = lb_emit_conv(p, value_ptr, checker.t_uintptr)

		result := lb_emit_runtime_call(p, "map_insert_hash_dynamic", args[:])

		lb_emit_increment(p, lb_map_len_ptr(p, map_ptr))

		lb_emit_return(p, lb_emit_conv(p, result, checker.t_rawptr))
	}

	return p.value
}

// 1216–1240. B5: E3 layout and E6 static data.
// A read-only table of the element size of each field of an #soa type, for intrinsics.type_soa_field_sizes
lb_gen_soa_field_sizes_ptr :: proc(m: ^lbModule, type: ^Type) -> lbValue {
	context.allocator = m.allocator
	hash := checker.type_hash_canonical_type(type)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	symbol := checker.map_get(&m.soa_field_sizes_map, hash)
	if symbol != nil do return lb_static_symbol(m, checker.alloc_type_pointer(symbol.type), symbol^)
	soa := checker.base_type(type)
	count := checker.soa_field_count(soa)
	table_type := checker.alloc_type_array(checker.t_int, i64(count))
	table := lb_data_declare(
		m,
		table_type,
		lb_internal_gen_name_from_type("ggv$soa_field_sizes", type),
	)
	image := lb_data_image(m, table_type)
	for i in 0 ..< int(count) {
		column := checker.base_type(soa.Struct.fields[i].type)
		elem :=
			column.Array.elem if column.kind == .Type_Array else column.MultiPointer.elem
		lb_data_write_bits(&image, 8 * i, 8, u128(checker.type_size_of(elem)))
	}
	lb_data_set_image(m, table, image)
	checker.map_set(&m.soa_field_sizes_map, hash, table)
	return lb_static_symbol(m, checker.alloc_type_pointer(table_type), table)
}

// 1242–1265. B5: E3 layout and E6 static data.
lb_gen_map_cell_info_ptr :: proc(m: ^lbModule, type: ^Type) -> lbValue {
	context.allocator = m.allocator
	hash := checker.type_hash_canonical_type(type)
	cell_type := checker.t_map_cell_info
	ptr_type := checker.alloc_type_pointer(cell_type)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	if symbol := checker.map_get(&m.map_cell_info_map, hash); symbol != nil do return lb_static_symbol(m, ptr_type, symbol^)

	size, count: i64
	checker.map_cell_size_and_len(type, &size, &count)
	values := [4]i64 {
		checker.type_size_of(type),
		checker.type_align_of(type),
		size,
		count,
	}
	image := lb_data_image(m, cell_type)
	for bits, i in values {
		offset := checker.type_offset_of(cell_type, i64(i))
		lb_data_write_bits(&image, int(offset), 8, u128(bits))
	}
	cell := lb_data_declare(
		m,
		cell_type,
		lb_internal_gen_name_from_type("ggv$map_cell_info", type),
	)
	lb_data_set_image(m, cell, image)
	checker.map_set(&m.map_cell_info_map, hash, cell)
	return lb_static_symbol(m, ptr_type, cell)
}

// 1266–1295. B5: E6 static data with equality and hasher symbol relocations.
lb_gen_map_info_ptr :: proc(m: ^lbModule, map_type: ^Type) -> lbSymbol {
	context.allocator = m.allocator
	map_type := checker.base_type(map_type)
	assert(map_type.kind == .Type_Map)
	hash := checker.type_hash_canonical_type(map_type)
	lb_lock_symbols(m)
	if symbol := checker.map_get(&m.map_info_map, hash); symbol != nil {
		result := symbol^
		lb_unlock_symbols(m)
		return result
	}

	type := checker.t_map_info
	result := lb_data_declare(
		m,
		type,
		lb_internal_gen_name_from_type("ggv$map_info", map_type),
	)
	// Publish the symbol before lowering the hasher, which can request it again.
	checker.map_set(&m.map_info_map, hash, result)
	lb_unlock_symbols(m)

	key_cell := lb_gen_map_cell_info_ptr(m, map_type.Map.key)
	value_cell := lb_gen_map_cell_info_ptr(m, map_type.Map.value)
	hasher := lb_hasher_proc_for_type(m, map_type.Map.key)
	equal := lb_equal_proc_for_type(m, map_type.Map.key)
	image := lb_data_image(m, type)
	lb_data_copy_image(
		&image,
		int(checker.type_offset_of(type, 0)),
		key_cell.static_value.image,
	)
	lb_data_copy_image(
		&image,
		int(checker.type_offset_of(type, 1)),
		value_cell.static_value.image,
	)
	lb_data_write_reloc(&image, int(checker.type_offset_of(type, 2)), hasher)
	lb_data_write_reloc(&image, int(checker.type_offset_of(type, 3)), equal)
	lb_data_set_image(m, result, image)
	return result
}

// 1297–1342. B4: pinned implementation has constant hashing disabled.
lb_const_hash :: proc(m: ^lbModule, key: lbValue, key_type: ^Type) -> lbValue {
	// TODO(bill): THIS IS BROKEN! THIS NEEDS FIXING :P
	// TODO(bill): other const hash types
	return {}
}

// 1344–1374. B4: E2 map key and address materialization.
lb_gen_map_key_hash :: proc(
	p: ^lbProcedure,
	map_ptr, key: lbValue,
	key_ptr_: ^lbValue,
) -> lbValue {
	key_type := checker.base_type(checker.type_deref(map_ptr.type)).Map.key

	real_key := lb_emit_conv(p, key, key_type)

	key_ptr := lb_address_from_load_or_generate_local(p, real_key)
	key_ptr = lb_emit_conv(p, key_ptr, checker.t_rawptr)

	if key_ptr_ != nil {
		key_ptr_^ = key_ptr
	}

	hashed_key := lb_const_hash(p.module, real_key, key_type)
	if hashed_key.node == 0 {
		hasher := lb_emit_symbol_value(
			p,
			lb_hasher_proc_for_type(p.module, key_type),
		)

		seed: lbValue
		{
			args: [1]lbValue
			args[0] = lb_map_data_uintptr(p, lb_emit_load_ptr(p, map_ptr))
			seed = lb_emit_runtime_call(p, "map_seed_from_map_data", args[:])
		}

		args: [2]lbValue
		args[0] = key_ptr
		args[1] = seed
		hashed_key = lb_emit_call_value(p, hasher, args[:])
	}

	return hashed_key
}

// 1376–1405. B4: dynamic map lookup.
lb_internal_dynamic_map_get_ptr :: proc(
	p: ^lbProcedure,
	map_ptr, key: lbValue,
) -> lbValue {
	map_type := checker.base_type(checker.type_deref(map_ptr.type))
	assert(map_type.kind == checker.Type_Map)

	ptr: lbValue
	key_ptr: lbValue
	hash := lb_gen_map_key_hash(p, map_ptr, key, &key_ptr)

	if checker.build_context.dynamic_map_calls {
		args: [4]lbValue
		args[0] = lb_emit_transmute(p, map_ptr, checker.t_raw_map_ptr)
		args[1] = lb_emit_symbol_value(p, lb_gen_map_info_ptr(p.module, map_type))
		args[2] = hash
		args[3] = key_ptr

		ptr = lb_emit_runtime_call(p, "__dynamic_map_get", args[:])
	} else {
		map_get_proc := lb_emit_symbol_value(
			p,
			lb_map_get_proc_for_type(p.module, map_type),
		)

		args: [3]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
		args[1] = hash
		args[2] = key_ptr

		ptr = lb_emit_call_value(p, map_get_proc, args[:])
	}
	return lb_emit_conv(p, ptr, checker.alloc_type_pointer(map_type.Map.value))
}

// 1407–1441. B4: dynamic map insertion.
lb_internal_dynamic_map_set :: proc(
	p: ^lbProcedure,
	map_ptr: lbValue,
	map_type: ^Type,
	map_key, map_value: lbValue,
	node: ^checker.Ast,
) {
	map_type := checker.base_type(map_type)
	assert(map_type.kind == checker.Type_Map)

	key_ptr: lbValue
	hash := lb_gen_map_key_hash(p, map_ptr, map_key, &key_ptr)

	v := lb_emit_conv(p, map_value, map_type.Map.value)
	value_ptr := lb_address_from_load_or_generate_local(p, v)

	if checker.build_context.dynamic_map_calls {
		args: [6]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_raw_map_ptr)
		args[1] = lb_emit_symbol_value(p, lb_gen_map_info_ptr(p.module, map_type))
		args[2] = hash
		args[3] = lb_emit_conv(p, key_ptr, checker.t_rawptr)
		args[4] = lb_emit_conv(p, value_ptr, checker.t_rawptr)
		args[5] = lb_emit_source_code_location_as_global(p, node)
		lb_emit_runtime_call(p, "__dynamic_map_set", args[:])
	} else {
		map_set_proc := lb_emit_symbol_value(
			p,
			lb_map_set_proc_for_type(p.module, map_type),
		)

		args: [5]lbValue
		args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
		args[1] = hash
		args[2] = lb_emit_conv(p, key_ptr, checker.t_rawptr)
		args[3] = lb_emit_conv(p, value_ptr, checker.t_rawptr)
		args[4] = lb_emit_source_code_location_as_global(p, node)

		lb_emit_call_value(p, map_set_proc, args[:])
	}
}

// 1443–1457. B4: dynamic map reservation.
lb_dynamic_map_reserve :: proc(
	p: ^lbProcedure,
	map_ptr: lbValue,
	capacity: int,
	pos: checker.TokenPos,
) -> lbValue {
	proc_name: string
	if p.entity != nil {
		proc_name = p.entity.token.string
	}

	args: [4]lbValue
	args[0] = lb_emit_conv(p, map_ptr, checker.t_rawptr)
	args[1] = lb_emit_symbol_value(
		p,
		lb_gen_map_info_ptr(p.module, checker.type_deref(map_ptr.type)),
	)
	args[2] = lb_const_int(p, checker.t_uint, i64(capacity))
	args[3] = lb_emit_source_code_location_as_global(p, proc_name, pos)
	return lb_emit_runtime_call(p, "__dynamic_map_reserve", args[:])
}

// 2354–2432. B5: E2/E6 globals and initialization.
lb_init_global_var :: proc(
	m: ^lbModule,
	p: ^lbProcedure,
	e: ^checker.Entity,
	init_expr: ^checker.Ast,
	var: ^lbGlobalVariable,
) -> bool {
	if init_expr == nil || var.is_initialized do return true
	init := lb_build_expr(p, init_expr)
	if p.current == nil || p.current.terminated do return false
	dst := lb_emit_symbol_value(p, var.var)
	tav := checker.type_and_value_of_expr(init_expr)
	// NOTE: 'any' literals or 'any's that point to other variables can be handled by the generic path
	if checker.is_type_any(e.type) &&
	   !checker.is_type_any(init.type) &&
	   tav.mode != .Addressing_Variable {
		// NOTE(bill): Edge case for 'any' type
		type := checker.default_type(init.type)
		backing := lb_add_global_generated_from_procedure(p, type)
		lb_addr_store(p, backing, init)
		data := lb_emit_struct_ep(p, dst, 0)
		ti := lb_emit_struct_ep(p, dst, 1)
		lb_emit_store(
			p,
			{node = data.node, type = checker.t_rawptr},
			lb_emit_conv(p, lb_addr_get_ptr(p, backing), checker.t_rawptr),
		)
		lb_emit_store(
			p,
			{node = ti.node, type = checker.t_typeid},
			lb_const_int(p, checker.t_typeid, i64(lb_typeid(type))),
		)
	} else {
		size := checker.type_size_of(e.type)
		if size >= 4 * 1024 {
			checker.warning(
				init_expr,
				"[Possible Code Generation Issue] Non-constant initialization is large (%d bytes), and might cause problems with LLVM",
				size,
			)
		}
		lb_addr_store(
			p,
			{node = dst.node, type = e.type},
			lb_emit_conv(p, init, e.type),
		)
	}
	var.is_initialized = true
	if checker.build_context.disable_non_constant_globals {
		checker.error(
			e.token,
			"Non-constant initialization of a global variable is disallowed with '-disable_non_constant_globals'",
		)
	}
	return false
}

// 2435–2441. B5: driver distinguishes static from runtime initialization.
lb_global_variable_has_constant_init :: proc(
	e: ^checker.Entity,
	decl: ^checker.DeclInfo,
) -> bool {
	if decl.init_expr == nil do return false
	tav := checker.type_and_value_of_expr(decl.init_expr)
	if !checker.is_type_any(e.type) && tav.mode != .Addressing_Invalid && tav.value.kind != .ExactValue_Invalid do return true
	return tav.type != nil && checker.is_type_untyped_nil(tav.type)
}

// 2443–2575. B5: E3/E6 global data layout and symbol binding.
lb_create_global_variable :: proc(m: ^lbModule, var: ^lbGlobalVariable) {
	context.allocator = m.allocator
	e := sync.atomic_load(&var.decl.entity)
	is_foreign, is_export := e.Variable.is_foreign, e.Variable.is_export
	// Every model is lowered as local-exec: the symbol must be defined in the
	// executable, which a foreign one may not be.
	thread_local := e.Variable.thread_local_model != ""
	if thread_local && is_foreign {
		// Drops the frontend's printed warnings so that only this error is printed.
		if checker.errors_already_printed do checker.print_all_errors()
		checker.error(
			e.token,
			"Thread-local storage is not supported by this backend for foreign variables: '%s' is @(thread_local)",
			e.token.string,
		)
	}
	name := lb_get_entity_name(m, e)
	binding: Elf_Binding = .Local
	if is_foreign {
		binding = .Undefined
		lb_add_foreign_library_path(m, e.Variable.foreign_library)
	} else if is_export {
		binding = .Global
	}
	if existing, found := lb_lookup_member(m, name); found {
		assert(
			existing.kind == .Data &&
			m.elf_data[existing.id].binding == .Undefined &&
			is_foreign,
		)
		assert(m.elf_data[existing.id].thread_local == thread_local)
		var.var = existing
		var.var.type = e.type
	} else {
		var.var = lb_data_declare(
			m,
			e.type,
			name,
			binding,
			thread_local = thread_local,
		)
		if !is_foreign {
			item := &m.elf_data[var.var.id]
			item.align = max(item.align, int(e.Variable.custom_align))
		}
		lb_add_member(m, name, var.var)
	}
	lb_add_entity_symbol(m, e, var.var)
}

// 2577–2592. B4: startup.
lb_create_startup_procedure :: proc(
	m: ^lbModule,
	name: string,
) -> ^lbProcedure {
	proc_type := checker.alloc_type_proc(
		nil,
		nil,
		0,
		nil,
		0,
		false,
		checker.ProcCC_Odin,
	)

	p := lb_create_dummy_procedure(m, name, proc_type)
	p.is_startup = true

	// Make sure shared libraries call their own runtime startup on Linux.
	assert(p.value.kind == .Proc)
	m.elf_procs[p.value.id].binding = .Local
	return p
}

// 2594–2606. B4: runtime initialization in checker order.
// The true at 2600 means LLVM append, so use an ordinary (non-loop) E4 block.
lb_global_init_procedure_generate_body :: proc(m: ^lbModule, p: ^lbProcedure) {
	lb_begin_procedure_body(p)

	for var in p.global_variables {
		lb_init_global_var(m, p, sync.atomic_load(&var.decl.entity), var.decl.init_expr, var)

		next := lb_create_block(p, "global.init")
		lb_emit_jump(p, next)
		lb_start_block(p, next)
	}

	lb_end_procedure_body(p)
}

// 2608–2629. B4: startup.
// A global is initialized by the module it is defined in, so each run of the init order
// within one module gets its own procedure, and the startup calls them in that order.
lb_add_global_variable_to_initialize :: proc(
	m: ^lbModule,
	var: ^lbGlobalVariable,
) {
	assert(!m.prelude_done)
	gen := m.gen
	p: ^lbProcedure
	if len(gen.global_init_procedures) != 0 {
		p = gen.global_init_procedures[len(gen.global_init_procedures) - 1]
	}
	if p == nil || p.module != m {
		name := checker.gb_string_make(
			checker.permanent_allocator(),
			LB_STARTUP_RUNTIME_PROC_NAME,
		)
		name = checker.gb_string_append_fmt(
			name,
			"$%d",
			len(gen.global_init_procedures),
		)

		p = lb_create_startup_procedure(m, strings.to_string(name))
		p.global_variables.allocator = checker.heap_allocator()
		p.generate_body = lb_global_init_procedure_generate_body

		context.allocator = m.allocator
		checker.string_map_set(&m.gen_procs, p.name, p)
		lb_enqueue_procedure(m, p)
		append(&gen.global_init_procedures, p)
	}
	append(&p.global_variables, var)
}

// 2631–2658. B4: startup; Objective-C parameter and call are excluded.
lb_create_startup_runtime :: proc(main_module: ^lbModule) -> ^lbProcedure { 	// Startup Runtime
	p := lb_create_startup_procedure(main_module, LB_STARTUP_RUNTIME_PROC_NAME)
	lb_begin_procedure_body(p)

	for init in main_module.gen.global_init_procedures {
		assert(init.module == main_module)
		value := lb_emit_symbol_value(p, init.value)
		lb_emit_call_value(
			p,
			value,
			{},
			checker.ProcInlining_none,
			checker.ProcTailing_none,
		)
	}

	for e in main_module.gen.info.init_procedures {
		value := lb_emit_symbol_value(
			p,
			lb_find_symbol_from_entity(main_module, e),
		)
		lb_emit_call_value(
			p,
			value,
			{},
			checker.ProcInlining_none,
			checker.ProcTailing_none,
		)
	}

	lb_end_procedure_body(p)
	return p
}

// 2660–2688. B4: cleanup.
lb_create_cleanup_runtime :: proc(main_module: ^lbModule) -> ^lbProcedure { 	// Cleanup Runtime
	proc_type := checker.alloc_type_proc(
		nil,
		nil,
		0,
		nil,
		0,
		false,
		checker.ProcCC_Odin,
	)

	p := lb_create_dummy_procedure(
		main_module,
		LB_CLEANUP_RUNTIME_PROC_NAME,
		proc_type,
	)
	p.is_startup = true

	// Make sure shared libraries call their own runtime cleanup on Linux.
	assert(p.value.kind == .Proc)
	main_module.elf_procs[p.value.id].binding = .Local

	lb_begin_procedure_body(p)

	info := main_module.gen.info
	for e in info.fini_procedures {
		value := lb_emit_symbol_value(
			p,
			lb_find_symbol_from_entity(main_module, e),
		)
		lb_emit_call_value(
			p,
			value,
			{},
			checker.ProcInlining_none,
			checker.ProcTailing_none,
		)
	}

	lb_end_procedure_body(p)
	return p
}

// 2691–2703. B5: driver procedure registration; keep the serial work.
lb_generate_procedures_and_types_per_module :: proc(data: rawptr) -> int {
	m := cast(^lbModule)data
	for e in m.global_procedures_to_create {
		lb_find_symbol_from_entity(m, e)
	}
	return 0
}

// 2705–2724. B5: driver and name-mangling order.
llvm_global_entity_cmp :: proc(a, b: rawptr) -> i32 {
	x, y := (^^checker.Entity)(a)^, (^^checker.Entity)(b)^
	if x == y {return 0}
	if x.kind != y.kind {return i32(x.kind) - i32(y.kind)}
	if cmp := checker.token_pos_cmp(x.token.pos, y.token.pos); cmp != 0 {
		return cmp
	}
	// NOTE(bill): polymorphic instances share their declaration's token,
	// so order them by their type, otherwise their order (and every name numbered after them)
	// follows the checking order
	return lb_entity_type_cmp(x, y)
}

// 2728–2818. B5: driver selects reachable procedures and types.
lb_create_global_procedures_and_types :: proc(
	gen: ^lbGenerator,
	info: ^checker.CheckerInfo,
	do_threading: bool,
) {
	assert(!do_threading)
	m := &gen.default_module
	for e in info.entities {
		// NOTE(bill): Handled above as it requires a specific load order
		if e.kind != checker.Entity_Procedure {
			continue
		}
		if sync.atomic_load(&e.scope.flags) & checker.ScopeFlag_File == 0 &&
		   sync.atomic_load(&e.flags) & checker.EntityFlag_PolyConstArg == 0 {
			continue
		}
		// NOTE(bill): Nothing depends upon it so doesn't need to be built
		if sync.atomic_load(&e.min_dep_count) == 0 {
			continue
		}
		if e.pkg == info.runtime_package && e.Procedure.link_name == "main" {
			continue
		}
		if e.Procedure.is_foreign && e.Procedure.is_objc_impl_or_import {
			continue
		}
		append(&m.global_procedures_to_create, e)
	}
	slice.sort_by(
		m.global_procedures_to_create[:],
		proc(a, b: ^checker.Entity) -> bool {
			a, b := a, b
			return llvm_global_entity_cmp(&a, &b) < 0
		},
	)
	lb_generate_procedures_and_types_per_module(m)
}

// 3100–3112. B5: driver generates globals, E6 type info and procedure bodies.
lb_generate_procedures_worker_proc :: proc(data: rawptr) -> int {
	return lb_generate_queued_procedures_worker_proc(data)
}

// 3114–3137. B5: driver initial generation pass.
lb_generate_procedures :: proc(gen: ^lbGenerator, do_threading: bool) {
	assert(!do_threading)
	lb_generate_procedures_worker_proc(&gen.default_module)
}

// 3139–3145. B5: driver generates pending procedure bodies in the serial pass.
lb_generate_queued_procedures_worker_proc :: proc(data: rawptr) -> int {
	m := cast(^lbModule)data
	if len(dev_first_procs) != 0 {
		// Only the selected procedures are counted, not the startup code lowered before them.
		if dev_only_procs && m.backend_pool.show_stats do lb_clear_worker_stats(m.backend_pool)
		lowered := 0
		seen := make(map[^lbProcedure]bool, 16, m.allocator)
		// Rescan so matches queued while lowering others are picked up too.
		for found := true; found; {
			found = false
			for j := 0; j < len(m.procedures_to_generate); j += 1 {
				p := m.procedures_to_generate[j]
				if p in seen || !lb_dev_first_matches(p.name) do continue
				seen[p] = true
				lb_generate_procedure(m, p)
				lowered += 1
				found = true
			}
		}
		if dev_only_procs && lowered != 0 {
			// The coordinator reports and exits without writing an object.
			m.dev_only_lowered = lowered
			clear(&m.procedures_to_generate)
			return 0
		}
	}
	i := 0
	for i < len(m.procedures_to_generate) {
		p := m.procedures_to_generate[i]
		i += 1
		lb_generate_procedure(m, p)
	}
	clear(&m.procedures_to_generate)
	return 0
}

// 3147–3161. B5: driver drains generated procedure queue.
lb_generate_queued_procedures :: proc(gen: ^lbGenerator, do_threading: bool) {
	assert(!do_threading)
	lb_generate_queued_procedures_worker_proc(&gen.default_module)
}

// 3322–3333. B5: driver forced foreign imports.
lb_add_foreign_library_paths :: proc(gen: ^lbGenerator) {
	m := &gen.default_module
	for e in m.info.required_foreign_imports_through_force {
		lb_add_foreign_library_path(m, e)
	}
	slice.sort_by(gen.foreign_libraries[:], proc(a, b: ^checker.Entity) -> bool {
		a, b := a, b
		return foreign_library_cmp(&a, &b) < 0
	})
}

// 3401–3573. B4: Linux amd64 main wrapper; E5 C ABI prologue, E2 args backing.
lb_create_main_procedure :: proc(
	m: ^lbModule,
	startup_runtime, cleanup_runtime: ^lbProcedure,
) -> ^lbProcedure {
	params := checker.alloc_type_tuple()
	results := checker.alloc_type_tuple()
	t_argv := checker.alloc_type_pointer(checker.t_cstring)

	params.Tuple.variables = make(
		[]^checker.Entity,
		2,
		checker.permanent_allocator(),
	)
	params.Tuple.variables[0] = checker.alloc_entity_param(
		nil,
		checker.make_token_ident("argc"),
		checker.t_i32,
		false,
		true,
	)
	params.Tuple.variables[1] = checker.alloc_entity_param(
		nil,
		checker.make_token_ident("argv"),
		t_argv,
		false,
		true,
	)

	results.Tuple.variables = make(
		[]^checker.Entity,
		1,
		checker.permanent_allocator(),
	)
	results.Tuple.variables[0] = checker.alloc_entity_param(
		nil,
		checker.blank_token,
		checker.t_i32,
		false,
		true,
	)

	proc_type := checker.alloc_type_proc(
		nil,
		params,
		len(params.Tuple.variables),
		results,
		len(results.Tuple.variables),
		false,
		checker.ProcCC_CDecl,
	)

	p := lb_create_dummy_procedure(m, "main", proc_type)
	p.is_startup = true

	lb_begin_procedure_body(p)

	{
		// initialize `runtime.args__`
		argc := p.raw_input_parameters[0]
		argv := p.raw_input_parameters[1]
		argc = lb_emit_conv(p, argc, checker.t_int)

		t_args := checker.alloc_type_slice(checker.type_deref(t_argv))
		args := lb_add_local_generated(p, t_args, false)
		lb_fill_slice(p, args, argv, argc)
		e := checker.scope_lookup_current(
			p.module.info.runtime_package.scope,
			checker.string_interner_insert("args__"),
		)
		rt_args := lb_emit_symbol_value(p, lb_find_symbol_from_entity(p.module, e))
		lb_emit_store_union_variant(p, rt_args, lb_addr_load(p, args), t_args)
	}

	startup_runtime_value := lb_emit_symbol_value(p, startup_runtime.value)
	lb_emit_call_value(
		p,
		startup_runtime_value,
		{},
		checker.ProcInlining_none,
		checker.ProcTailing_none,
	)

	if m.info.entry_point != nil {
		entry_point := lb_emit_symbol_value(
			p,
			lb_find_symbol_from_entity(m, m.info.entry_point),
		)
		lb_emit_call_value(
			p,
			entry_point,
			{},
			checker.ProcInlining_no_inline,
			checker.ProcTailing_none,
		)
	}

	cleanup_runtime_value := lb_emit_symbol_value(p, cleanup_runtime.value)
	lb_emit_call_value(
		p,
		cleanup_runtime_value,
		{},
		checker.ProcInlining_none,
		checker.ProcTailing_none,
	)
	lb_emit_return(p, lb_const_int(p, checker.t_i32, 0))

	lb_end_procedure_body(p)

	assert(p.value.kind == .Proc)
	m.elf_procs[p.value.id].binding = .Global
	return p
}

// Odin/src/llvm_backend.cpp:3579-3597
lb_no_alias_data_pointers :: proc(e: ^checker.Entity) -> u32 {
	if e.kind != checker.Entity_Variable {
		return 0
	}
	if sync.atomic_load(&e.flags) & checker.EntityFlag_NoAlias == 0 {
		return 0
	}
	if !checker.is_type_no_alias_data(e.type) {
		return 0
	}
	if e.token.string == "" || checker.is_blank_ident(e.token) {
		return 0
	}

	if checker.is_type_soa_struct(e.type) {
		return u32(checker.soa_field_count(e.type))
	}
	return 1
}

// 3721–3751. B5: driver dispatches checked and generated procedure bodies.
lb_generate_procedure :: proc(m: ^lbModule, p: ^lbProcedure) {
	if p.is_done || p.is_foreign {
		return
	}
	context.allocator = m.allocator
	// Build Procedure
	if p.body != nil {
		lb_begin_procedure_body(p)
		if p.entity != nil &&
		   p.entity.pkg == m.info.runtime_package &&
		   p.entity.token.string == "cstring_len" {
			// The runtime's optimized scan needs simd_min, which is unsupported.
			arg := p.raw_input_parameters[0]
			non_nil := lb_create_block(p, "cstring.non_nil")
			is_nil := lb_create_block(p, "cstring.nil")
			lb_emit_if(p, lb_emit_compare_zero(p, .Ne, arg), non_nil, is_nil)
			lb_start_block(p, is_nil)
			lb_emit_return(p, lb_const_int(p, checker.t_int, 0))
			lb_start_block(p, non_nil)
			args := [1]lbValue{arg}
			lb_emit_return(
				p,
				lb_emit_c_scalar_call(p, "strlen", args[:], checker.t_int),
			)
		} else if p.entity != nil &&
		   p.entity.Procedure.has_instrumentation &&
		   m.info.instrumentation_enter_entity != nil &&
		   m.info.instrumentation_exit_entity != nil {
			// The callbacks take the caller's return address.
			lb_emit_unsupported(
				p,
				.Return_Address,
				p.entity.token.pos,
				"procedure instrumentation",
			)
		} else {
			lb_build_stmt(p, p.body)
		}
		lb_end_procedure_body(p)
	} else if p.generate_body != nil {
		p.generate_body(m, p)
	}
	p.is_done = true
	sync.mutex_lock(&m.generated_procedures_mutex)
	defer sync.mutex_unlock(&m.generated_procedures_mutex)
	append(&m.generated_procedures, p)
}

// 3784–4578. B5: single-module Linux amd64 driver and E6 RTTI allocation.
lb_generate_code :: proc(gen: ^lbGenerator) -> bool {
	m := &gen.default_module
	pool := m.backend_pool
	begin: host.Tick
	if pool.profile do begin = host.tick_now()
	prelude(gen)
	if pool.threads > 1 {
		// Only the selected procedures are counted, not the startup code the prelude lowered.
		if dev_only_procs && pool.show_stats do lb_clear_worker_stats(pool)
		if pool.profile do pool.work_begin = host.tick_now()
		lb_backend_run_stage(pool, lb_backend_run_worklist, m)
		if pool.profile do pool.timing.lowering = host.tick_since(pool.work_begin)
		m.dev_only_lowered = pool.worklist.first_done
		assert(pool.worklist.only_first || len(pool.worklist.awaiting_parent) == 0)
	} else if pool.profile {
		pool.timing.lowering = host.tick_since(begin)
	}
	if m.dev_only_lowered != 0 {
		host.eprintfln("odinc2: lowered %d matching procedures; no object written", m.dev_only_lowered)
		if pool.show_stats do lb_log_worker_stats(pool)
		host.api->exit(0)
	}
	if .Inline in m.abi_opt_flags do lb_inline_and_optimize(m)
	lb_add_foreign_library_paths(gen)
	ok := lb_report_unsupported(m)
	return ok && !checker.any_errors()

	prelude :: proc(gen: ^lbGenerator) {
		m := &gen.default_module
		pool := m.backend_pool
		if len(pool.workers) != 0 {
			lb_backend_worker = &pool.workers[checker.current_thread_index()]
		}
		defer lb_backend_worker = nil
		begin: host.Tick
		if pool.profile do begin = host.tick_now()
		lb_register_module_globals(m)
		lb_create_global_procedures_and_types(gen, gen.info, false)

		// Add type info data
		// GB_ASSERT_MSG(info->minimum_dependency_type_info_index_map.count == info->type_info_types.count, "%tu vs %tu", info->minimum_dependency_type_info_index_map.count, info->type_info_types.count);
		// isize max_type_info_count = info->minimum_dependency_type_info_index_map.count+1;
		// IMPORTANT NOTE(bill): As LLVM does not have a union type, an array of unions cannot be initialized
		// at compile time without cheating in some way. This means to emulate an array of unions is to use
		// a giant packed struct of "corrected" data types.
		// Type info member buffer
		// NOTE(bill): Removes need for heap allocation by making it global memory
		// for each module which defines type info entries
		// bit_sizes and bit_offsets
		// `lb_setup_type_info_data` sets its initializer
		lb_initialize_module_data(m)

		if !checker.build_context.no_entry_point {
			gen.startup_runtime = lb_create_startup_runtime(m)
			gen.cleanup_runtime = lb_create_cleanup_runtime(m)
			lb_create_main_procedure(m, gen.startup_runtime, gen.cleanup_runtime)
		}
		m.prelude_done = true
		if pool.threads == 1 {
			if pool.profile do pool.timing.prelude = host.tick_since(begin)
			lb_generate_procedures(gen, false)
		} else {
			lb_worklist_init(m)
			if pool.profile do pool.timing.prelude = host.tick_since(begin)
		}
	}
}
