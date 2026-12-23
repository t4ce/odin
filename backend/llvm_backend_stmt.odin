package backend

import "../checker"
import "base:runtime"
import "core:fmt"
import "core:math/bits"
import "core:slice"
import "core:strings"
import "core:sync"
import "core:unicode/utf8"

// Odin/src/llvm_backend_stmt.cpp:1-3
LB_ENABLE_BASIC_RVO :: true // `return call()`
LB_ENABLE_DECLARATION_RVO :: true // `x := call()`
// #define LB_ENABLE_ADVANCED_RVO    build_context.enable_rvo // `x = call()`

// Odin/src/llvm_backend_stmt.cpp:6-21
// NOTE(bill): Orders entities by their canonical type
lb_entity_type_cmp :: proc(x: ^checker.Entity, y: ^checker.Entity) -> i32 {
	xt := checker.proc_entity_full_type(x)
	yt := checker.proc_entity_full_type(y)
	if xt == yt || xt == nil || yt == nil {
		return 0
	}
	hx := checker.type_hash_canonical_type(xt)
	hy := checker.type_hash_canonical_type(yt)
	if hx != hy {
		return -1 if hx < hy else +1
	}
	// NOTE(bill): Polymorphic instances share their declaration's token, so this is what tells them apart deterministically
	return checker.string_compare(
		checker.type_to_canonical_string(checker.temporary_allocator(), xt),
		checker.type_to_canonical_string(checker.temporary_allocator(), yt),
	)
}

// Odin/src/llvm_backend_stmt.cpp:23-25
lb_polymorphic_instance_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	return lb_entity_type_cmp((^^checker.Entity)(a)^, (^^checker.Entity)(b)^)
}

// Odin/src/llvm_backend_stmt.cpp:32-67
// NOTE(bill): @RVO Check if a call expression returns by sret with a return type matching dst_type.
// Reports whether the call is eligible for copy elision.
lb_call_sret_eligible :: proc(
	p: ^lbProcedure,
	call_expr: ^checker.Ast,
	dst_type: ^Type,
) -> bool {
	assert(call_expr.kind == .Ast_CallExpr)
	if call_expr.CallExpr.optional_ok_one do return false
	proc_expr := checker.unparen_expr(call_expr.CallExpr.proc_)
	tv := checker.type_and_value_of_expr(proc_expr)
	if tv.mode == .Addressing_Type || tv.mode == .Addressing_Builtin do return false

	e := checker.entity_of_node(proc_expr)
	if e != nil {
		if e.kind == .Entity_AsmTemplate do return false
		if e.kind == .Entity_Procedure && e.Procedure.is_objc_impl_or_import do return false
		if checker.entity_has_deferred_procedure(e) do return false
	}
	pt := checker.base_type(tv.type)
	if pt == nil || pt.kind != .Type_Proc || pt.Proc.results == nil do return false
	if !checker.are_types_identical(dst_type, checker.reduce_tuple_to_single_type(pt.Proc.results)) do return false

	abi := lb_abi_function_type_cached(pt, p.module)
	return abi.result.kind == .Pointer && abi.unsupported == nil
}

// Odin/src/llvm_backend_stmt.cpp:72-168
// NOTE(bill): @RVO `sret` scan for `x := call(); ...; return x` pattern.
// When matched, `x` alloca will be the sret pointer itself, eliminating
// the copy from `x` to the sret buffer on return.
lb_scan_for_sret_rvo :: proc(p: ^lbProcedure) {
	if p.body == nil || p.body.kind != .Ast_BlockStmt || p.return_ptr.node == 0 do return
	pt := &checker.base_type(p.type).Proc
	if pt.result_count != 1 do return

	stmts := p.body.BlockStmt.stmts
	if len(stmts) < 2 do return
	last := stmts[len(stmts) - 1]
	if last.kind != .Ast_ReturnStmt || len(last.ReturnStmt.results) != 1 do return

	ret_expr := checker.unparen_expr(last.ReturnStmt.results[0])
	if ret_expr.kind != .Ast_Ident do return
	e := checker.entity_of_node(ret_expr)
	if e == nil || e.kind != .Entity_Variable do return
	if sync.atomic_load(&e.flags) & checker.EntityFlag_Static != 0 do return
	if !checker.are_types_identical(e.type, p.return_ptr.type) do return

	#reverse for stmt in stmts[:len(stmts) - 1] {
		#partial switch stmt.kind {
		case .Ast_ValueDecl:
			vd := &stmt.ValueDecl
			if !vd.is_mutable do continue
			for name in vd.names {
				if checker.entity_of_node(name) != e do continue

				if len(vd.names) == 1 &&
				   len(vd.values) == 1 &&
				   e.Variable.custom_align == 0 {
					rhs := checker.unparen_expr(vd.values[0])
					if rhs.kind == .Ast_CallExpr &&
					   lb_call_sret_eligible(p, rhs, e.type) {
						p.sret_rvo_entity = e
					}
				}
				return
			}
		case .Ast_ExprStmt:
		case .Ast_AssignStmt:
			for lhs in stmt.AssignStmt.lhs {
				l := checker.unparen_expr(lhs)
				if l.kind == .Ast_Ident && checker.entity_of_node(l) == e do return
			}
		case:
			return
		}
	}
}

// Odin/src/llvm_backend_stmt.cpp:170-274
lb_build_constant_value_decl :: proc(
	p: ^lbProcedure,
	vd: ^checker.AstValueDecl,
) {
	if vd == nil || vd.is_mutable {
		return
	}

	for ident in vd.names {
		assert(ident.kind == checker.Ast_Ident)
		e := checker.entity_of_node(ident)
		assert(e != nil)
		if e.kind != checker.Entity_TypeName {
			continue
		}

		polymorphic_struct := false
		if e.type != nil && e.kind == checker.Entity_TypeName {
			bt := checker.base_type(e.type)
			if bt.kind == checker.Type_Struct {
				polymorphic_struct = bt.Struct.is_polymorphic
			}
		}

		if !polymorphic_struct &&
		   sync.atomic_load_explicit(&e.min_dep_count, .Relaxed) == 0 {
			continue
		}

		if sync.atomic_load(&e.ir_mangled_name) != nil {
			// NOTE(bill): Already set
			continue
		}

		name := lb_get_entity_name(p.module, e)
		_ = name
	}

	for ident, i in vd.names {
		assert(ident.kind == checker.Ast_Ident)
		e := checker.entity_of_node(ident)
		assert(e != nil)
		if e.kind != checker.Entity_Procedure {
			continue
		}
		assert(vd.values[i] != nil)

		value := checker.unparen_expr(vd.values[i])
		if value.kind != checker.Ast_ProcLit {
			continue // It's an alias
		}

		decl := checker.decl_info_of_entity(e)
		assert(decl.proc_lit.kind == checker.Ast_ProcLit)
		pl := &decl.proc_lit.ProcLit
		if pl.body != nil {
			gpd := e.Procedure.gen_procs
			if gpd != nil {
				checker.rw_mutex_shared_lock(&gpd.mutex)
				// NOTE)bill):: build the instances by type, not in the order they were instantiated, which varies
				procs := make(
					[]^checker.Entity,
					len(gpd.procs),
					checker.temporary_allocator(),
				)
				copy(procs, gpd.procs[:])
				checker.rw_mutex_shared_unlock(&gpd.mutex)
				slice.sort_by(procs, proc(a, b: ^checker.Entity) -> bool {
					return lb_entity_type_cmp(a, b) < 0
				})
				for e in procs {
					if sync.atomic_load_explicit(&e.min_dep_count, .Relaxed) == 0 {
						continue
					}
					d := checker.decl_info_of_entity(e)
					lb_build_nested_proc(p, &d.proc_lit.ProcLit, e)
				}
				delete(procs, checker.temporary_allocator())
			} else {
				lb_build_nested_proc(p, pl, e)
			}
		} else {
			m := p.module
			lb_lock_symbols(m)
			defer lb_unlock_symbols(m)

			// FFI - Foreign function interace
			original_name := e.token.string
			name := original_name

			if e.Procedure.is_foreign {
				lb_add_foreign_library_path(p.module, e.Procedure.foreign_library)
			}

			if len(e.Procedure.link_name) > 0 {
				name = e.Procedure.link_name
			}

			if prev_value, found := lb_lookup_member(m, name); found {
				// NOTE(bill): Don't do mutliple declarations in the IR
				lb_add_entity_symbol(m, e, prev_value)
				continue
			}

			if e.Procedure.link_name == "" do e.Procedure.link_name = name

			nested_proc := lb_create_procedure(p.module, e)
			value := nested_proc.value

			lb_enqueue_procedure(m, nested_proc)
			append(&p.children, nested_proc)
			lb_add_member(m, name, value)
		}
	}
}

// Odin/src/llvm_backend_stmt.cpp:277-292
lb_build_stmt_list :: proc(p: ^lbProcedure, stmts: []^checker.Ast) {
	for stmt in stmts {
		#partial switch stmt.kind {
		case checker.Ast_ValueDecl:
			lb_build_constant_value_decl(p, &stmt.ValueDecl)
		case checker.Ast_ForeignBlockDecl:
			fb := &stmt.ForeignBlockDecl
			assert(fb.body.kind == checker.Ast_BlockStmt)
			block := &fb.body.BlockStmt
			lb_build_stmt_list(p, block.stmts)
		}
	}
	for stmt in stmts {
		lb_build_stmt(p, stmt)
	}
}

// Odin/src/llvm_backend_stmt.cpp:296-309
lb_lookup_branch_blocks :: proc(
	p: ^lbProcedure,
	ident: ^checker.Ast,
) -> lbBranchBlocks {
	assert(ident.kind == checker.Ast_Ident)
	e := checker.entity_of_node(ident)
	assert(e.kind == checker.Entity_Label)
	for b in p.branch_blocks {
		if b.label == e.Label.node {
			return b
		}
	}
	panic("Unreachable")
}

// Odin/src/llvm_backend_stmt.cpp:311-336
lb_push_target_list :: proc(
	p: ^lbProcedure,
	label: ^checker.Ast,
	break_, continue_, fallthrough_: ^lbBlock,
) -> ^lbTargetList {
	tl := checker.permanent_alloc_item(lbTargetList)
	tl.prev = p.target_list
	tl.break_ = break_
	tl.continue_ = continue_
	tl.fallthrough_ = fallthrough_
	p.target_list = tl

	if label != nil { 	// Set label blocks
		assert(label.kind == checker.Ast_Label)
		for &b in p.branch_blocks {
			assert(b.label != nil && label != nil)
			assert(b.label.kind == checker.Ast_Label)
			if b.label == label {
				b.break_ = break_
				b.continue_ = continue_
				return tl
			}
		}
		panic("Unreachable")
	}
	return tl
}

// Odin/src/llvm_backend_stmt.cpp:338-340
lb_pop_target_list :: proc(p: ^lbProcedure) {
	p.target_list = p.target_list.prev
}

// Odin/src/llvm_backend_stmt.cpp:346-383
// NOTE: lifetime_scope=true means that this scope ends exactly where
// lb_close_scope is called for it, which is what makes it safe to mark
// named locals with llvm.lifetime.start/llvm.lifetime.end;
// (it is NOT true for the scope a loop statement opens for its own variables)
lb_open_scope :: proc(
	p: ^lbProcedure,
	s: ^checker.Scope,
	lifetime_scope := false,
) {
	assert(s != nil)
	p.curr_scope = s
	p.scope_index += 1
	append(&p.scope_stack, s)
}

// Odin/src/llvm_backend_stmt.cpp:385-408
lb_close_scope :: proc(
	p: ^lbProcedure,
	kind: lbDeferExitKind,
	block: ^lbBlock,
	node: ^checker.Ast,
	pop_stack := true,
) {
	lb_emit_defer_stmts(p, kind, block, node)
	assert(p.scope_index > 0)

	// NOTE(bill): Remove `context`s made in that scope
	for len(p.context_stack) > 0 {
		ctx := &p.context_stack[len(p.context_stack) - 1]
		if ctx.scope_index >= int(p.scope_index) {
			pop(&p.context_stack)
		} else {
			break
		}
	}

	if p.curr_scope != nil {
		p.curr_scope = p.curr_scope.parent
	}

	p.scope_index -= 1
	pop(&p.scope_stack)
}

// Odin/src/llvm_backend_stmt.cpp:410-429
lb_build_when_stmt :: proc(p: ^lbProcedure, ws: ^checker.AstWhenStmt) {
	tv := checker.type_and_value_of_expr(ws.cond)
	assert(checker.is_type_boolean(tv.type))
	assert(tv.value.kind == checker.ExactValue_Bool)
	if tv.value.value_bool {
		lb_build_stmt_list(p, ws.body.BlockStmt.stmts)
	} else if ws.else_stmt != nil {
		#partial switch ws.else_stmt.kind {
		case checker.Ast_BlockStmt:
			lb_build_stmt_list(p, ws.else_stmt.BlockStmt.stmts)
		case checker.Ast_WhenStmt:
			lb_build_when_stmt(p, &ws.else_stmt.WhenStmt)
		case:
			panic("Invalid 'else' statement in 'when' statement")
		}
	}
}

// Odin/src/llvm_backend_stmt.cpp:433-598
lb_build_range_indexed :: proc(
	p: ^lbProcedure,
	expr: lbValue,
	val_type: ^Type,
	count_ptr: lbValue,
	val_, idx_: ^lbValue,
	loop_, done_: ^^lbBlock,
	is_reverse: bool,
	unroll_count: i64 = 0,
	soa_elem: ^lbAddr = nil,
) {
	// when ranging over an #soa element rather than an array, expr is unused, there being no array
	// to point at, so expr_type (the [N]T being ranged over) comes from the container's soa_elem
	is_soa_elem := soa_elem != nil && soa_elem.kind == lbAddr_SoaVariable

	count: lbValue
	expr_type: ^Type
	if is_soa_elem {
		expr_type = checker.base_type(lb_soa_variable_elem_type(soa_elem^))
	} else {
		expr_type = checker.base_type(checker.type_deref(expr.type))
	}
	#partial switch expr_type.kind {
	case checker.Type_Array:
		count = lb_const_int(p, checker.t_int, expr_type.Array.count)
	}

	val, idx: lbValue
	loop := lb_create_block(p, "for.index.loop", is_loop = true)
	body := lb_create_block(p, "for.index.body")
	done := lb_create_block(p, "for.index.done")

	index := lb_add_local_generated(p, checker.t_int, false)

	if !is_reverse {
		/*
			for x, i in array {
				...
			}

			i := -1
			for {
				i += 1
				if !(i < len(array)) {
					break
				}
				#no_bounds_check x := array[i]
				...
			}
		*/

		lb_addr_store(p, index, lb_const_int(p, checker.t_int, -1))

		lb_emit_jump(p, loop)
		lb_start_block(p, loop)

		incr := lb_emit_arith(
			p,
			checker.Token_Add,
			lb_addr_load(p, index),
			lb_const_int(p, checker.t_int, 1),
			checker.t_int,
		)
		lb_addr_store(p, index, incr)

		if count.node == 0 {
			assert(count_ptr.node != 0)
			count = lb_emit_load_ptr(p, count_ptr)
		}
		cond := lb_emit_comp(p, checker.Token_Lt, incr, count)
		lb_emit_if(p, cond, body, done)
	} else {
		// NOTE(bill): REVERSED LOGIC
		/*
			#reverse for x, i in array {
				...
			}

			i := len(array)
			for {
				i -= 1
				if i < 0 {
					break
				}
				#no_bounds_check x := array[i]
				...
			}
		*/

		if count.node == 0 {
			assert(count_ptr.node != 0)
			count = lb_emit_load_ptr(p, count_ptr)
		}
		count = lb_emit_conv(p, count, checker.t_int)
		lb_addr_store(p, index, count)

		lb_emit_jump(p, loop)
		lb_start_block(p, loop)

		incr := lb_emit_arith(
			p,
			checker.Token_Sub,
			lb_addr_load(p, index),
			lb_const_int(p, checker.t_int, 1),
			checker.t_int,
		)
		lb_addr_store(p, index, incr)

		anti_cond := lb_emit_comp(
			p,
			checker.Token_Lt,
			incr,
			lb_const_int(p, checker.t_int, 0),
		)
		lb_emit_if(p, anti_cond, done, body)
	}

	lb_start_block(p, body)

	idx = lb_addr_load(p, index)
	#partial switch expr_type.kind {
	case checker.Type_Array:
		if val_type != nil {
			if is_soa_elem {
				ptr := lb_soa_array_component_elem_ptr(
					p,
					soa_elem^,
					idx,
					expr_type.Array.count,
				)
				component := lb_addr_soa_field_elem(ptr)
				val = lb_emit_load(p, component)
			} else {
				val = lb_emit_load_ptr(p, lb_emit_array_ep(p, expr, idx))
			}
		}
	case checker.Type_EnumeratedArray:
		if val_type != nil {
			val = lb_emit_load_ptr(p, lb_emit_array_ep(p, expr, idx))
		}
		// NOTE(bill): Override the idx value for the enumeration
		// this does not depend on the value operand, which may be blank
		index_type := expr_type.EnumeratedArray.index
		if checker.compare_exact_values(
			checker.Token_NotEq,
			expr_type.EnumeratedArray.min_value^,
			checker.exact_value_u64(0),
		) {
			idx = lb_emit_arith(
				p,
				checker.Token_Add,
				idx,
				lb_emit_const_value(
					p,
					index_type,
					expr_type.EnumeratedArray.min_value^,
					LB_CONST_CONTEXT_DEFAULT,
				),
				index_type,
			)
		}
	case checker.Type_FixedCapacityDynamicArray:
		if val_type != nil {
			data := lb_emit_struct_ep(p, expr, 0)
			val = lb_emit_load_ptr(p, lb_emit_array_ep(p, data, idx))
		}

	case checker.Type_Slice:
		if val_type != nil {
			elem := lb_slice_elem(p, expr)
			val = lb_emit_load_ptr(p, lb_emit_ptr_offset(p, elem, idx))
		}
	case checker.Type_DynamicArray:
		if val_type != nil {
			elem := lb_emit_struct_ep(p, expr, 0)
			elem = lb_emit_load_ptr(p, elem)
			val = lb_emit_load_ptr(p, lb_emit_ptr_offset(p, elem, idx))
		}
	case checker.Type_Struct:
		assert(checker.is_type_soa_struct(expr_type))

	case:
		fmt.panicf(
			"Cannot do range_indexed of %s",
			checker.type_to_string(expr_type),
		)
	}

	if val_ != nil do val_^ = val
	if idx_ != nil do idx_^ = idx
	if loop_ != nil do loop_^ = loop
	if done_ != nil do done_^ = done
}

// Odin/src/llvm_backend_stmt.cpp:600-634
lb_map_cell_index_static :: proc(
	p: ^lbProcedure,
	type: ^Type,
	cells_ptr: lbValue,
	index: lbValue,
) -> lbValue {
	size, len: i64
	elem_sz := checker.type_size_of(type)
	checker.map_cell_size_and_len(type, &size, &len)

	index := lb_emit_conv(p, index, checker.t_uintptr)

	if size == len * elem_sz {
		elems_ptr := lb_emit_conv(p, cells_ptr, checker.alloc_type_pointer(type))
		return lb_emit_ptr_offset(p, elems_ptr, index)
	}

	cell_index, data_index: lbValue

	size_const := lb_const_int(p, checker.t_uintptr, size)
	len_const := lb_const_int(p, checker.t_uintptr, len)

	if checker.is_power_of_two(len) {
		log2_len := bits.log2(u64(len))
		cell_index =
			index if log2_len == 0 else lb_emit_arith(p, checker.Token_Shr, index, lb_const_int(p, checker.t_uintptr, i64(log2_len)), checker.t_uintptr)
		data_index = lb_emit_arith(
			p,
			checker.Token_And,
			index,
			lb_const_int(p, checker.t_uintptr, len - 1),
			checker.t_uintptr,
		)
	} else {
		cell_index = lb_emit_arith(
			p,
			checker.Token_Quo,
			index,
			len_const,
			checker.t_uintptr,
		)
		data_index = lb_emit_arith(
			p,
			checker.Token_Mod,
			index,
			len_const,
			checker.t_uintptr,
		)
	}

	elems_ptr := lb_emit_conv(p, cells_ptr, checker.t_uintptr)
	cell_offset := lb_emit_arith(
		p,
		checker.Token_Mul,
		size_const,
		cell_index,
		checker.t_uintptr,
	)
	elems_ptr = lb_emit_arith(
		p,
		checker.Token_Add,
		elems_ptr,
		cell_offset,
		checker.t_uintptr,
	)

	elems_ptr = lb_emit_conv(p, elems_ptr, checker.alloc_type_pointer(type))

	return lb_emit_ptr_offset(p, elems_ptr, data_index)
}

// Odin/src/llvm_backend_stmt.cpp:636-650
lb_map_hash_is_valid :: proc(p: ^lbProcedure, hash: lbValue) -> lbValue {
	// N :: size_of(uintptr)*8 - 1
	// (hash != 0) & (hash>>N == 0)

	top_bit_index := checker.type_size_of(checker.t_uintptr) * 8 - 1
	shift_amount := lb_const_int(p, checker.t_uintptr, top_bit_index)
	zero := lb_const_int(p, checker.t_uintptr, 0)

	not_empty := lb_emit_comp(p, checker.Token_NotEq, hash, zero)

	not_deleted := lb_emit_arith(
		p,
		checker.Token_Shr,
		hash,
		shift_amount,
		checker.t_uintptr,
	)
	not_deleted = lb_emit_comp(p, checker.Token_CmpEq, not_deleted, zero)

	return lb_emit_arith(
		p,
		checker.Token_And,
		not_deleted,
		not_empty,
		checker.t_bool,
	)
}

// Odin/src/llvm_backend_stmt.cpp:656-664
// The address of the value a range statement iterates over.
// For a map index (`for x in m[key]`) the map lookup gives nil when the key is missing;
// iterate over a zeroed local instead, as reading `m[key]` would give the zero value.
// A found value is iterated in place, without a copy.
lb_range_addr_get_ptr :: proc(p: ^lbProcedure, addr: lbAddr) -> lbValue {
	ptr := lb_addr_get_ptr(p, addr)
	if addr.kind == lbAddr_Map {
		zero := lb_addr_get_ptr(
			p,
			lb_add_local_generated(p, checker.type_deref(ptr.type), true),
		)
		found := lb_emit_comp_against_nil(p, checker.Token_NotEq, ptr)
		ptr = lb_emit_select(p, found, ptr, zero)
	}
	return ptr
}

// Odin/src/llvm_backend_stmt.cpp:666-724
lb_build_range_map :: proc(
	p: ^lbProcedure,
	expr: lbValue,
	val_type: ^Type,
	val_, key_: ^lbValue,
	loop_, done_: ^^lbBlock,
) {
	type := checker.base_type(checker.type_deref(expr.type))
	assert(type.kind == checker.Type_Map)

	index := lb_add_local_generated(p, checker.t_int, false)
	lb_addr_store(p, index, lb_const_int(p, checker.t_int, -1))

	loop := lb_create_block(p, "for.index.loop", is_loop = true)
	lb_emit_jump(p, loop)
	lb_start_block(p, loop)

	incr := lb_emit_arith(
		p,
		checker.Token_Add,
		lb_addr_load(p, index),
		lb_const_int(p, checker.t_int, 1),
		checker.t_int,
	)
	lb_addr_store(p, index, incr)

	hash_check := lb_create_block(p, "for.index.hash_check")
	body := lb_create_block(p, "for.index.body")
	done := lb_create_block(p, "for.index.done")

	map_value := lb_emit_load_ptr(p, expr)
	capacity := lb_map_cap(p, map_value)
	cond := lb_emit_comp(p, checker.Token_Lt, incr, capacity)
	lb_emit_if(p, cond, hash_check, done)
	lb_start_block(p, hash_check)

	idx := lb_addr_load(p, index)

	ks := lb_map_data_uintptr(p, map_value)
	vs := lb_emit_conv(
		p,
		lb_map_cell_index_static(p, type.Map.key, ks, capacity),
		checker.alloc_type_pointer(type.Map.value),
	)
	hs := lb_emit_conv(
		p,
		lb_map_cell_index_static(p, type.Map.value, vs, capacity),
		checker.alloc_type_pointer(checker.t_uintptr),
	)

	// NOTE(bill): no need to use lb_map_cell_index_static for that hashes
	// since it will always be packed without padding into the cells
	hash := lb_emit_load_ptr(p, lb_emit_ptr_offset(p, hs, idx))

	hash_cond := lb_map_hash_is_valid(p, hash)
	lb_emit_if(p, hash_cond, body, loop)
	lb_start_block(p, body)

	key_ptr := lb_map_cell_index_static(p, type.Map.key, ks, idx)
	val_ptr := lb_map_cell_index_static(p, type.Map.value, vs, idx)
	key := lb_emit_load_ptr(p, key_ptr)
	val := lb_emit_load_ptr(p, val_ptr)

	if val_ != nil do val_^ = val
	if key_ != nil do key_^ = key
	if loop_ != nil do loop_^ = loop
	if done_ != nil do done_^ = done
}

// Odin/src/llvm_backend_stmt.cpp:728-866
lb_build_range_string :: proc(
	p: ^lbProcedure,
	expr: lbValue,
	val_type: ^Type,
	val_, idx_: ^lbValue,
	loop_, done_: ^^lbBlock,
	is_reverse: bool,
) {
	m := p.module
	count := lb_const_int(p, checker.t_int, 0)
	expr_type := checker.base_type(expr.type)
	#partial switch expr_type.kind {
	case checker.Type_Basic:
		count = lb_string_len(p, expr)
	case:
		fmt.panicf(
			"Cannot do range_string of %s",
			checker.type_to_string(expr_type),
		)
	}

	val, idx: lbValue
	loop := lb_create_block(p, "for.string.loop", is_loop = true)
	body := lb_create_block(p, "for.string.body")
	done := lb_create_block(p, "for.string.done")

	offset_ := lb_add_local_generated(p, checker.t_int, false)
	offset, cond: lbValue
	if !is_reverse {
		/*
			for c, offset in str {
				...
			}

			offset := 0
			for offset < len(str) {
				c, _w := string_decode_rune(str[offset:])
				...
				offset += _w
			}
		*/
		lb_addr_store(p, offset_, lb_const_int(p, checker.t_int, 0))
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)
		offset = lb_addr_load(p, offset_)
		cond = lb_emit_comp(p, checker.Token_Lt, offset, count)
	} else {
		// NOTE(bill): REVERSED LOGIC
		/*
			#reverse for c, offset in str {
				...
			}

			offset := len(str)
			for offset > 0 {
				c, _w := string_decode_last_rune(str[:offset])
				offset -= _w
				...
			}
		*/
		lb_addr_store(p, offset_, count)
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)
		offset = lb_addr_load(p, offset_)
		cond = lb_emit_comp(
			p,
			checker.Token_Gt,
			offset,
			lb_const_int(p, checker.t_int, 0),
		)
	}
	lb_emit_if(p, cond, body, done)
	lb_start_block(p, body)

	rune_ := lb_add_local_generated(p, checker.t_rune, false)
	width_ := lb_add_local_generated(p, checker.t_int, false)
	ascii_block := lb_create_block(p, "for.string.ascii")
	decode_block := lb_create_block(p, "for.string.decode")
	decoded_block := lb_create_block(p, "for.string.decoded")

	str_elem := lb_string_elem(p, expr)
	byte_ptr: lbValue
	if !is_reverse {
		byte_ptr = lb_emit_ptr_offset(p, str_elem, offset)
	} else {
		byte_ptr = lb_emit_ptr_offset(
			p,
			str_elem,
			lb_emit_arith(
				p,
				checker.Token_Sub,
				offset,
				lb_const_int(p, checker.t_int, 1),
				checker.t_int,
			),
		)
	}
	first_byte := lb_emit_load_ptr(p, byte_ptr)
	is_ascii := lb_emit_comp(
		p,
		checker.Token_Lt,
		first_byte,
		lb_const_int(p, checker.t_u8, 0x80),
	)
	// Only decode a byte that is not ASCII
	lb_emit_if(p, is_ascii, ascii_block, decode_block)

	lb_start_block(p, ascii_block)
	lb_addr_store(p, rune_, lb_emit_conv(p, first_byte, checker.t_rune))
	lb_addr_store(p, width_, lb_const_int(p, checker.t_int, 1))
	lb_emit_jump(p, decoded_block)

	lb_start_block(p, decode_block)
	{
		args: [1]lbValue
		if !is_reverse {
			args[0] = lb_emit_string(
				p,
				byte_ptr,
				lb_emit_arith(p, checker.Token_Sub, count, offset, checker.t_int),
			)
		} else {
			// NOTE(bill): REVERSED LOGIC
			args[0] = lb_emit_string(p, str_elem, offset)
		}
		// At -o:speed and above, inline the forward decoder here so that multi-byte runes also do not pay for a call.
		// LLVM already inlines string_decode_last_rune where it helps. Forcing it inline makes #reverse slower.
		inlining := checker.ProcInlining_none
		if !is_reverse &&
		   checker.build_context.optimization_level >=
			   i32(checker.OptimizationLevel_Speed) {
			inlining = checker.ProcInlining_inline
		}
		decode_proc := lb_lookup_runtime_procedure(
			m,
			"string_decode_last_rune" if is_reverse else "string_decode_rune",
		)
		rune_and_len := lb_emit_call_value(p, decode_proc, args[:], inlining)
		lb_addr_store(p, rune_, lb_emit_struct_ev(p, rune_and_len, 0))
		lb_addr_store(p, width_, lb_emit_struct_ev(p, rune_and_len, 1))
	}
	lb_emit_jump(p, decoded_block)

	lb_start_block(p, decoded_block)
	decoded_rune := lb_addr_load(p, rune_)
	len := lb_addr_load(p, width_)
	if !is_reverse {
		lb_addr_store(
			p,
			offset_,
			lb_emit_arith(p, checker.Token_Add, offset, len, checker.t_int),
		)
		idx = offset
	} else {
		lb_addr_store(
			p,
			offset_,
			lb_emit_arith(p, checker.Token_Sub, offset, len, checker.t_int),
		)
		idx = lb_addr_load(p, offset_)
	}

	if val_type != nil {
		val = decoded_rune
	}
	if val_ != nil do val_^ = val
	if idx_ != nil do idx_^ = idx
	if loop_ != nil do loop_^ = loop
	if done_ != nil do done_^ = done
}

// Odin/src/llvm_backend_stmt.cpp:868-1004
lb_build_range_string16 :: proc(
	p: ^lbProcedure,
	expr: lbValue,
	val_type: ^Type,
	val_, idx_: ^lbValue,
	loop_, done_: ^^lbBlock,
	is_reverse: bool,
) {
	count := lb_const_int(p, checker.t_int, 0)
	expr_type := checker.base_type(expr.type)
	#partial switch expr_type.kind {
	case checker.Type_Basic:
		count = lb_string_len(p, expr)
	case:
		fmt.panicf(
			"Cannot do range_string of %s",
			checker.type_to_string(expr_type),
		)
	}

	val, idx: lbValue
	loop := lb_create_block(p, "for.string16.loop", is_loop = true)
	body := lb_create_block(p, "for.string16.body")
	done := lb_create_block(p, "for.string16.done")

	offset_ := lb_add_local_generated(p, checker.t_int, false)
	offset, cond: lbValue
	if !is_reverse {
		/*
			for c, offset in str {
				...
			}

			offset := 0
			for offset < len(str) {
				c, _w := string16_decode_rune(str[offset:])
				...
				offset += _w
			}
		*/
		lb_addr_store(p, offset_, lb_const_int(p, checker.t_int, 0))
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)
		offset = lb_addr_load(p, offset_)
		cond = lb_emit_comp(p, checker.Token_Lt, offset, count)
	} else {
		// NOTE(bill): REVERSED LOGIC
		/*
			#reverse for c, offset in str {
				...
			}

			offset := len(str)
			for offset > 0 {
				c, _w := string16_decode_last_rune(str[:offset])
				offset -= _w
				...
			}
		*/
		lb_addr_store(p, offset_, count)
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)
		offset = lb_addr_load(p, offset_)
		cond = lb_emit_comp(
			p,
			checker.Token_Gt,
			offset,
			lb_const_int(p, checker.t_int, 0),
		)
	}
	lb_emit_if(p, cond, body, done)
	lb_start_block(p, body)

	rune_ := lb_add_local_generated(p, checker.t_rune, false)
	width_ := lb_add_local_generated(p, checker.t_int, false)
	single_block := lb_create_block(p, "for.string16.single")
	decode_block := lb_create_block(p, "for.string16.decode")
	decoded_block := lb_create_block(p, "for.string16.decoded")

	str_elem := lb_string_elem(p, expr)
	unit_ptr: lbValue
	if !is_reverse {
		unit_ptr = lb_emit_ptr_offset(p, str_elem, offset)
	} else {
		unit_ptr = lb_emit_ptr_offset(
			p,
			str_elem,
			lb_emit_arith(
				p,
				checker.Token_Sub,
				offset,
				lb_const_int(p, checker.t_int, 1),
				checker.t_int,
			),
		)
	}
	unit := lb_emit_load_ptr(p, unit_ptr)
	surrogate_offset := lb_emit_arith(
		p,
		checker.Token_Sub,
		unit,
		lb_const_int(p, checker.t_u16, 0xD800),
		checker.t_u16,
	)
	is_single := lb_emit_comp(
		p,
		checker.Token_GtEq,
		surrogate_offset,
		lb_const_int(p, checker.t_u16, 0x800),
	)
	// Only decode a surrogate
	lb_emit_if(p, is_single, single_block, decode_block)

	lb_start_block(p, single_block)
	lb_addr_store(p, rune_, lb_emit_conv(p, unit, checker.t_rune))
	lb_addr_store(p, width_, lb_const_int(p, checker.t_int, 1))
	lb_emit_jump(p, decoded_block)

	lb_start_block(p, decode_block)
	{
		args: [1]lbValue
		if !is_reverse {
			args[0] = lb_emit_string16(
				p,
				unit_ptr,
				lb_emit_arith(p, checker.Token_Sub, count, offset, checker.t_int),
			)
		} else {
			// NOTE(bill): REVERSED LOGIC
			args[0] = lb_emit_string16(p, str_elem, offset)
		}
		rune_and_len := lb_emit_runtime_call(
			p,
			"string16_decode_last_rune" if is_reverse else "string16_decode_rune",
			args[:],
		)
		lb_addr_store(p, rune_, lb_emit_struct_ev(p, rune_and_len, 0))
		lb_addr_store(p, width_, lb_emit_struct_ev(p, rune_and_len, 1))
	}
	lb_emit_jump(p, decoded_block)

	lb_start_block(p, decoded_block)
	decoded_rune := lb_addr_load(p, rune_)
	len := lb_addr_load(p, width_)
	if !is_reverse {
		lb_addr_store(
			p,
			offset_,
			lb_emit_arith(p, checker.Token_Add, offset, len, checker.t_int),
		)
		idx = offset
	} else {
		lb_addr_store(
			p,
			offset_,
			lb_emit_arith(p, checker.Token_Sub, offset, len, checker.t_int),
		)
		idx = lb_addr_load(p, offset_)
	}

	if val_type != nil {
		val = decoded_rune
	}
	if val_ != nil do val_^ = val
	if idx_ != nil do idx_^ = idx
	if loop_ != nil do loop_^ = loop
	if done_ != nil do done_^ = done
}

// Odin/src/llvm_backend_stmt.cpp:1008-1016
lb_strip_and_prefix :: proc(ident: ^checker.Ast) -> ^checker.Ast {
	ident := ident
	if ident != nil {
		if ident.kind == checker.Ast_UnaryExpr &&
		   ident.UnaryExpr.op.kind == checker.Token_And {
			ident = ident.UnaryExpr.expr
		}
		assert(ident.kind == checker.Ast_Ident)
	}
	return ident
}

// Odin/src/llvm_backend_stmt.cpp:1020-1141
lb_build_range_interval :: proc(
	p: ^lbProcedure,
	node: ^checker.AstBinaryExpr,
	rs: ^checker.AstRangeStmt,
	scope: ^checker.Scope,
) {
	ADD_EXTRA_WRAPPING_CHECK :: true

	lb_open_scope(p, scope)

	if rs.init != nil {
		lb_build_stmt(p, rs.init)
	}

	val0 := lb_strip_and_prefix(rs.vals[0]) if len(rs.vals) > 0 else nil
	val1 := lb_strip_and_prefix(rs.vals[1]) if len(rs.vals) > 1 else nil
	val0_type, val1_type: ^Type
	if val0 != nil && !checker.is_blank_ident(val0) {
		val0_type = checker.type_of_expr(val0)
	}
	if val1 != nil && !checker.is_blank_ident(val1) {
		val1_type = checker.type_of_expr(val1)
	}

	op := checker.Token_Lt
	#partial switch node.op.kind {
	case checker.Token_Ellipsis, checker.Token_RangeFull:
		op = checker.Token_LtEq
	case checker.Token_RangeHalf:
		op = checker.Token_Lt
	case:
		panic("Invalid interval operator")
	}

	lower := lb_build_expr(p, node.left)
	upper: lbValue // initialized each time in the loop

	// NOTE: the counters are unnamed, as `lb_store_range_stmt_val` declares the loop's variables each iteration
	value_type := lower.type
	if val0_type != nil {
		value_type = val0_type
	}
	value := lb_add_local(p, "", value_type, false)
	lb_addr_store(p, value, lower)

	index_type := checker.t_int
	if val1_type != nil {
		index_type = val1_type
	}
	index := lb_add_local(p, "", index_type, false)
	lb_addr_store(p, index, lb_const_int(p, checker.t_int, 0))

	loop := lb_create_block(p, "for.interval.loop", is_loop = true)
	body := lb_create_block(p, "for.interval.body")
	done := lb_create_block(p, "for.interval.done")

	lb_emit_jump(p, loop)
	lb_start_block(p, loop)

	upper = lb_build_expr(p, node.right)
	curr_value := lb_addr_load(p, value)
	cond := lb_emit_comp(p, op, curr_value, upper)
	lb_emit_if(p, cond, body, done)
	lb_start_block(p, body)

	val := lb_addr_load(p, value)
	idx := lb_addr_load(p, index)
	if val0_type != nil do lb_store_range_stmt_val(p, val0, val)
	if val1_type != nil do lb_store_range_stmt_val(p, val1, idx)

	{
		// NOTE: this check block will most likely be optimized out, and is here
		// to make this code easier to read
		check: ^lbBlock
		post := lb_create_block(p, "for.interval.post")

		continue_block := post

		if ADD_EXTRA_WRAPPING_CHECK && op == checker.Token_LtEq {
			check = lb_create_block(p, "for.interval.check")
			continue_block = check
		}

		lb_push_target_list(p, rs.label, done, continue_block, nil)

		lb_build_stmt(p, rs.body)

		lb_close_scope(p, lbDeferExit_Default, nil, node.left)
		lb_pop_target_list(p)

		if check != nil {
			lb_emit_jump(p, check)
			lb_start_block(p, check)

			check_cond := lb_emit_comp(p, checker.Token_NotEq, curr_value, upper)
			lb_emit_if(p, check_cond, post, done)
		} else {
			lb_emit_jump(p, post)
		}

		lb_start_block(p, post)
		lb_emit_increment(p, lb_addr_get_ptr(p, value))
		lb_emit_increment(p, lb_addr_get_ptr(p, index))
		lb_emit_jump(p, loop)
	}

	lb_start_block(p, done)
}

// Odin/src/llvm_backend_stmt.cpp:1143-1159
lb_enum_values_slice :: proc(
	p: ^lbProcedure,
	enum_type: ^Type,
	enum_count_: ^i64,
) -> lbValue {
	t := enum_type
	assert(checker.is_type_enum(t))
	t = checker.base_type(t)
	assert(t.kind == checker.Type_Enum)
	enum_count := i64(len(t.Enum.fields))

	if enum_count_ != nil do enum_count_^ = enum_count

	sel := checker.lookup_field(
		checker.t_type_info_enum,
		checker.string_interner_insert("values"),
		false,
	)
	assert(sel.entity != nil)

	ti := lb_type_info(p, t)
	eti_ptr := lb_emit_conv(p, ti, checker.t_type_info_enum_ptr)
	values_ptr := lb_emit_deep_field_gep(p, eti_ptr, sel)
	values := lb_addr_load(
		p,
		{node = values_ptr.node, type = checker.type_deref(values_ptr.type)},
	)
	return values
}

// Odin/src/llvm_backend_stmt.cpp:1161-1208
lb_build_range_enum :: proc(
	p: ^lbProcedure,
	enum_type, val_type: ^Type,
	val_, idx_: ^lbValue,
	loop_, done_: ^^lbBlock,
) {
	t := enum_type
	assert(checker.is_type_enum(t))
	t = checker.base_type(t)
	core_elem := checker.core_type(t)
	enum_count: i64

	values := lb_enum_values_slice(p, enum_type, &enum_count)
	values_data := lb_slice_elem(p, values)
	max_count := lb_const_int(p, checker.t_int, enum_count)

	offset_ := lb_add_local_generated(p, checker.t_int, false)
	lb_addr_store(p, offset_, lb_const_int(p, checker.t_int, 0))

	loop := lb_create_block(p, "for.enum.loop", is_loop = true)
	lb_emit_jump(p, loop)
	lb_start_block(p, loop)

	body := lb_create_block(p, "for.enum.body")
	done := lb_create_block(p, "for.enum.done")

	offset := lb_addr_load(p, offset_)
	cond := lb_emit_comp(p, checker.Token_Lt, offset, max_count)
	lb_emit_if(p, cond, body, done)
	lb_start_block(p, body)

	val_ptr := lb_emit_ptr_offset(p, values_data, offset)
	lb_emit_increment(p, lb_addr_get_ptr(p, offset_))

	val: lbValue
	if val_type != nil {
		assert(checker.are_types_identical(enum_type, val_type))

		if checker.is_type_integer(core_elem) {
			ptr := lb_emit_conv(p, val_ptr, checker.t_i64_ptr)
			i := lb_emit_load_ptr(p, ptr)
			val = lb_emit_conv(p, i, t)
		} else {
			fmt.panicf(
				"TODO(bill): enum core type %s",
				strings.to_string(checker.type_to_string(core_elem)),
			)
		}
	}

	if val_ != nil do val_^ = val
	if idx_ != nil do idx_^ = offset
	if loop_ != nil do loop_^ = loop
	if done_ != nil do done_^ = done
}

// Odin/src/llvm_backend_stmt.cpp:1211-1223
// The body of a range statement whose values are stored, and its jump back to `loop`, ending in its `done` block
lb_build_range_stmt_body :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	loop, done: ^lbBlock,
) {
	lb_push_target_list(p, rs.label, done, loop, nil)

	lb_build_stmt(p, rs.body)

	lb_close_scope(p, lbDeferExit_Default, nil, rs.body)
	lb_pop_target_list(p)
	lb_emit_jump(p, loop)
	lb_start_block(p, done)
}

// Odin/src/llvm_backend_stmt.cpp:1225-1272
lb_build_range_tuple :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	scope: ^checker.Scope,
) {
	expr := checker.unparen_expr(rs.expr)

	expr_type := checker.type_of_expr(expr)
	et := checker.base_type(checker.type_deref(expr_type))
	assert(et.kind == checker.Type_Tuple)

	value_count := i32(len(et.Tuple.variables))

	values := make([]lbValue, value_count, checker.permanent_allocator())

	lb_open_scope(p, scope)

	if rs.init != nil {
		lb_build_stmt(p, rs.init)
	}

	loop := lb_create_block(p, "for.tuple.loop", is_loop = true)
	lb_emit_jump(p, loop)
	lb_start_block(p, loop)

	body := lb_create_block(p, "for.tuple.body")
	done := lb_create_block(p, "for.tuple.done")

	tuple_value := lb_build_expr(p, expr)
	tuple := tuple_value.type
	assert(tuple.kind == checker.Type_Tuple)
	tuple_count := i32(len(tuple.Tuple.variables))
	cond_index := tuple_count - 1

	cond := lb_emit_tuple_ev(p, tuple_value, cond_index)
	lb_emit_if(p, cond, body, done)
	lb_start_block(p, body)

	for i: i32 = 0; i < value_count; i += 1 {
		values[i] = lb_emit_tuple_ev(p, tuple_value, i)
	}

	assert(len(rs.vals) <= int(value_count))
	for val, i in rs.vals {
		if val != nil {
			lb_store_range_stmt_val(p, val, values[i])
		}
	}

	lb_build_range_stmt_body(p, rs, loop, done)
}

// Odin/src/llvm_backend_stmt.cpp:1274-1277
lbRangeBytes :: struct {
	lo: lbValue,
	hi: lbValue,
}

// Odin/src/llvm_backend_stmt.cpp:1280-1284
// A base the body writes through, and the copy of it the loop over the snapshot reads instead
lbRangeBase :: struct {
	use:    ^checker.Ast,
	copy:   lbAddr,
	mapped: bool, // false when an enclosing loop's snapshot already has a copy, which holds here too
}

// Odin/src/llvm_backend_stmt.cpp:1288-1295
// The bytes the loop over the snapshot reads once before it, and the bytes the body may write, which must all be apart,
// and the blocks of that loop and of the usual loop it chooses between, see `escape_range_snapshots`
lbRangeSnapshot :: struct {
	reads:   [dynamic]lbRangeBytes, // the header, and the memory each base the body writes through is read from
	writes:  [dynamic]lbRangeBytes,
	wrapped: lbValue, // whether the end of some written bytes wrapped around, nullptr until one could
	bases:   [dynamic]lbRangeBase,
	reload:  ^lbBlock, // the usual loop's, when something is checked
	after:   ^lbBlock,
}

// Odin/src/llvm_backend_stmt.cpp:1297-1303
lb_range_snapshot_make :: proc() -> lbRangeSnapshot {
	s: lbRangeSnapshot
	s.reads.allocator = checker.temporary_allocator()
	s.writes.allocator = checker.temporary_allocator()
	s.bases.allocator = checker.temporary_allocator()
	return s
}

// Odin/src/llvm_backend_stmt.cpp:1306-1312
// A write to an element of a `#no_alias` parameter cannot overlap its header
lb_range_over_no_alias_param :: proc(rs: ^checker.AstRangeStmt) -> bool {
	e := checker.entity_of_node(checker.unparen_expr(rs.expr))
	if e == nil {
		return false
	}
	return lb_no_alias_data_pointers(e) != 0
}

// Odin/src/llvm_backend_stmt.cpp:1315-1319
// The `size` bytes at `ptr`, which the loop over the snapshot reads once before it
lb_range_snapshot_read :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	ptr: lbValue,
	size: i64,
) {
	lo := lb_emit_conv(p, ptr, checker.t_uintptr)
	hi := lb_emit_arith(
		p,
		checker.Token_Add,
		lo,
		lb_const_int(p, checker.t_uintptr, size),
		checker.t_uintptr,
	)
	append(&s.reads, lbRangeBytes{lo, hi})
}

// Odin/src/llvm_backend_stmt.cpp:1323-1337
// The `count` elements of `elem_size` bytes at `ptr`, which the body may write.
// Their end may wrap around for a made up count (e.g. `([^]T)(p)[:n]`), and then they count as overlapping all else.
lb_range_snapshot_write :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	ptr: lbValue,
	count: lbValue,
	elem_size: i64,
) {
	lo := lb_emit_conv(p, ptr, checker.t_uintptr)
	count := lb_emit_conv(p, count, checker.t_uintptr)
	elem_size := lb_const_int(p, checker.t_uintptr, elem_size)
	size, mul_overflow := lb_emit_uintptr_with_overflow(
		p,
		checker.Token_Mul,
		count,
		elem_size,
	)
	hi, add_overflow := lb_emit_uintptr_with_overflow(
		p,
		checker.Token_Add,
		lo,
		size,
	)

	wrapped := lb_emit_binop(p, .Or, mul_overflow, add_overflow)
	if s.wrapped.node != 0 {
		wrapped = lb_emit_binop(p, .Or, s.wrapped, wrapped)
	}
	s.wrapped = wrapped
	append(&s.writes, lbRangeBytes{lo, hi})
}

// Odin/src/llvm_backend_stmt.cpp:1340-1363
// The bytes `x` is read from: its variable's, and the memory each pointer on the way to it points to
lb_range_snapshot_read_base :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	x: ^checker.Ast,
) {
	x := checker.unparen_expr(x)
	size := checker.type_size_of(checker.type_of_expr(x))
	from: ^checker.Ast
	#partial switch x.kind {
	case checker.Ast_SelectorExpr:
		pkg := checker.entity_of_node(x.SelectorExpr.expr)
		if pkg == nil || pkg.kind != checker.Entity_ImportName {
			from = x.SelectorExpr.expr
		}
	case checker.Ast_DerefExpr:
		from = x.DerefExpr.expr
	}
	if from != nil {
		lb_range_snapshot_read_base(p, s, from)
		if !checker.is_type_pointer(checker.type_of_expr(from)) {
			return // within the bytes of `from`
		}
	}
	lb_range_snapshot_read(p, s, lb_addr_get_ptr(p, lb_build_addr(p, x)), size)
}

// Odin/src/llvm_backend_stmt.cpp:1366-1392
// The bytes of a base the body writes through, and of what it is read from, and its copy for the loop over the snapshot
lb_range_snapshot_target :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	target: checker.AstRangeSnapshotTarget,
) {
	lb_range_snapshot_read_base(p, s, target.base)

	type := checker.type_of_expr(target.base)
	bt := checker.base_type(type)
	copy := lb_add_local_generated(p, type, false)
	lb_addr_store(p, copy, lb_build_expr(p, target.base))
	value := lb_addr_load(p, copy)

	one := lb_const_int(p, checker.t_uintptr, 1)
	if bt.kind == checker.Type_Pointer {
		lb_range_snapshot_write(
			p,
			s,
			value,
			one,
			checker.type_size_of(bt.Pointer.elem),
		)
	} else if checker.is_type_soa_struct(bt) {
		len := lb_soa_struct_len(p, lb_addr_get_ptr(p, copy))
		for i in 0 ..< checker.soa_field_count(bt) {
			column := lb_emit_struct_ev(p, value, i32(i))
			lb_range_snapshot_write(
				p,
				s,
				column,
				len,
				checker.type_size_of(checker.type_deref(column.type, true)),
			)
		}
	} else {
		elem :=
			bt.Slice.elem if bt.kind == checker.Type_Slice else bt.DynamicArray.elem
		data := lb_emit_struct_ev(p, value, 0)
		len := lb_emit_struct_ev(p, value, 1)
		lb_range_snapshot_write(p, s, data, len, checker.type_size_of(elem))
	}

	for use in target.uses {
		append(&s.bases, lbRangeBase{use = use, copy = copy})
	}
}

// Odin/src/llvm_backend_stmt.cpp:1396-1429
// Takes in the outer locals and globals the body writes, and the bases it writes through, then starts the loop over the snapshot
// when every byte written is apart from every byte that loop reads once, branching to the usual loop otherwise
lb_range_snapshot_begin :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	snapshot: ^checker.AstRangeSnapshot,
) {
	one := lb_const_int(p, checker.t_uintptr, 1)
	for e in snapshot.outer {
		lb_range_snapshot_write(
			p,
			s,
			lb_addr_get_ptr(p, lb_build_addr_from_entity(p, e, nil)),
			one,
			checker.type_size_of(e.type),
		)
	}
	for target in snapshot.targets {
		lb_range_snapshot_target(p, s, target)
	}
	if len(s.writes) == 0 {
		return
	}

	apart := lb_emit_unary_arith(p, checker.Token_Not, s.wrapped, checker.t_bool)
	for w in s.writes {
		for r in s.reads {
			before := lb_emit_compare(p, .U_Le, w.hi, r.lo)
			after := lb_emit_compare(p, .U_Le, r.hi, w.lo)
			apart = lb_emit_binop(
				p,
				.And,
				apart,
				lb_emit_binop(p, .Or, before, after),
			)
		}
	}

	fast := lb_create_block(p, "for.snapshot")
	s.reload = lb_create_block(p, "for.reload")
	s.after = lb_create_block(p, "for.after")
	lb_emit_if(p, apart, fast, s.reload)
	lb_start_block(p, fast)

	for &b in s.bases {
		b.mapped = checker.map_get(&p.range_snapshot_bases, b.use) == nil
		if b.mapped {
			checker.map_set(&p.range_snapshot_bases, b.use, b.copy)
		}
	}
}

// Odin/src/llvm_backend_stmt.cpp:1433-1446
// Ends the loop over the snapshot, and starts the usual loop with the body built again in the range statement's scope,
// unless nothing was checked
lb_range_snapshot_reload :: proc(
	p: ^lbProcedure,
	s: ^lbRangeSnapshot,
	scope: ^checker.Scope,
) -> bool {
	if s.reload == nil {
		return false
	}
	for b in s.bases {
		if b.mapped {
			checker.map_remove(&p.range_snapshot_bases, b.use)
		}
	}
	lb_emit_jump(p, s.after)
	lb_open_scope(p, scope)
	lb_start_block(p, s.reload)
	return true
}

// Odin/src/llvm_backend_stmt.cpp:1450-1491
// A range loop over `array`, a `[dynamic]T` or `[dynamic; N]T`, over a slice of its elements made before the loop,
// see `escape_range_snapshots`. It falls back to the usual loop when what the body writes may hold the header.
lb_build_range_stmt_snapshot :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	scope: ^checker.Scope,
	array: lbValue,
	val0, val1: ^checker.Ast,
	val0_type, val1_type: ^Type,
) {
	et := checker.base_type(checker.type_deref(array.type))
	inline_elems := et.kind == checker.Type_FixedCapacityDynamicArray
	elem_type :=
		et.FixedCapacityDynamicArray.elem if inline_elems else et.DynamicArray.elem

	len_ptr := lb_emit_struct_ep(p, array, 1)
	data := lb_emit_struct_ep(p, array, 0)
	data =
		lb_emit_array_epi(p, data, 0) if inline_elems else lb_emit_load_ptr(p, data)
	len := lb_emit_load_ptr(p, len_ptr)
	slice := lb_add_local_generated(
		p,
		checker.alloc_type_slice(elem_type),
		false,
	)
	lb_fill_slice(p, slice, data, len)

	// NOTE(bill): the loop reads the data and the length, or only the length of inline elements, which they never hold
	s := lb_range_snapshot_make()
	if inline_elems {
		lb_range_snapshot_read(p, &s, len_ptr, checker.type_size_of(checker.t_int))
	} else {
		lb_range_snapshot_read(
			p,
			&s,
			array,
			checker.type_offset_of(et, 1) + checker.type_size_of(checker.t_int),
		)
	}
	if rs.snapshot.writes_elems &&
	   !inline_elems &&
	   !lb_range_over_no_alias_param(rs) {
		lb_range_snapshot_write(p, &s, data, len, checker.type_size_of(elem_type))
	}
	lb_range_snapshot_begin(p, &s, rs.snapshot)

	val: lbValue
	key: lbValue
	loop: ^lbBlock
	done: ^lbBlock
	slice_value := lb_addr_load(p, slice)
	slice_len_ptr := lb_emit_struct_ep(p, lb_addr_get_ptr(p, slice), 1)
	lb_build_range_indexed(
		p,
		slice_value,
		val0_type,
		slice_len_ptr,
		&val,
		&key,
		&loop,
		&done,
		rs.reverse,
	)
	if val0_type != nil do lb_store_range_stmt_val(p, val0, val)
	if val1_type != nil do lb_store_range_stmt_val(p, val1, key)
	lb_build_range_stmt_body(p, rs, loop, done)
	if lb_range_snapshot_reload(p, &s, scope) {
		lb_build_range_indexed(
			p,
			array,
			val0_type,
			len_ptr,
			&val,
			&key,
			&loop,
			&done,
			rs.reverse,
		)
		if val0_type != nil do lb_store_range_stmt_val(p, val0, val)
		if val1_type != nil do lb_store_range_stmt_val(p, val1, key)
		lb_build_range_stmt_body(p, rs, loop, done)
		lb_emit_jump(p, s.after)
		lb_start_block(p, s.after)
	}
}

// Odin/src/llvm_backend_stmt.cpp:1494-1586
// The loop of a range statement over the `count` elements of an #soa array, reached through the columns of the header at `container`
lb_build_range_soa_loop :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	container, count: lbValue,
	val0, val1: ^checker.Ast,
	val0_type, val1_type: ^Type,
) {
	loop, body, done: ^lbBlock

	index := lb_add_local_generated(p, checker.t_int, false)

	if !rs.reverse {
		/*
			for x, i in array {
				...
			}

			i := -1
			for {
				i += 1
				if !(i < len(array)) {
					break
				}
				x := array[i] // but #soa-ified
				...
			}
		*/

		lb_addr_store(p, index, lb_const_int(p, checker.t_int, -1))

		loop = lb_create_block(p, "for.soa.loop", is_loop = true)
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)

		incr := lb_emit_arith(
			p,
			checker.Token_Add,
			lb_addr_load(p, index),
			lb_const_int(p, checker.t_int, 1),
			checker.t_int,
		)
		lb_addr_store(p, index, incr)

		body = lb_create_block(p, "for.soa.body")
		done = lb_create_block(p, "for.soa.done")

		cond := lb_emit_comp(p, checker.Token_Lt, incr, count)
		lb_emit_if(p, cond, body, done)
	} else {
		// NOTE(bill): REVERSED LOGIC
		/*
			#reverse for x, i in array {
				...
			}

			i := len(array)
			for {
				i -= 1
				if i < 0 {
					break
				}
				#no_bounds_check x := array[i] // but #soa-ified
				...
			}
		*/
		lb_addr_store(p, index, count)

		loop = lb_create_block(p, "for.soa.loop", is_loop = true)
		lb_emit_jump(p, loop)
		lb_start_block(p, loop)

		incr := lb_emit_arith(
			p,
			checker.Token_Sub,
			lb_addr_load(p, index),
			lb_const_int(p, checker.t_int, 1),
			checker.t_int,
		)
		lb_addr_store(p, index, incr)

		body = lb_create_block(p, "for.soa.body")
		done = lb_create_block(p, "for.soa.done")

		cond := lb_emit_comp(
			p,
			checker.Token_Lt,
			incr,
			lb_const_int(p, checker.t_int, 0),
		)
		lb_emit_if(p, cond, done, body)
	}
	lb_start_block(p, body)

	if val0_type != nil {
		e := checker.entity_of_node(val0)
		if e != nil {
			soa_val := lb_addr_soa_variable(container, lb_addr_load(p, index), nil)
			checker.map_set(&p.soa_values, e, soa_val)
			// NOTE(bill): the element has no memory of its own meaning a debugger is given a copy made each iteration
		}
	}
	if val1_type != nil {
		lb_store_range_stmt_val(p, val1, lb_addr_load(p, index))
	}

	lb_build_range_stmt_body(p, rs, loop, done)
}

// Odin/src/llvm_backend_stmt.cpp:1588-1648
lb_build_range_stmt_struct_soa :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	scope: ^checker.Scope,
) {
	expr := checker.unparen_expr(rs.expr)

	lb_open_scope(p, scope)

	if rs.init != nil {
		lb_build_stmt(p, rs.init)
	}

	val0 := lb_strip_and_prefix(rs.vals[0]) if len(rs.vals) > 0 else nil
	val1 := lb_strip_and_prefix(rs.vals[1]) if len(rs.vals) > 1 else nil
	val0_type, val1_type: ^Type
	if val0 != nil && !checker.is_blank_ident(val0) {
		val0_type = checker.type_of_expr(val0)
	}
	if val1 != nil && !checker.is_blank_ident(val1) {
		val1_type = checker.type_of_expr(val1)
	}

	array := lb_build_addr(p, expr)
	if checker.is_type_pointer(lb_addr_type(array)) {
		ptr := lb_addr_load(p, array)
		array = {
			node = ptr.node,
			type = checker.type_deref(ptr.type),
		}
	}
	count := lb_soa_struct_len(p, lb_addr_get_ptr(p, array))

	array_ptr := lbValue {
		node = array.node,
		type = checker.alloc_type_pointer(array.type),
	}
	if rs.snapshot == nil {
		lb_build_range_soa_loop(
			p,
			rs,
			array_ptr,
			count,
			val0,
			val1,
			val0_type,
			val1_type,
		)
		return
	}

	// NOTE(bill): the loop reads the columns of the header for each field of an element, and the length once before it
	columns := checker.soa_field_count(lb_addr_type(array))
	copy := lb_add_local_generated(p, lb_addr_type(array), false)
	lb_addr_store(p, copy, lb_addr_load(p, array))
	copy_ptr := lb_addr_get_ptr(p, copy)

	s := lb_range_snapshot_make()
	lb_range_snapshot_read(
		p,
		&s,
		array_ptr,
		checker.type_offset_of(lb_addr_type(array), i64(columns)),
	)
	if !lb_range_over_no_alias_param(rs) {
		for i in rs.snapshot.columns {
			column_ptr := lb_emit_struct_ep(p, copy_ptr, i)
			column := lb_emit_load_ptr(p, column_ptr)
			lb_range_snapshot_write(
				p,
				&s,
				column,
				count,
				checker.type_size_of(checker.type_deref(column.type, true)),
			)
		}
	}
	lb_range_snapshot_begin(p, &s, rs.snapshot)

	lb_build_range_soa_loop(
		p,
		rs,
		copy_ptr,
		count,
		val0,
		val1,
		val0_type,
		val1_type,
	)
	if lb_range_snapshot_reload(p, &s, scope) {
		lb_build_range_soa_loop(
			p,
			rs,
			array_ptr,
			count,
			val0,
			val1,
			val0_type,
			val1_type,
		)
		lb_emit_jump(p, s.after)
		lb_start_block(p, s.after)
	}
}

// Odin/src/llvm_backend_stmt.cpp:1650-1884
lb_build_range_stmt :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstRangeStmt,
	scope: ^checker.Scope,
) {
	expr := checker.unparen_expr(rs.expr)

	if checker.is_ast_range(expr) {
		lb_build_range_interval(p, &expr.BinaryExpr, rs, scope)
		return
	}

	expr_type := checker.type_of_expr(expr)
	if expr_type != nil {
		et := checker.base_type(checker.type_deref(expr_type))
		if checker.is_type_soa_struct(et) {
			lb_build_range_stmt_struct_soa(p, rs, scope)
			return
		}
	}

	tav := checker.type_and_value_of_expr(expr)
	if tav.mode != checker.Addressing_Type {
		expr_type := checker.type_of_expr(expr)
		et := checker.base_type(checker.type_deref(expr_type))
		if et.kind == checker.Type_Tuple {
			lb_build_range_tuple(p, rs, scope)
			return
		}
	}

	lb_open_scope(p, scope)

	if rs.init != nil {
		lb_build_stmt(p, rs.init)
	}

	val0 := lb_strip_and_prefix(rs.vals[0]) if len(rs.vals) > 0 else nil
	val1 := lb_strip_and_prefix(rs.vals[1]) if len(rs.vals) > 1 else nil
	val0_type, val1_type: ^Type
	if val0 != nil && !checker.is_blank_ident(val0) {
		val0_type = checker.type_of_expr(val0)
	}
	if val1 != nil && !checker.is_blank_ident(val1) {
		val1_type = checker.type_of_expr(val1)
	}

	val, key: lbValue
	loop, done: ^lbBlock
	is_map := false

	if tav.mode == checker.Addressing_Type {
		lb_build_range_enum(
			p,
			checker.type_deref(tav.type),
			val0_type,
			&val,
			&key,
			&loop,
			&done,
		)
	} else {
		expr_type := checker.type_of_expr(expr)
		et := checker.base_type(checker.type_deref(expr_type))
		#partial switch et.kind {
		case checker.Type_Map:
			is_map = true
			map_ := lb_range_addr_get_ptr(p, lb_build_addr(p, expr))
			if checker.is_type_pointer(checker.type_deref(map_.type)) {
				map_ = lb_emit_load_ptr(p, map_)
			}
			lb_build_range_map(p, map_, val1_type, &val, &key, &loop, &done)
		case checker.Type_Array:
			array: lbValue
			soa_elem: ^lbAddr
			addr := lb_build_addr(p, expr)
			#partial switch addr.kind {
			case lbAddr_Swizzle, lbAddr_SwizzleLarge, lbAddr_SwizzleSoa:
				// NOTE(laytan): apply the swizzle.
				array = lb_address_from_load(p, lb_addr_load(p, addr))
			case lbAddr_SoaVariable:
				// for v in soa[i] (and other direct forms);
				// there is no array here to range over, the element is scattered across the field
				// arrays and has no address of its own, only a container pointer and the element
				// index, which is what this lbAddr carries. lb_build_range_indexed uses those
				// with the loop counter as the component index to address each component directly
				//
				// the element index bounds check is hoisted here,
				// the component index is in range by construction and needs none
				container := lbValue {
					node = addr.node,
					type = checker.alloc_type_pointer(lb_addr_type(addr)),
				}
				lb_emit_soa_index_bounds_check(
					p,
					container,
					addr.soa.index,
					addr.soa.index_expr,
				)
				soa_elem = &addr
			case:
				array = lb_range_addr_get_ptr(p, addr)
				if checker.is_type_soa_pointer(checker.type_deref(array.type)) {
					// for v in p, where p is an #soa element ptr (e.g. p := &soa[i]);
					// we need to build the soa variable from the soa ptr
					// and then produce the soa_elem as in the lbAddr_SoaVariable case above;
					soa_ptr := lb_addr_load(
						p,
						{node = array.node, type = checker.type_deref(array.type)},
					)
					addr = lb_addr_soa_variable_from_soa_ptr(p, soa_ptr)
					soa_elem = &addr
				} else if checker.is_type_pointer(checker.type_deref(array.type)) {
					array = lb_emit_load_ptr(p, array)
				}
			}

			count_ptr := lb_add_local_generated(p, checker.t_int, false)
			lb_addr_store(
				p,
				count_ptr,
				lb_const_int(p, checker.t_int, et.Array.count),
			)
			lb_build_range_indexed(
				p,
				array,
				val0_type,
				lb_addr_get_ptr(p, count_ptr),
				&val,
				&key,
				&loop,
				&done,
				rs.reverse,
				0,
				soa_elem,
			)
		case checker.Type_EnumeratedArray:
			array := lb_range_addr_get_ptr(p, lb_build_addr(p, expr))
			if checker.is_type_pointer(checker.type_deref(array.type)) {
				array = lb_emit_load_ptr(p, array)
			}
			count_ptr := lb_add_local_generated(p, checker.t_int, false)
			lb_addr_store(
				p,
				count_ptr,
				lb_const_int(p, checker.t_int, et.EnumeratedArray.count),
			)
			lb_build_range_indexed(
				p,
				array,
				val0_type,
				lb_addr_get_ptr(p, count_ptr),
				&val,
				&key,
				&loop,
				&done,
				rs.reverse,
			)
		case checker.Type_FixedCapacityDynamicArray, checker.Type_DynamicArray:
			array := lb_range_addr_get_ptr(p, lb_build_addr(p, expr))
			if checker.is_type_pointer(checker.type_deref(array.type)) {
				array = lb_emit_load_ptr(p, array)
			}
			if rs.snapshot != nil {
				lb_build_range_stmt_snapshot(
					p,
					rs,
					scope,
					array,
					val0,
					val1,
					val0_type,
					val1_type,
				)
				return
			}
			lb_build_range_indexed(
				p,
				array,
				val0_type,
				lb_emit_struct_ep(p, array, 1),
				&val,
				&key,
				&loop,
				&done,
				rs.reverse,
			)
		case checker.Type_Slice:
			count_ptr: lbValue
			slice := lb_build_expr(p, expr)
			if checker.is_type_pointer(slice.type) {
				count_ptr = lb_emit_struct_ep(p, slice, 1)
				slice = lb_addr_load(
					p,
					{node = slice.node, type = checker.type_deref(slice.type)},
				)
			} else {
				count := lb_add_local_generated(p, checker.t_int, false)
				count_ptr = lb_addr_get_ptr(p, count)
				lb_addr_store(p, count, lb_slice_len(p, slice))
			}
			// A pointer range retains its live length slot, but the slice value is read before the loop.
			copy := lb_add_local_generated(p, slice.type, false)
			lb_addr_store(p, copy, slice)
			slice = lb_addr_load(p, copy)
			lb_build_range_indexed(
				p,
				slice,
				val0_type,
				count_ptr,
				&val,
				&key,
				&loop,
				&done,
				rs.reverse,
			)
		case checker.Type_Basic:
			string_ := lb_build_expr(p, expr)
			if checker.is_type_pointer(string_.type) {
				string_ = lb_addr_load(
					p,
					{node = string_.node, type = checker.type_deref(string_.type)},
				)
			}
			if checker.is_type_untyped(expr_type) {
				s := lb_add_local_generated(
					p,
					checker.default_type(string_.type),
					false,
				)
				lb_addr_store(p, s, string_)
				string_ = lb_addr_load(p, s)
			}
			t := checker.base_type(string_.type)
			assert(!checker.is_type_cstring(t))
			if checker.is_type_string16(t) {
				lb_build_range_string16(
					p,
					string_,
					val0_type,
					&val,
					&key,
					&loop,
					&done,
					rs.reverse,
				)
			} else {
				lb_build_range_string(
					p,
					string_,
					val0_type,
					&val,
					&key,
					&loop,
					&done,
					rs.reverse,
				)
			}
		case checker.Type_Tuple:
			panic("Should be handled already")
		case checker.Type_BitSet:
			the_set := lb_build_expr(p, expr)
			if checker.is_type_pointer(checker.type_deref(the_set.type)) {
				the_set = lb_emit_load_ptr(p, the_set)
			}

			elem := et.BitSet.elem
			mask := checker.bit_set_to_int(et)

			all_mask := lb_emit_const_value(
				p,
				mask,
				checker.exact_bit_set_all_set_mask(et),
				LB_CONST_CONTEXT_DEFAULT,
			)
			initial_mask := lb_emit_arith(
				p,
				checker.Token_And,
				the_set,
				all_mask,
				mask,
			)

			if rs.reverse {
				initial_mask = lb_emit_reverse_bits(p, initial_mask, mask)
			}

			remaining := lb_add_local_generated(p, mask, false)
			lb_addr_store(p, remaining, initial_mask)

			loop = lb_create_block(p, "for.bit_set.loop", is_loop = true)
			body := lb_create_block(p, "for.bit_set.body")
			done = lb_create_block(p, "for.bit_set.done")

			lb_emit_jump(p, loop)
			lb_start_block(p, loop)

			remaining_val := lb_addr_load(p, remaining)
			cond := lb_emit_comp(
				p,
				checker.Token_NotEq,
				remaining_val,
				lb_const_int(p, mask, 0),
			)
			lb_emit_if(p, cond, body, done)

			lb_start_block(p, body)
			val = lb_emit_count_trailing_zeros(p, remaining_val, mask)
			val = lb_emit_conv(p, val, elem)

			if rs.reverse {
				val = lb_emit_arith(
					p,
					checker.Token_Sub,
					lb_const_int(
						p,
						elem,
						et.BitSet.lower + 8 * checker.type_size_of(mask) - 1,
					),
					val,
					elem,
				)
			} else {
				val = lb_emit_arith(
					p,
					checker.Token_Add,
					val,
					lb_const_int(p, elem, et.BitSet.lower),
					elem,
				)
			}

			reduce_val := lb_emit_arith(
				p,
				checker.Token_Sub,
				remaining_val,
				lb_const_int(p, mask, 1),
				mask,
			)
			remaining_val = lb_emit_arith(
				p,
				checker.Token_And,
				remaining_val,
				reduce_val,
				mask,
			)
			lb_addr_store(p, remaining, remaining_val)
		case:
			fmt.panicf("Cannot range over %s", checker.type_to_string(expr_type))
		}
	}

	if val0_type != nil do lb_store_range_stmt_val(p, val0, key if is_map else val)
	if val1_type != nil do lb_store_range_stmt_val(p, val1, val if is_map else key)
	lb_build_range_stmt_body(p, rs, loop, done)
}

// Odin/src/llvm_backend_stmt.cpp:1886-2205
lb_build_unroll_range_stmt :: proc(
	p: ^lbProcedure,
	rs: ^checker.AstUnrollRangeStmt,
	scope: ^checker.Scope,
) {

	lb_open_scope(p, scope) // Open scope here

	if rs.init != nil {
		lb_build_stmt(p, rs.init)
	}

	val0 := lb_strip_and_prefix(rs.val0)
	val1 := lb_strip_and_prefix(rs.val1)
	val0_type: ^Type
	val1_type: ^Type
	if val0 != nil && !checker.is_blank_ident(val0) {
		val0_type = checker.type_of_expr(val0)
	}
	if val1 != nil && !checker.is_blank_ident(val1) {
		val1_type = checker.type_of_expr(val1)
	}

	if val0_type != nil {
		e := checker.entity_of_node(val0)
		lb_add_local_entity(p, e.type, e, true)
	}
	if val1_type != nil {
		e := checker.entity_of_node(val1)
		lb_add_local_entity(p, e.type, e, true)
	}

	val: lbValue
	key: lbValue
	expr := checker.unparen_expr(rs.expr)

	tav := checker.type_and_value_of_expr(expr)

	if checker.is_ast_range(expr) {
		val0_addr: lbAddr
		val1_addr: lbAddr
		if val0_type != nil do val0_addr = lb_build_addr(p, val0)
		if val1_type != nil do val1_addr = lb_build_addr(p, val1)

		op := expr.BinaryExpr.op.kind
		start_expr := expr.BinaryExpr.left
		end_expr := expr.BinaryExpr.right
		assert(start_expr.tav.mode == checker.Addressing_Constant)
		assert(end_expr.tav.mode == checker.Addressing_Constant)

		start := checker.AstTypeAndValue_value(&start_expr.tav)^
		end := checker.AstTypeAndValue_value(&end_expr.tav)^
		if op != checker.Token_RangeHalf { 	// .. [start, end] (or ..=)
			index := checker.exact_value_i64(0)
			for val := start;
			    checker.compare_exact_values(checker.Token_LtEq, val, end); {
				if val0_type != nil do lb_addr_store(p, val0_addr, lb_emit_const_value(p, val0_type, val))
				if val1_type != nil do lb_addr_store(p, val1_addr, lb_emit_const_value(p, val1_type, index))

				lb_build_stmt(p, rs.body)
				val = checker.exact_value_increment_one(val)
				index = checker.exact_value_increment_one(index)
			}
		} else { 	// ..< [start, end)
			index := checker.exact_value_i64(0)
			for val := start;
			    checker.compare_exact_values(checker.Token_Lt, val, end); {
				if val0_type != nil do lb_addr_store(p, val0_addr, lb_emit_const_value(p, val0_type, val))
				if val1_type != nil do lb_addr_store(p, val1_addr, lb_emit_const_value(p, val1_type, index))

				lb_build_stmt(p, rs.body)
				val = checker.exact_value_increment_one(val)
				index = checker.exact_value_increment_one(index)
			}
		}

	} else if tav.mode == checker.Addressing_Type {
		assert(checker.is_type_enum(checker.type_deref(tav.type)))
		et := checker.type_deref(tav.type)
		bet := checker.base_type(et)

		val0_addr: lbAddr
		val1_addr: lbAddr
		if val0_type != nil do val0_addr = lb_build_addr(p, val0)
		if val1_type != nil do val1_addr = lb_build_addr(p, val1)

		for i in 0 ..< len(bet.Enum.fields) {
			field := bet.Enum.fields[i]
			assert(field.kind == checker.Entity_Constant)
			if val0_type != nil do lb_addr_store(p, val0_addr, lb_emit_const_value(p, val0_type, field.Constant.value))
			if val1_type != nil do lb_addr_store(p, val1_addr, lb_emit_const_value(p, val1_type, checker.exact_value_i64(i64(i))))

			lb_build_stmt(p, rs.body)
		}
	} else {
		val0_addr: lbAddr
		val1_addr: lbAddr
		if val0_type != nil do val0_addr = lb_build_addr(p, val0)
		if val1_type != nil do val1_addr = lb_build_addr(p, val1)

		unroll_count_ev: checker.ExactValue
		if len(rs.args) != 0 {
			unroll_count_ev = checker.AstTypeAndValue_value(&rs.args[0].tav)^
		}

		if unroll_count_ev.kind == checker.ExactValue_Invalid {

			t := checker.base_type(expr.tav.type)

			#partial switch t.kind {
			case checker.Type_Basic:
				assert(expr.tav.mode == checker.Addressing_Constant)

				assert(checker.is_type_string(t))
				{
					value := checker.AstTypeAndValue_value(&expr.tav)^
					assert(value.kind == checker.ExactValue_String)
					str := value.value_string
					codepoint: rune = 0
					offset := 0
					for {
						width: int
						codepoint, width = utf8.decode_rune(str[offset:])
						if val0_type != nil do lb_addr_store(p, val0_addr, lb_emit_const_value(p, val0_type, checker.exact_value_i64(i64(codepoint))))
						if val1_type != nil do lb_addr_store(p, val1_addr, lb_emit_const_value(p, val1_type, checker.exact_value_i64(i64(offset))))
						lb_build_stmt(p, rs.body)

						offset += width
						if offset >= len(str) do break
					}
				}
			case checker.Type_Array:
				if t.Array.count > 0 {
					val := lb_build_expr(p, expr)
					val_addr := lb_address_from_load_or_generate_local(p, val)

					for i: i64 = 0; i < t.Array.count; i += 1 {
						if val0_type != nil {
							// NOTE(bill): Due to weird legacy issues in LLVM, this needs to be an i32
							elem := lb_emit_array_epi(p, val_addr, int(i32(i)))
							lb_addr_store(
								p,
								val0_addr,
								lb_addr_load(
									p,
									{
										node = elem.node,
										type = checker.type_deref(elem.type, true),
									},
								),
							)
						}
						if val1_type != nil do lb_addr_store(p, val1_addr, lb_emit_const_value(p, val1_type, checker.exact_value_i64(i)))

						lb_build_stmt(p, rs.body)
					}

				}
			case checker.Type_EnumeratedArray:
				if t.EnumeratedArray.count > 0 {
					val := lb_build_expr(p, expr)
					val_addr := lb_address_from_load_or_generate_local(p, val)

					for i: i64 = 0; i < t.EnumeratedArray.count; i += 1 {
						if val0_type != nil {
							// NOTE(bill): Due to weird legacy issues in LLVM, this needs to be an i32
							elem := lb_emit_array_epi(p, val_addr, int(i32(i)))
							lb_addr_store(
								p,
								val0_addr,
								lb_addr_load(
									p,
									{
										node = elem.node,
										type = checker.type_deref(elem.type, true),
									},
								),
							)
						}
						if val1_type != nil {
							idx := checker.exact_value_add(
								checker.exact_value_i64(i),
								t.EnumeratedArray.min_value^,
							)
							lb_addr_store(
								p,
								val1_addr,
								lb_emit_const_value(p, val1_type, idx),
							)
						}

						lb_build_stmt(p, rs.body)
					}

				}
			case:
				panic("Invalid '#unroll for' type")
			}
		} else {

			////////////////////////////////
			//                            //
			//      #unroll(N) logic      //
			//                            //
			////////////////////////////////

			unroll_count := checker.exact_value_to_i64(unroll_count_ev)

			t := checker.base_type(expr.tav.type)

			data_ptr: lbValue
			count_ptr: lbAddr

			#partial switch t.kind {
			case checker.Type_Slice, checker.Type_DynamicArray:
				slice := lb_build_expr(p, expr)
				if checker.is_type_pointer(slice.type) {
					count := lb_emit_struct_ep(p, slice, 1)
					count_ptr = {
						node = count.node,
						type = checker.type_deref(count.type, true),
					}
					slice = lb_addr_load(
						p,
						{node = slice.node, type = checker.type_deref(slice.type)},
					)
				} else {
					count_ptr = lb_add_local_generated(p, checker.t_int, false)
					if t.kind == checker.Type_Slice {
						lb_emit_store(p, count_ptr, lb_slice_len(p, slice))
					} else if t.kind == checker.Type_DynamicArray {
						lb_emit_store(p, count_ptr, lb_dynamic_array_len(p, slice))
					} else {
						assert(false, "Need to add support for this type.")
					}
				}
				data_ptr = lb_emit_struct_ev(p, slice, 0)

			case checker.Type_FixedCapacityDynamicArray:
				array := lb_build_expr(p, expr)
				if !checker.is_type_pointer(array.type) {
					array = lb_address_from_load_or_generate_local(p, array)
				}
				assert(checker.is_type_pointer(array.type))

				count := lb_emit_struct_ep(p, array, 1)
				count_ptr = {
					node = count.node,
					type = checker.type_deref(count.type, true),
				}

				data_ptr = lb_emit_conv(
					p,
					array,
					checker.alloc_type_pointer(t.FixedCapacityDynamicArray.elem),
				)

			case checker.Type_Array:
				array := lb_build_expr(p, expr)
				count_ptr = lb_add_local_generated(p, checker.t_int, false)
				lb_emit_store(
					p,
					count_ptr,
					lb_const_int(p, checker.t_int, t.Array.count),
				)

				if !checker.is_type_pointer(array.type) {
					array = lb_address_from_load_or_generate_local(p, array)
				}

				assert(checker.is_type_pointer(array.type))
				data_ptr = lb_emit_conv(
					p,
					array,
					checker.alloc_type_pointer(t.Array.elem),
				)

			case:
				panic("Invalid '#unroll for' type")
			}

			data_ptr.type = checker.alloc_type_multi_pointer_to_pointer(
				data_ptr.type,
			)

			loop_top := lb_create_block(p, "for.unroll.loop.top", is_loop = true)

			body_top := lb_create_block(p, "for.unroll.body.top")
			body_bot := lb_create_block(p, "for.unroll.body.bot")

			done := lb_create_block(p, "for.unroll.done")

			loop_bot :=
				lb_create_block(p, "for.unroll.loop.bot", is_loop = true) if unroll_count > 1 else done

			/*
				i := 0
				for ; i+N <= len(array); i += N {
					body
				}
				for ; i < len(array); i += 1 {
					body
				}
			*/

			val_entity := checker.entity_of_node(val0) if val0 != nil else nil
			idx_entity := checker.entity_of_node(val1) if val1 != nil else nil

			val_addr := lb_add_local_entity(
				p,
				checker.type_deref(data_ptr.type, true),
				val_entity,
			)
			idx_addr := lb_add_local_entity(p, checker.t_int, idx_entity)
			lb_addr_store(p, idx_addr, lb_const_int(p, checker.t_int, 0))

			lb_emit_jump(p, loop_top)
			lb_start_block(p, loop_top)

			idx_add_n := lb_addr_load(p, idx_addr)
			idx_add_n = lb_emit_arith(
				p,
				checker.Token_Add,
				idx_add_n,
				lb_const_int(p, checker.t_int, unroll_count),
				checker.t_int,
			)

			cond_top := lb_emit_comp(
				p,
				checker.Token_LtEq,
				idx_add_n,
				lb_emit_load(p, count_ptr),
			)
			lb_emit_if(p, cond_top, body_top, loop_bot)

			lb_start_block(p, body_top)
			for top: i64 = 0; top < unroll_count; top += 1 {
				idx := lb_addr_load(p, idx_addr)
				elem := lb_emit_ptr_offset(p, data_ptr, idx)
				val := lb_addr_load(
					p,
					{node = elem.node, type = checker.type_deref(elem.type, true)},
				)
				lb_addr_store(p, val_addr, val)

				lb_build_stmt(p, rs.body)

				lb_emit_increment(p, lb_addr_get_ptr(p, idx_addr))
			}
			lb_emit_jump(p, loop_top)

			if unroll_count > 1 {
				lb_start_block(p, loop_bot)

				cond_bot := lb_emit_comp(
					p,
					checker.Token_Lt,
					lb_addr_load(p, idx_addr),
					lb_emit_load(p, count_ptr),
				)
				lb_emit_if(p, cond_bot, body_bot, done)

				lb_start_block(p, body_bot)
				{
					idx := lb_addr_load(p, idx_addr)
					elem := lb_emit_ptr_offset(p, data_ptr, idx)
					val := lb_addr_load(
						p,
						{node = elem.node, type = checker.type_deref(elem.type, true)},
					)
					lb_addr_store(p, val_addr, val)

					lb_build_stmt(p, rs.body)

					lb_emit_increment(p, lb_addr_get_ptr(p, idx_addr))
				}
				lb_emit_jump(p, loop_bot)
			}

			lb_close_scope(p, lbDeferExit_Default, nil, rs.body)
			lb_emit_jump(p, done)
			lb_start_block(p, done)

			return
		}
	}

	lb_close_scope(p, lbDeferExit_Default, nil, rs.body)
}

// Odin/src/llvm_backend_stmt.cpp:2207-2256
lb_switch_stmt_can_be_trivial_jump_table :: proc(
	ss: ^checker.AstSwitchStmt,
	default_found_: ^bool,
) -> bool {
	if ss.tag == nil {
		return false
	}
	is_typeid := false
	tv := checker.type_and_value_of_expr(ss.tag)
	if checker.is_type_integer(checker.core_type(tv.type)) {
		// okay
	} else if checker.is_type_typeid(tv.type) {
		// okay
		is_typeid = true
	} else {
		return false
	}

	body := &ss.body.BlockStmt
	if ss.body.kind != checker.Ast_BlockStmt {
		fmt.panicf(
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_BlockStmt],
			checker.ast_strings[ss.body.kind],
		)
	}
	for clause in body.stmts {
		cc := &clause.CaseClause
		if clause.kind != checker.Ast_CaseClause {
			fmt.panicf(
				"expected '%s' got '%s'",
				checker.ast_strings[checker.Ast_CaseClause],
				checker.ast_strings[clause.kind],
			)
		}

		if len(cc.list) == 0 {
			if default_found_ != nil do default_found_^ = true
			continue
		}

		for expr in cc.list {
			expr := checker.unparen_expr(expr)
			if checker.is_ast_range(expr) {
				return false
			}
			if expr.tav.mode == checker.Addressing_Type {
				assert(is_typeid)
				continue
			}
			tv = checker.type_and_value_of_expr(expr)
			if tv.mode != checker.Addressing_Constant {
				return false
			}
			if !checker.is_type_integer(checker.core_type(tv.type)) {
				return false
			}
		}

	}

	if is_typeid {
		return false
	}

	return true
}

// Odin/src/llvm_backend_stmt.cpp:2259-2470
lb_build_switch_stmt :: proc(
	p: ^lbProcedure,
	ss: ^checker.AstSwitchStmt,
	scope: ^checker.Scope,
) {
	lb_open_scope(p, scope)

	if ss.init != nil {
		lb_build_stmt(p, ss.init)
	}
	tag := lb_const_int(p, checker.t_llvm_bool, 1)
	if ss.tag != nil {
		tag = snapshot_before_case_expr(p, lb_build_expr(p, ss.tag))
	}
	done := lb_create_block(p, "switch.done") // NOTE(bill): Append later

	fmt.assertf(
		ss.body.kind == checker.Ast_BlockStmt,
		"expected '%s' got '%s'",
		checker.ast_strings[checker.Ast_BlockStmt],
		checker.ast_strings[ss.body.kind],
	)
	body := &ss.body.BlockStmt

	case_count := len(body.stmts)
	default_clause: ^checker.Ast
	default_stmts: []^checker.Ast
	default_fall, default_block, fall: ^lbBlock

	default_found := false
	is_trivial := lb_switch_stmt_can_be_trivial_jump_table(ss, &default_found)

	body_blocks := make([]^lbBlock, case_count, checker.permanent_allocator())
	for clause, i in body.stmts {
		fmt.assertf(
			clause.kind == checker.Ast_CaseClause,
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_CaseClause],
			checker.ast_strings[clause.kind],
		)
		cc := &clause.CaseClause
		block_name :=
			"switch.default.body" if len(cc.list) == 0 else "switch.case.body"

		if is_trivial && len(cc.list) >= 1 {
			bn := checker.gb_string_make(p.allocator, "switch.case.")

			first := cc.list[0]
			if first.tav.mode == checker.Addressing_Type {
				bn = checker.gb_string_appendc(bn, "type.")
			} else if checker.is_type_rune(first.tav.type) {
				bn = checker.gb_string_appendc(bn, "rune.")
			} else {
				bn = checker.gb_string_appendc(bn, "value.")
			}

			for expr, j in cc.list {
				if j > 0 {
					bn = checker.gb_string_appendc(bn, "..")
				}
				if expr.tav.mode == checker.Addressing_Type {
					bn = checker.write_type_to_string(bn, expr.tav.type, false)
				} else {
					value := checker.AstTypeAndValue_value(&expr.tav)^
					if checker.is_type_rune(expr.tav.type) &&
					   value.kind == checker.ExactValue_Integer {
						r := rune(checker.exact_value_to_i64(value))
						rune_temp, size := utf8.encode_rune(r)
						bn = checker.gb_string_append_length(bn, &rune_temp[0], size)
					} else {
						bn = checker.write_exact_value_to_string(bn, value, 1024)
					}
				}
			}
			block_name = strings.to_string(bn)
		}

		body_blocks[i] = lb_create_block(p, block_name)
		if len(cc.list) == 0 {
			default_block = body_blocks[i]
		}
	}

	for clause, i in body.stmts {
		fmt.assertf(
			clause.kind == checker.Ast_CaseClause,
			"expected '%s' got '%s'",
			checker.ast_strings[checker.Ast_CaseClause],
			checker.ast_strings[clause.kind],
		)
		cc := &clause.CaseClause

		body := body_blocks[i]
		fall = done
		if i + 1 < case_count {
			fall = body_blocks[i + 1]
		}

		if len(cc.list) == 0 {
			// default case
			default_clause = clause
			default_stmts = cc.stmts
			default_fall = fall
			assert(default_block == body)
			continue
		}

		next_cond: ^lbBlock
		for case_expr in cc.list {
			expr := checker.unparen_expr(case_expr)
			next_cond = lb_create_block(p, "switch.case.next")

			cond: lbValue
			if p.current != nil && !p.current.terminated {
				if is_trivial {
					on_val: lbValue
					if expr.tav.mode == checker.Addressing_Type {
						assert(checker.is_type_typeid(tag.type))
						e := lb_const_int(
							p,
							checker.t_typeid,
							transmute(i64)lb_typeid(expr.tav.type),
						)
						on_val = lb_emit_conv(p, e, tag.type)
					} else {
						assert(expr.tav.mode == checker.Addressing_Constant)
						assert(!checker.is_ast_range(expr))

						on_val = lb_build_expr(p, expr)
						on_val = lb_emit_conv(p, on_val, tag.type)
					}
					cond = lb_emit_comp(p, checker.Token_CmpEq, tag, on_val)
				} else if checker.is_ast_range(expr) {
					fmt.assertf(
						expr.kind == checker.Ast_BinaryExpr,
						"expected '%s' got '%s'",
						checker.ast_strings[checker.Ast_BinaryExpr],
						checker.ast_strings[expr.kind],
					)
					ie := &expr.BinaryExpr
					op := checker.Token_Invalid
					#partial switch ie.op.kind {
					case checker.Token_Ellipsis, checker.Token_RangeFull:
						op = checker.Token_LtEq
					case checker.Token_RangeHalf:
						op = checker.Token_Lt
					case:
						panic("Invalid interval operator")
					}
					lhs := snapshot_before_case_expr(p, lb_build_expr(p, ie.left))
					rhs := lb_build_expr(p, ie.right)

					cond_lhs := lb_emit_comp(p, checker.Token_LtEq, lhs, tag)
					cond_rhs := lb_emit_comp(p, op, tag, rhs)
					cond = lb_emit_arith(
						p,
						checker.Token_And,
						cond_lhs,
						cond_rhs,
						checker.t_bool,
					)
				} else {
					if expr.tav.mode == checker.Addressing_Type {
						assert(checker.is_type_typeid(tag.type))
						e := lb_const_int(
							p,
							checker.t_typeid,
							transmute(i64)lb_typeid(expr.tav.type),
						)
						e = lb_emit_conv(p, e, tag.type)
						cond = lb_emit_comp(p, checker.Token_CmpEq, tag, e)
					} else {
						cond = lb_emit_comp(
							p,
							checker.Token_CmpEq,
							tag,
							lb_build_expr(p, expr),
						)
					}
				}
			}

			lb_emit_if(p, cond, body, next_cond)
			lb_start_block(p, next_cond)
		}
		lb_start_block(p, body)

		lb_push_target_list(p, ss.label, done, nil, fall)
		lb_open_scope(p, body.scope, true)
		lb_build_stmt_list(p, cc.stmts)
		lb_close_scope(p, lbDeferExit_Default, body, clause)
		lb_pop_target_list(p)

		lb_emit_jump(p, done)
		lb_start_block(p, next_cond)
	}

	if default_block != nil {
		lb_emit_jump(p, default_block)
		lb_start_block(p, default_block)

		lb_push_target_list(p, ss.label, done, nil, default_fall)
		lb_open_scope(p, default_block.scope, true)
		lb_build_stmt_list(p, default_stmts)
		lb_close_scope(p, lbDeferExit_Default, default_block, default_clause)
		lb_pop_target_list(p)
	}

	lb_emit_jump(p, done)
	lb_start_block(p, done)
	lb_close_scope(p, lbDeferExit_Default, done, ss.body)

	snapshot_before_case_expr :: proc(
		p: ^lbProcedure,
		value: lbValue,
	) -> lbValue {
		if !value.is_address || p.current == nil || p.current.terminated do return value

		// The next case expression or interval bound can mutate the original storage.
		snapshot := lb_add_local_generated(p, value.type, false)
		lb_addr_store(p, snapshot, value)
		return lb_addr_load(p, snapshot)
	}
}

// Odin/src/llvm_backend_stmt.cpp:2472-2492
lb_store_type_case_implicit :: proc(
	p: ^lbProcedure,
	clause: ^checker.Ast,
	value: lbValue,
	is_default_case: bool,
) {
	e := checker.implicit_entity_of_node(clause)
	assert(e != nil)
	if sync.atomic_load(&e.flags) & checker.EntityFlag_Value != 0 {
		// by value
		if checker.are_types_identical(e.type, value.type) {
			x := lb_add_local_entity(p, e.type, e, false)
			lb_addr_store(p, x, value)
		} else {
			if !checker.are_types_identical(e.type, checker.type_deref(value.type)) {
				fmt.panicf("%s", strings.to_string(checker.type_to_string(value.type)))
			}
			x := lb_add_local_entity(p, e.type, e, false)
			lb_addr_store(p, x, lb_emit_load_ptr(p, value))
		}
	} else {
		if !is_default_case {
			clause_type := e.type
			if !checker.are_types_identical(
				checker.type_deref(clause_type),
				checker.type_deref(value.type),
			) {
				fmt.panicf(
					"%s %s",
					strings.to_string(checker.type_to_string(clause_type)),
					strings.to_string(checker.type_to_string(value.type)),
				)
			}
		}
		lb_add_entity_local(p, e, value)
	}
}

// Odin/src/llvm_backend_stmt.cpp:2494-2513
lb_store_range_stmt_val :: proc(
	p: ^lbProcedure,
	stmt_val: ^checker.Ast,
	value: lbValue,
) -> lbAddr {
	e := checker.entity_of_node(stmt_val)
	if e == nil {
		return {}
	}

	if sync.atomic_load(&e.flags) & checker.EntityFlag_Value == 0 {
		if addr, ok := lb_load_address(p, value); ok {
			ptr := lb_addr_get_ptr(p, addr)
			lb_add_entity_local(p, e, ptr)
			return addr
		}
	}

	// by value
	addr := lb_add_local_entity(p, e.type, e, false)
	lb_addr_store(p, addr, value)
	return addr
}

// Odin/src/llvm_backend_stmt.cpp:2515-2525
lb_type_case_body :: proc(
	p: ^lbProcedure,
	label, clause: ^checker.Ast,
	body, done: ^lbBlock,
) {
	fmt.assertf(
		clause.kind == checker.Ast_CaseClause,
		"expected '%s' got '%s'",
		checker.ast_strings[checker.Ast_CaseClause],
		checker.ast_strings[clause.kind],
	)
	cc := &clause.CaseClause

	// NOTE(tf2spi): Debug info for label not generated here on purpose
	lb_push_target_list(p, label, done, nil, nil)
	lb_build_stmt_list(p, cc.stmts)
	lb_close_scope(p, lbDeferExit_Default, body, clause)
	lb_pop_target_list(p)

	lb_emit_jump(p, done)
}

// Odin/src/llvm_backend_stmt.cpp:2527-2767
lb_build_type_switch_stmt :: proc(
	p: ^lbProcedure,
	ss: ^checker.AstTypeSwitchStmt,
) {
	lb_open_scope(p, ss.scope)

	assert(ss.tag.kind == checker.Ast_AssignStmt)
	as := &ss.tag.AssignStmt
	assert(len(as.lhs) == 1)
	assert(len(as.rhs) == 1)

	parent := lb_build_expr(p, as.rhs[0])
	if p.current == nil || p.current.terminated {
		lb_close_scope(p, lbDeferExit_Default, nil, ss.body)
		return
	}
	is_parent_ptr := checker.is_type_pointer(parent.type)
	parent_base_type := checker.type_deref(parent.type)

	switch_kind := checker.check_valid_type_switch_type(parent.type)
	assert(switch_kind != checker.TypeSwitch_Invalid)

	parent_value := parent

	parent_ptr := parent
	if !is_parent_ptr {
		if original, ok := lb_load_address(p, parent); ok {
			parent_ptr = lb_addr_get_ptr(p, original)
		} else {
			parent_ptr = lb_address_from_load_or_generate_local(p, parent)
		}
	}

	tag, union_data: lbValue
	if switch_kind == checker.TypeSwitch_Union {
		union_data = lb_emit_conv(p, parent_ptr, checker.t_rawptr)
		union_type := checker.type_deref(parent_ptr.type)
		if checker.is_type_union_maybe_pointer(union_type) {
			tag = lb_emit_conv(
				p,
				lb_emit_comp_against_nil(p, checker.Token_NotEq, parent_value),
				checker.t_int,
			)
		} else if checker.union_tag_size(union_type) == 0 {
			tag = {} // there is no tag for a zero sized union
		} else {
			tag_ptr := lb_emit_union_tag_ptr(p, parent_ptr)
			tag = lb_emit_load(
				p,
				{node = tag_ptr.node, type = checker.type_deref(tag_ptr.type)},
			)
		}
	} else if switch_kind == checker.TypeSwitch_Any {
		tag_ptr := lb_emit_struct_ep(p, parent_ptr, 1)
		tag = lb_emit_load(
			p,
			{node = tag_ptr.node, type = checker.type_deref(tag_ptr.type)},
		)
	} else {
		panic("Unknown switch kind")
	}

	assert(ss.body.kind == checker.Ast_BlockStmt)
	body := &ss.body.BlockStmt

	done := lb_create_block(p, "typeswitch.done")
	else_block := done
	default_block: ^lbBlock
	num_cases := 0

	for clause in body.stmts {
		assert(clause.kind == checker.Ast_CaseClause)
		cc := &clause.CaseClause
		num_cases += len(cc.list)
		if len(cc.list) == 0 {
			assert(default_block == nil)
			default_block = lb_create_block(p, "typeswitch.case.default")
			else_block = default_block
		}
	}

	dispatch := p.current
	cases := make(
		[dynamic]lbSwitchCase,
		0,
		num_cases,
		checker.temporary_allocator(),
	)
	defer delete(cases)
	if checker.type_size_of(parent_base_type) == 0 {
		assert(tag.node == 0)
		assert(switch_kind == checker.TypeSwitch_Union) // zero size only possible for union{}
		ut := checker.type_deref(parent.type)
		tag = lb_const_int(p, checker.union_tag_type(ut), 0)
	} else {
		assert(tag.node != 0)
	}

	all_by_reference := false
	for clause in body.stmts {
		assert(clause.kind == checker.Ast_CaseClause)
		cc := &clause.CaseClause
		if len(cc.list) != 1 {
			continue
		}
		case_entity := checker.implicit_entity_of_node(clause)
		all_by_reference = (sync.atomic_load(&case_entity.flags) & checker.EntityFlag_Value) == 0
		break
	}

	// NOTE(bill, 2023-02-17): In the case of a pass by value, the value does need to be copied
	// to prevent errors such as these:
	//
	//	switch v in some_union {
	//	case i32:
	//		fmt.println(v) // 'i32'
	//		some_union = f32(123)
	//		fmt.println(v) // if `v` is an implicit reference, then the data is now completely corrupted
	//	case f32:
	//		fmt.println(v)
	//	}
	//
	backing_data: lbAddr
	if !all_by_reference {
		variants_found := false
		max_size: i64 = 0
		max_align: i64 = 1
		for clause in body.stmts {
			assert(clause.kind == checker.Ast_CaseClause)
			cc := &clause.CaseClause
			if len(cc.list) != 1 {
				continue
			}
			case_entity := checker.implicit_entity_of_node(clause)
			if !checker.is_type_untyped_nil(case_entity.type) {
				max_size = max(max_size, checker.type_size_of(case_entity.type))
				max_align = max(max_align, checker.type_align_of(case_entity.type))
				variants_found = true
			}
		}
		if variants_found {
			t := checker.alloc_type_array(checker.t_u8, max_size)
			backing_data = lb_add_local_generated_temp(p, t, max_align)
		}
	}
	backing_ptr: lbValue
	if backing_data.node != 0 {
		backing_ptr = lb_addr_get_ptr(p, backing_data)
	}

	for clause in body.stmts {
		assert(clause.kind == checker.Ast_CaseClause)
		cc := &clause.CaseClause

		case_entity := checker.implicit_entity_of_node(clause)
		lb_open_scope(p, cc.scope, true)

		if len(cc.list) == 0 {
			lb_start_block(p, default_block)
			if (sync.atomic_load(&case_entity.flags) & checker.EntityFlag_Value) != 0 {
				lb_store_type_case_implicit(p, clause, parent_value, true)
			} else {
				lb_store_type_case_implicit(p, clause, parent_ptr, true)
			}
			lb_type_case_body(p, ss.label, clause, p.current, done)
			continue
		}

		body_name := "typeswitch.case"

		if !checker.are_types_identical(case_entity.type, parent_base_type) {
			canonical_name := checker.temp_canonical_string(case_entity.type)
			bn := checker.gb_string_make(p.allocator, "typeswitch.case.")
			bn = checker.gb_string_append(bn, canonical_name)
			body_name = strings.to_string(bn)
		}

		body := lb_create_block(p, body_name)

		saw_nil := false
		for type_expr in cc.list {
			case_type := checker.type_of_expr(type_expr)
			on_val: lbValue
			if switch_kind == checker.TypeSwitch_Union {
				ut := checker.base_type(checker.type_deref(parent.type))
				if checker.is_type_untyped_nil(case_type) {
					assert(checker.type_has_nil(ut))
					saw_nil = true
					on_val = lb_const_int(p, tag.type, 0)
				} else {
					vt := checker.type_info_variant_shim_type(ut, case_type)
					index := checker.union_variant_index_checked(
						ut,
						vt if vt != nil else case_type,
					)
					on_val = lb_const_int(p, tag.type, index)
				}
			} else if switch_kind == checker.TypeSwitch_Any {
				if checker.is_type_untyped_nil(case_type) {
					saw_nil = true
					on_val = lb_const_int(p, checker.t_typeid, 0)
				} else {
					on_val = lb_const_int(
						p,
						checker.t_typeid,
						transmute(i64)lb_typeid(case_type),
					)
				}
			}
			assert(on_val.node != 0)
			append(&cases, lbSwitchCase{on_val, body})
		}

		lb_start_block(p, body)

		by_reference := (sync.atomic_load(&case_entity.flags) & checker.EntityFlag_Value) == 0

		if len(cc.list) == 1 && !saw_nil {
			data: lbValue
			if switch_kind == checker.TypeSwitch_Union {
				data = union_data
			} else if switch_kind == checker.TypeSwitch_Any {
				data_ptr := lb_emit_struct_ep(p, parent_ptr, 0)
				data = lb_emit_load(
					p,
					{node = data_ptr.node, type = checker.type_deref(data_ptr.type)},
				)
			}
			assert(checker.is_type_pointer(data.type))

			ct := case_entity.type
			ct_ptr := checker.alloc_type_pointer(ct)

			stored: lbValue
			if switch_kind == checker.TypeSwitch_Union {
				vt := checker.type_info_variant_shim_type(
					checker.base_type(parent_base_type),
					ct,
				)
				if vt != nil {
					variant_ptr := lb_emit_union_variant_ptr(p, parent_ptr, vt)
					stored = lb_emit_load(
						p,
						{
							node = variant_ptr.node,
							type = checker.type_deref(variant_ptr.type),
						},
					)
					data = stored
				}
			}

			ptr: lbValue

			if backing_data.node != 0 { 	// by value
				assert(!by_reference)
				// make a copy of the case value
				lb_mem_copy_non_overlapping(
					p,
					backing_ptr, // dst
					data, // src
					lb_const_int(
						p,
						checker.t_int,
						checker.type_size_of(case_entity.type),
					),
				)
				ptr = lb_emit_conv(p, backing_ptr, ct_ptr)
			} else { 	// by reference
				assert(by_reference)
				if stored.node != 0 {
					ptr = stored
				} else if switch_kind == checker.TypeSwitch_Union {
					ptr = lb_emit_union_variant_ptr(p, parent_ptr, ct)
				} else {
					ptr = lb_emit_conv(p, data, ct_ptr)
				}
			}
			assert(
				checker.are_types_identical(
					case_entity.type,
					checker.type_deref(ptr.type),
				),
			)
			checker.map_set(&p.values, case_entity, ptr)
		} else {
			if by_reference {
				lb_store_type_case_implicit(p, clause, parent_ptr, false)
			} else {
				lb_store_type_case_implicit(p, clause, parent_value, false)
			}
		}

		lb_type_case_body(p, ss.label, clause, body, done)
	}

	// Case discovery emits the bodies in source order; their dispatch edges arrive late.
	lb_start_block(p, dispatch)
	lb_emit_switch(p, tag, cases[:], else_block)
	lb_start_block(p, done)
	lb_close_scope(p, lbDeferExit_Default, done, ss.body)
}

// Odin/src/llvm_backend_stmt.cpp:2782-2879
lb_build_static_variables :: proc(p: ^lbProcedure, vd: ^checker.AstValueDecl) {
	m := p.module
	context.allocator = m.allocator
	for ident, i in vd.names {
		assert(!checker.is_blank_ident(ident))
		e := checker.entity_of_node(ident)
		assert(sync.atomic_load(&e.flags) & checker.EntityFlag_Static != 0)
		lb_lock_symbols(m)
		defer lb_unlock_symbols(m)
		if _, found := lb_lookup_entity_symbol(m, e); found {
			continue
		}

		mangled_name := fmt.aprintf(
			"%s-.%s-%d",
			p.name,
			e.token.string,
			e.token.pos.offset,
		)
		global := lb_data_declare(
			m,
			e.type,
			mangled_name,
			thread_local = e.Variable.thread_local_model != "",
		)
		item := &m.elf_data[global.id]
		item.align = max(item.align, int(e.Variable.custom_align))

		if len(vd.values) > 0 {
			assert(len(vd.names) == len(vd.values))
			tav := checker.type_and_value_of_expr(vd.values[i])
			assert(
				tav.mode == checker.Addressing_Constant ||
				tav.mode == checker.Addressing_Invalid,
			)
			if tav.value.kind != .ExactValue_Invalid {
				cc := LB_CONST_CONTEXT_DEFAULT_NO_LOCAL
				cc.is_rodata = e.Variable.is_rodata
				if checker.is_type_any(e.type) &&
				   !checker.is_type_untyped_nil(tav.type) {
					var_type := checker.default_type(tav.type)
					// Upstream also makes the box thread-local. A thread-local initializer
					// cannot hold the address of another thread-local, so every thread's
					// `any` points to one shared box.
					box := lb_data_declare(
						m,
						var_type,
						fmt.aprintf("__$static_any::%s", mangled_name),
					)
					lb_data_write_initializer(
						m,
						box,
						lb_const_value(m, var_type, tav.value, cc),
					)
					image := lb_data_image(m, e.type)
					lb_data_write_reloc(&image, 0, box)
					lb_data_write_bits(&image, 8, 8, u128(lb_typeid(var_type)))
					lb_data_set_image(m, global, image)
				} else {
					lb_data_write_initializer(
						m,
						global,
						lb_const_value(m, e.type, tav.value, cc),
					)
				}
			}
		}
		lb_add_entity_symbol(m, e, global)
		lb_add_member(m, mangled_name, global)
	}
}

// Odin/src/llvm_backend_stmt.cpp:2881-2900
lb_append_tuple_values :: proc(
	p: ^lbProcedure,
	dst_values: ^[dynamic]lbValue,
	src_value: lbValue,
) -> int {
	init_count := len(dst_values^)
	t := src_value.type
	if t.kind == checker.Type_Tuple {
		tf := checker.map_get(&p.tuple_fix_map, src_value.node)
		if tf != nil {
			for value in tf.values {
				append(dst_values, value)
			}
		} else {
			for i in 0 ..< len(t.Tuple.variables) {
				v := lb_emit_tuple_ev(p, src_value, i32(i))
				append(dst_values, v)
			}
		}
	} else {
		append(dst_values, src_value)
	}
	return len(dst_values^) - init_count
}

// Odin/src/llvm_backend_stmt.cpp:2903-2908
lb_is_large_plain_load :: proc(p: ^lbProcedure, value: lbValue) -> bool {
	LB_MAX_STORE_SIZE :: 64
	if !value.is_address ||
	   checker.type_size_of(value.type) <= LB_MAX_STORE_SIZE {
		return false
	}
	_, ok := lb_load_address(p, value)
	return ok
}

// Odin/src/llvm_backend_stmt.cpp:2953-2968
lb_acquire_multi_assign_copy_slot :: proc(
	p: ^lbProcedure,
	type: ^Type,
) -> int {
	for &slot, i in p.multi_assign_copy_slots {
		if !slot.in_use && checker.are_types_identical(slot.type, type) {
			slot.in_use = true
			return i
		}
	}

	ptr := lb_add_local_generated(p, type, false)
	if p.multi_assign_copy_slots.allocator.procedure == nil {
		p.multi_assign_copy_slots.allocator = p.allocator
	}
	append(&p.multi_assign_copy_slots, {type = type, ptr = ptr, in_use = true})
	return len(p.multi_assign_copy_slots) - 1
}

// Odin/src/llvm_backend_stmt.cpp:2972-3003
// NOTE: Copies a large loaded value into a local right after its load, so it is stored by copying memory and
// not as a first-class aggregate, which LLVM splits per element and can take minutes to optimize
lb_copy_loaded_value_to_local :: proc(
	p: ^lbProcedure,
	value: ^lbValue,
	reuse_slot: bool,
) -> int {
	if !reuse_slot {
		value^ = lb_snapshot_value(p, value^)
		return -1
	}

	assert(value.is_address)
	original, ok := lb_load_address(p, value^)
	assert(ok)
	slot_index := lb_acquire_multi_assign_copy_slot(p, value.type)
	copy := p.multi_assign_copy_slots[slot_index].ptr
	// The original address is provenance; its bytes may already have changed.
	storage := lbAddr {
		node = value.node,
		type = value.type,
	}
	size := lb_const_int(p, checker.t_int, checker.type_size_of(value.type))
	lb_mem_copy_non_overlapping(
		p,
		lb_addr_get_ptr(p, copy),
		lb_addr_get_ptr(p, storage),
		size,
	)
	if p.current != nil && !p.current.terminated {
		p.load_addresses[copy.node] = original
		value.node = copy.node
	}
	return slot_index
}

// Odin/src/llvm_backend_stmt.cpp:3005-3077
lb_build_assignment :: proc(
	p: ^lbProcedure,
	lvals: ^[dynamic]lbAddr,
	values: []^checker.Ast,
) {
	if len(values) == 0 do return

	allocator := checker.temporary_allocator()
	inits := make([dynamic]lbValue, 0, len(lvals^), allocator)
	defer delete(inits)
	copy_slots := make([dynamic]int, 0, len(lvals^), allocator)
	defer delete(copy_slots)
	defer {
		for i in copy_slots {
			slot := &p.multi_assign_copy_slots[i]
			delete_key(&p.load_addresses, slot.ptr.node)
			slot.in_use = false
		}
	}

	multi := len(lvals^) > 1
	for rhs in values {
		init := lb_build_expr(p, rhs)
		if p.current == nil || p.current.terminated do return
		first := len(inits)
		lb_append_tuple_values(p, &inits, init)
		if p.current == nil || p.current.terminated do return

		for i in first ..< len(inits) {
			lval := lvals^[i]
			value := &inits[i]
			if lval.node == 0 || !value.is_address do continue

			plain :=
				lval.kind == lbAddr_Default &&
				checker.are_types_identical(lb_addr_type(lval), value.type)
			if !multi && plain do continue

			// A later RHS or an earlier store may change the backing memory.
			if plain && lb_is_large_plain_load(p, value^) {
				append(&copy_slots, lb_copy_loaded_value_to_local(p, value, true))
			} else {
				value^ = lb_snapshot_value(p, value^)
			}
			if p.current == nil || p.current.terminated do return
		}
	}

	assert(len(lvals^) == len(inits))
	for init, i in inits {
		lb_addr_store(p, lvals^[i], init)
		if p.current == nil || p.current.terminated do return
	}
}

// Odin/src/llvm_backend_stmt.cpp:3079-3145
lb_build_return_stmt_internal :: proc(
	p: ^lbProcedure,
	res: lbValue,
	pos: checker.TokenPos,
) {
	if p.current == nil || p.current.terminated do return
	result := res
	ret := p.abi_function_type.result
	if ret.kind == .Pointer && result.node != p.return_ptr.node {
		assert(checker.are_types_identical(result.type, ret.type))
		result.type = ret.type
		lb_emit_store(p, p.return_ptr, result)
		result = {
			node       = p.return_ptr.node,
			type       = ret.type,
			is_address = true,
		}
	} else if ret.kind == .Coerce && len(p.defer_stmts) > 0 {
		result = lb_snapshot_value(p, result)
	}
	lb_emit_defer_stmts(p, lbDeferExit_Return, nil, pos)
	if p.current != nil && !p.current.terminated do lb_emit_return(p, result)
}

// Odin/src/llvm_backend_stmt.cpp:3146-3338
lb_build_return_stmt :: proc(
	p: ^lbProcedure,
	return_results: []^checker.Ast,
	pos: checker.TokenPos,
) {
	pt := &checker.base_type(p.type).Proc
	if pt.result_count == 0 {
		lb_build_return_stmt_internal(p, {}, pos)
		return
	}

	fields := pt.results.Tuple.variables
	if LB_ENABLE_BASIC_RVO &&
	   len(fields) == 1 &&
	   len(return_results) == 1 &&
	   p.return_ptr.node != 0 {
		rhs := checker.unparen_expr(return_results[0])
		if len(p.defer_stmts) == 0 &&
		   rhs.kind == .Ast_CallExpr &&
		   lb_call_sret_eligible(p, rhs, fields[0].type) {
			ptr := lb_addr_get_ptr(p, p.return_ptr)
			lb_build_call_expr(p, rhs, &ptr)
			lb_build_return_stmt_internal(
				p,
				{node = ptr.node, type = fields[0].type, is_address = true},
				pos,
			)
			return
		}
		if rhs.kind == .Ast_Ident &&
		   p.sret_rvo_entity != nil &&
		   checker.entity_of_node(rhs) == p.sret_rvo_entity {
			lb_build_return_stmt_internal(
				p,
				{node = p.return_ptr.node, type = fields[0].type, is_address = true},
				pos,
			)
			return
		}
	}

	results := make([dynamic]lbValue, 0, len(fields), p.allocator)
	if len(return_results) == 0 {
		for e in fields {
			ptr := checker.map_must_get(&p.values, e)
			append(&results, lb_emit_load_ptr(p, ptr^))
		}
	} else {
		for rhs in return_results {
			value := lb_build_expr(p, rhs)
			if p.current == nil || p.current.terminated do return

			start := len(results)
			lb_append_tuple_values(p, &results, value)
			for &v in results[start:] do v = lb_snapshot_value(p, v)
		}
	}
	assert(len(results) == len(fields))
	for &value, i in results {
		e := fields[i]
		value = lb_emit_conv(p, value, e.type)
		if p.current == nil || p.current.terminated do return
		if len(return_results) != 0 &&
		   pt.has_named_results &&
		   e.token.string != "" {
			ptr := checker.map_must_get(&p.values, e)
			lb_emit_store(p, {node = ptr.node, type = e.type}, value)
		}
	}
	if len(results) == 1 {
		lb_build_return_stmt_internal(p, results[0], pos)
	} else {
		value := lb_build_struct_value(
			p,
			pt.results,
			raw_data(results),
			len(results),
		)
		lb_build_return_stmt_internal(p, value, pos)
	}
}

// Odin/src/llvm_backend_stmt.cpp:3340-3447
lb_build_if_stmt :: proc(p: ^lbProcedure, node: ^checker.Ast) {
	assert(node.kind == .Ast_IfStmt)
	is := &node.IfStmt
	lb_open_scope(p, is.scope) // Scope #1
	defer lb_close_scope(p, lbDeferExit_Default, nil, node)

	then := lb_create_block(p, "if.then")
	done := lb_create_block(p, "if.done")
	else_ := done
	if is.else_stmt != nil {
		else_ = lb_create_block(p, "if.else")
	}
	if is.label != nil {
		tl := lb_push_target_list(p, is.label, done, nil, nil)
		tl.is_block = true
	}
	if is.init != nil {
		init := lb_create_block(p, "if.init")
		lb_emit_jump(p, init)
		lb_start_block(p, init)
		lb_build_stmt(p, is.init)
	}

	cond := lb_build_cond(p, is.cond, then, else_)
	// Note `cond.value` only set for non-and/or conditions and const negs so that the `LLVMIsConstant()`
	// and `LLVMConstIntGetZExtValue()` calls below will be valid and `LLVMInstructionEraseFromParent()`
	// will target the correct (& only) branch statement
	const_value, is_const := lb_immediate_integer(p, cond)
	if is_const {
		// NOTE(bill): Do a compile time short circuit for when the condition is constantly known.
		// This done manually rather than relying on the SSA passes because sometimes the SSA passes
		// miss some even if they are constantly known, especially with few optimization passes.
		if const_value != 0 {
			lb_start_block(p, then)
			lb_build_stmt(p, is.body)
			lb_emit_jump(p, done)
		} else {
			if is.else_stmt != nil {
				lb_start_block(p, else_)
				lb_open_scope(p, checker.scope_of_node(is.else_stmt))
				lb_build_stmt(p, is.else_stmt)
				lb_close_scope(p, lbDeferExit_Default, nil, is.else_stmt)
			}
			lb_emit_jump(p, done)
		}
	} else {
		if lb_has_enabled_predecessor(then) {
			lb_start_block(p, then)
			lb_build_stmt(p, is.body)
			lb_emit_jump(p, done)
		}
		if is.else_stmt != nil && lb_has_enabled_predecessor(else_) {
			lb_start_block(p, else_)
			lb_open_scope(p, checker.scope_of_node(is.else_stmt))
			lb_build_stmt(p, is.else_stmt)
			lb_close_scope(p, lbDeferExit_Default, nil, is.else_stmt)
			lb_emit_jump(p, done)
		}
	}
	if is.label != nil {
		lb_pop_target_list(p)
	}
	if lb_has_enabled_predecessor(done) {
		lb_start_block(p, done)
	} else {
		p.current = nil
	}
}

// Odin/src/llvm_backend_stmt.cpp:3449-3514
lb_build_for_stmt :: proc(p: ^lbProcedure, node: ^checker.Ast) {
	assert(node.kind == .Ast_ForStmt)
	fs := &node.ForStmt

	lb_open_scope(p, fs.scope) // Open Scope here
	body := lb_create_block(p, "for.body", is_loop = fs.cond == nil)
	done := lb_create_block(p, "for.done") // NOTE(bill): Append later
	loop := body
	if fs.cond != nil {
		loop = lb_create_block(p, "for.loop", is_loop = true)
	}
	post := loop
	if fs.post != nil {
		post = lb_create_block(p, "for.post")
	}

	lb_push_target_list(p, fs.label, done, post, nil)

	if fs.init != nil {
		init := lb_create_block(p, "for.init")
		lb_emit_jump(p, init)
		lb_start_block(p, init)

		lb_build_stmt(p, fs.init)
	}

	lb_emit_jump(p, loop)
	lb_start_block(p, loop)

	if loop != body {
		// right now the condition (all expressions) will not set it's debug location, so we will do it here
		lb_build_cond(p, fs.cond, body, done)
		lb_start_block(p, body)
	}

	lb_build_stmt(p, fs.body)

	lb_pop_target_list(p)

	lb_emit_jump(p, post)

	if fs.post != nil {
		lb_start_block(p, post)
		lb_build_stmt(p, fs.post)
		lb_emit_jump(p, loop)
	}

	lb_start_block(p, done)
	lb_close_scope(p, lbDeferExit_Default, nil, node)
}

// Odin/src/llvm_backend_stmt.cpp:3516-3622
lb_build_assign_stmt_array :: proc(
	p: ^lbProcedure,
	op: checker.TokenKind,
	lhs: lbAddr,
	value: lbValue,
) {
	assert(op != .Token_Eq)

	lhs_type := lb_addr_type(lhs)
	array_type := checker.base_type(lhs_type)
	assert(checker.is_type_array_like(array_type))
	count := checker.get_array_type_count(array_type)
	elem_type := checker.base_array_type(array_type)

	rhs := lb_emit_conv(p, value, lhs_type)
	rhs_local := lb_add_local_generated(p, lhs_type, false)
	lb_addr_store(p, rhs_local, rhs)
	y := lb_addr_get_ptr(p, rhs_local)

	if lhs.kind == lbAddr_Default {
		x := lb_addr_get_ptr(p, lhs)
		if res, ok := lb_emit_arith_array_v128(p, op, x, y, lhs_type); ok {
			lb_addr_store(p, lhs, res)
			return
		}
	}

	if lhs.kind == lbAddr_Swizzle ||
	   lhs.kind == lbAddr_SwizzleLarge ||
	   lhs.kind == lbAddr_SwizzleSoa {
		// NOTE(bill): `x.s op= y` behaves like `x.s = x.s op y`. Every element is loaded before
		// any store, and a component repeated in the swizzle keeps its last occurrence.
		assert(checker.is_type_array(lhs_type))

		n := int(count)
		lhs_ptrs := make([]lbValue, n, checker.temporary_allocator())
		x_loads := make([]lbValue, n, checker.temporary_allocator())
		y_loads := make([]lbValue, n, checker.temporary_allocator())
		ops := make([]lbValue, n, checker.temporary_allocator())
		defer delete(lhs_ptrs, checker.temporary_allocator())
		defer delete(x_loads, checker.temporary_allocator())
		defer delete(y_loads, checker.temporary_allocator())
		defer delete(ops, checker.temporary_allocator())

		base := lbValue {
			node = lhs.node,
			type = checker.alloc_type_pointer(lhs.type),
		}
		#partial switch lhs.kind {
		case lbAddr_Swizzle:
			assert(int(lhs.swizzle.count) == n)
			for i in 0 ..< n {
				lhs_ptrs[i] = lb_emit_array_epi(p, base, int(lhs.swizzle.indices[i]))
			}
		case lbAddr_SwizzleLarge:
			assert(len(lhs.swizzle_large.indices) == n)
			for i in 0 ..< n {
				lhs_ptrs[i] = lb_emit_array_epi(
					p,
					base,
					int(lhs.swizzle_large.indices[i]),
				)
			}
		case lbAddr_SwizzleSoa:
			assert(len(lhs.swizzle_soa.indices) == n)
			lb_emit_soa_index_bounds_check(
				p,
				base,
				lhs.swizzle_soa.index,
				lhs.swizzle_soa.index_expr,
			)
			for i in 0 ..< n {
				lhs_ptrs[i] = lb_soa_field_elem_ptr(
					p,
					base,
					lhs.swizzle_soa.indices[i],
					lhs.swizzle_soa.index,
				)
			}
		}

		for i in 0 ..< n {
			x_loads[i] = lb_emit_load_ptr(p, lhs_ptrs[i])
		}
		for i in 0 ..< n {
			y_loads[i] = lb_emit_load_ptr(p, lb_emit_array_epi(p, y, i))
		}
		for i in 0 ..< n {
			ops[i] = lb_emit_arith(p, op, x_loads[i], y_loads[i], elem_type)
		}
		for i in 0 ..< n {
			lb_addr_store(p, {node = lhs_ptrs[i].node, type = elem_type}, ops[i])
		}
		return
	}

	x := lb_addr_get_ptr(p, lhs)
	loop_data := lb_loop_start(p, int(count), checker.t_i32)

	a_ptr := lb_emit_array_ep(p, x, loop_data.idx)
	b_ptr := lb_emit_array_ep(p, y, loop_data.idx)

	a := lb_emit_load_ptr(p, a_ptr)
	b := lb_emit_load_ptr(p, b_ptr)
	c := lb_emit_arith(p, op, a, b, elem_type)
	lb_addr_store(p, {node = a_ptr.node, type = elem_type}, c)

	lb_loop_end(p, loop_data)
}

// Odin/src/llvm_backend_stmt.cpp:3623-3699
lb_build_assign_stmt :: proc(p: ^lbProcedure, as: ^checker.AstAssignStmt) {
	if as.op.kind == .Token_Eq {
		if checker.build_context.enable_rvo {
			// @RVO for single assignments `x = call()`
			if len(as.lhs) == 1 &&
			   len(as.rhs) == 1 &&
			   !checker.is_blank_ident(as.lhs[0]) {
				rhs_expr := checker.unparen_expr(as.rhs[0])
				if rhs_expr.kind == .Ast_CallExpr {
					lval := lb_build_addr(p, as.lhs[0])
					if p.current == nil || p.current.terminated do return
					if lb_is_alloca_addr(p, lval) && lval.kind == lbAddr_Default {
						if lb_call_sret_eligible(p, rhs_expr, lb_addr_type(lval)) {
							dst := lb_addr_get_ptr(p, lval)
							lb_build_call_expr(p, rhs_expr, &dst)
							return
						}
					}
				}
			}
		}

		lvals := make(
			[dynamic]lbAddr,
			0,
			len(as.lhs),
			checker.permanent_allocator(),
		)
		for lhs in as.lhs {
			lval: lbAddr
			if !checker.is_blank_ident(lhs) {
				lval = lb_build_addr(p, lhs)
				if p.current == nil || p.current.terminated do return
			}
			append(&lvals, lval)
		}
		lb_build_assignment(p, &lvals, as.rhs[:])
		return
	}

	assert(len(as.lhs) == 1)
	assert(len(as.rhs) == 1)
	// NOTE(bill): Only 1 += 1 is allowed, no tuples
	// +=, -=, etc
	op_ := i32(as.op.kind)
	op_ += i32(checker.Token_Add) - i32(checker.Token_AddEq) // Convert += to +
	op := checker.TokenKind(op_)
	if op == .Token_CmpAnd || op == .Token_CmpOr {
		type := as.lhs[0].tav.type
		new_value := lb_emit_logical_binary_expr(p, op, as.lhs[0], as.rhs[0], type)

		lhs := lb_build_addr(p, as.lhs[0])
		lb_addr_store(p, lhs, new_value)
	} else {
		lhs := lb_build_addr(p, as.lhs[0])
		if p.current == nil || p.current.terminated do return
		value := lb_build_expr(p, as.rhs[0])
		if p.current == nil || p.current.terminated do return
		lhs_type := lb_addr_type(lhs)

		// NOTE(bill): Allow for the weird edge case of:
		// array *= matrix
		if op == .Token_Mul &&
		   checker.is_type_matrix(value.type) &&
		   checker.is_type_array(lhs_type) {
			old_value := lb_addr_load(p, lhs)
			type := old_value.type
			new_value := lb_emit_arith_matrix(p, op, old_value, value, type, false)
			lb_addr_store(p, lhs, new_value)
			return
		}

		if checker.is_type_array(lhs_type) {
			lb_build_assign_stmt_array(p, op, lhs, value)
			return
		} else {
			old_value := lb_addr_load(p, lhs)
			type := old_value.type

			// NOTE: A typed shift amount is converted by `lb_emit_arith`, as it may be wider than `type`
			change := value
			if !(op == .Token_Shl || op == .Token_Shr) ||
			   lb_is_expr_untyped_const(as.rhs[0]) {
				change = lb_emit_conv(p, value, type)
			}
			new_value := lb_emit_arith(p, op, old_value, change, type)
			lb_addr_store(p, lhs, new_value)
		}
	}
}

// Odin/src/llvm_backend_stmt.cpp:3702-3977
lb_build_stmt :: proc(p: ^lbProcedure, node: ^checker.Ast) {
	prev_stmt := p.curr_stmt
	defer p.curr_stmt = prev_stmt
	p.curr_stmt = node

	if p.current == nil || p.current.terminated {
		return
	}

	prev_state_flags := p.state_flags
	defer p.state_flags = prev_state_flags

	if node.state_flags != 0 {
		in_ := node.state_flags
		out := p.state_flags

		if in_ & checker.StateFlag_bounds_check != 0 {
			out |= checker.StateFlag_bounds_check
			out &~= checker.StateFlag_no_bounds_check
		} else if in_ & checker.StateFlag_no_bounds_check != 0 {
			out |= checker.StateFlag_no_bounds_check
			out &~= checker.StateFlag_bounds_check
		}
		if in_ & checker.StateFlag_no_type_assert != 0 {
			out |= checker.StateFlag_no_type_assert
			out &~= checker.StateFlag_type_assert
		} else if in_ & checker.StateFlag_type_assert != 0 {
			out |= checker.StateFlag_type_assert
			out &~= checker.StateFlag_no_type_assert
		}

		p.state_flags = out
	}

	#partial switch node.kind {
	case checker.Ast_EmptyStmt:
	case checker.Ast_UsingStmt:
	case checker.Ast_WhenStmt:
		ws := &node.WhenStmt
		lb_build_when_stmt(p, ws)

	case checker.Ast_BlockStmt:
		bs := &node.BlockStmt
		body, done: ^lbBlock
		if bs.label != nil {
			body = lb_create_block(p, "block.body")
			done = lb_create_block(p, "block.done")
			lb_emit_jump(p, body)
			lb_start_block(p, body)
			tl := lb_push_target_list(p, bs.label, done, nil, nil)
			tl.is_block = true
		}

		lb_open_scope(p, bs.scope, true)
		lb_build_stmt_list(p, bs.stmts)
		lb_close_scope(p, lbDeferExit_Default, nil, node)

		if done != nil {
			lb_emit_jump(p, done)
			lb_start_block(p, done)
		}

		if bs.label != nil {
			lb_pop_target_list(p)
		}

	case checker.Ast_ValueDecl:
		vd := &node.ValueDecl
		if !vd.is_mutable {
			return
		}

		is_static := false
		if len(vd.names) > 0 {
			for name in vd.names {
				if !checker.is_blank_ident(name) {
					assert(name.kind == checker.Ast_Ident)
					e := checker.entity_of_node(name)
					pos := checker.ast_token(name).pos
					if e == nil {
						fmt.panicf(
							"\n%s missing entity for %s",
							checker.token_pos_to_string(pos),
							name.Ident.token.string,
						)
					}
					if sync.atomic_load(&e.flags) & checker.EntityFlag_Static != 0 {
						// NOTE(bill): If one of the entities is static, they all are
						is_static = true
						break
					}
				}
			}
		}

		if is_static {
			lb_build_static_variables(p, vd)
			return
		}

		allocator := checker.temporary_allocator()
		values := vd.values
		if len(values) == 0 {
			lvals := make([]lbAddr, len(vd.names), allocator)
			defer delete(lvals, allocator)
			for name, i in vd.names {
				if !checker.is_blank_ident(name) {
					e := checker.entity_of_node(name)
					// bool zero_init = true; // Always do it
					zero_init := len(values) == 0
					lvals[i] = lb_add_local_entity(p, e.type, e, zero_init)
				}
			}
		} else {
			if LB_ENABLE_DECLARATION_RVO {
				// @RVO: for `x := call()`
				if len(vd.names) == 1 &&
				   len(values) == 1 &&
				   !checker.is_blank_ident(vd.names[0]) {
					rhs_expr := checker.unparen_expr(values[0])
					e := checker.entity_of_node(vd.names[0])
					if rhs_expr.kind == checker.Ast_CallExpr &&
					   e != nil &&
					   lb_call_sret_eligible(p, rhs_expr, e.type) {
						dst: lbValue
						if e == p.sret_rvo_entity {
							dst = lb_addr_get_ptr(p, p.return_ptr)
							lb_add_entity_local(p, e, dst)
						} else {
							local := lb_add_local_entity(p, e.type, e, true)
							dst = lb_addr_get_ptr(p, local)
							p.sret_dst_fresh = true
						}
						lb_build_call_expr(p, rhs_expr, &dst)
						p.sret_dst_fresh = false
						break
					}
				}
			}

			lvals_preused := make([]bool, len(vd.names), allocator)
			defer delete(lvals_preused, allocator)
			lvals := make([]lbAddr, len(vd.names), allocator)
			defer delete(lvals, allocator)
			inits := make([dynamic]lbValue, 0, len(lvals), allocator)
			defer delete(inits)

			lval_index := 0
			for rhs in values {
				rhs := checker.unparen_expr(rhs)
				init := lb_build_expr(p, rhs)
				if p.current == nil || p.current.terminated do return

				if rhs.kind == checker.Ast_CompoundLit {
					// NOTE(bill, 2023-02-17): lb_const_value might produce a stack local variable for the
					// compound literal, so reusing that variable should minimize the stack wastage
					comp_lit_addr, ok := lb_compound_literal_local_addr(p, rhs)
					// Only when the variable IS the literal. `x: U = []int{0}` declares a union and
					// the literal is one of its variants, so reusing that storage would bind the
					// variable to a bare `[]int` and never build the union at all
					if ok &&
					   checker.are_types_identical(
						   lb_addr_type(comp_lit_addr),
						   checker.type_of_expr(vd.names[lval_index]),
					   ) {
						e := checker.entity_of_node(vd.names[lval_index])
						// NOTE(bill): the literal's storage only has the type's alignment and not @(align=N)'s
						if e != nil && e.Variable.custom_align == 0 {
							val := lb_addr_get_ptr(p, comp_lit_addr)
							lb_add_entity_local(p, e, val)
							lvals_preused[lval_index] = true
							lvals[lval_index] = comp_lit_addr
						}
					}
				}

				init_count := len(inits)
				lval_index += lb_append_tuple_values(p, &inits, init)
				for i in init_count ..< len(inits) {
					inits[i] = lb_snapshot_value(p, inits[i])
				}
			}
			assert(lval_index == len(lvals))

			for name, i in vd.names {
				if !checker.is_blank_ident(name) && !lvals_preused[i] {
					e := checker.entity_of_node(name)
					zero_init := len(values) == 0
					force_no_init := lb_emit_store_writes_every_byte(p, e.type, inits[i])
					lvals[i] = lb_add_local_entity(
						p,
						e.type,
						e,
						zero_init,
						force_no_init,
					)
				}
			}

			assert(len(lvals) == len(inits))
			for init, i in inits {
				lval := lvals[i]
				lb_addr_store(p, lval, init)
			}
		}

	case checker.Ast_AssignStmt:
		as := &node.AssignStmt
		lb_build_assign_stmt(p, as)

	case checker.Ast_ExprStmt:
		es := &node.ExprStmt
		lb_build_expr(p, es.expr)

	case checker.Ast_DeferStmt:
		ds := &node.DeferStmt
		lb_add_defer_node(p, int(p.scope_index), ds.stmt)

	case checker.Ast_ReturnStmt:
		rs := &node.ReturnStmt
		lb_build_return_stmt(p, rs.results, checker.ast_token(node).pos)

	case checker.Ast_IfStmt:
		lb_build_if_stmt(p, node)

	case checker.Ast_ForStmt:
		lb_build_for_stmt(p, node)

	case checker.Ast_RangeStmt:
		rs := &node.RangeStmt
		lb_build_range_stmt(p, rs, rs.scope)

	case checker.Ast_UnrollRangeStmt:
		rs := &node.UnrollRangeStmt
		lb_build_unroll_range_stmt(p, rs, rs.scope)

	case checker.Ast_SwitchStmt:
		ss := &node.SwitchStmt
		lb_build_switch_stmt(p, ss, ss.scope)

	case checker.Ast_TypeSwitchStmt:
		ss := &node.TypeSwitchStmt
		lb_build_type_switch_stmt(p, ss)

	case checker.Ast_BranchStmt:
		bs := &node.BranchStmt
		block: ^lbBlock

		if bs.label != nil {
			bb := lb_lookup_branch_blocks(p, bs.label)
			#partial switch bs.token.kind {
			case checker.Token_break:
				block = bb.break_
			case checker.Token_continue:
				block = bb.continue_
			case checker.Token_fallthrough:
				panic("fallthrough cannot have a label")
			}
		} else {
			for t := p.target_list; t != nil && block == nil; t = t.prev {
				if t.is_block {
					continue
				}

				#partial switch bs.token.kind {
				case checker.Token_break:
					block = t.break_
				case checker.Token_continue:
					block = t.continue_
				case checker.Token_fallthrough:
					block = t.fallthrough_
				}
			}
		}
		if block != nil {
			lb_emit_defer_stmts(p, lbDeferExit_Branch, block, node)
		}
		lb_emit_jump(p, block)
		lb_start_block(p, lb_create_block(p, "unreachable"))
	}
}

// Odin/src/llvm_backend_stmt.cpp:3982-4012
lb_build_defer_stmt :: proc(p: ^lbProcedure, d: lbDefer) {
	// NOTE(bill): The prev block may defer injection before it's terminator
	if p.current == nil {
		// NOTE(bill): ReturnStmt defer stuff will be handled previously
		return
	}
	terminated := p.current.terminated

	context_stack := (^runtime.Raw_Dynamic_Array)(&p.context_stack)
	prev_context_stack_count := context_stack.len
	assert(prev_context_stack_count <= context_stack.cap)
	defer context_stack.len = prev_context_stack_count
	context_stack.len = d.context_stack_count

	b := lb_create_block(p, "defer")
	if !terminated {
		lb_emit_jump(p, b)
	}

	lb_start_block(p, b)
	if d.kind == lbDefer_Node {
		lb_build_stmt(p, d.stmt)
	} else if d.kind == lbDefer_Proc {
		lb_emit_call_value(p, d.proc_.deferred, d.proc_.result_as_args[:])
	}
}

// Odin/src/llvm_backend_stmt.cpp:4014-4077
lb_emit_defer_stmts_TokenPos :: proc(
	p: ^lbProcedure,
	kind: lbDeferExitKind,
	block: ^lbBlock,
	pos: checker.TokenPos,
) {
	prev_token_pos := p.branch_location_pos
	if p.uses_branch_location {
		p.branch_location_pos = pos
	}
	defer p.branch_location_pos = prev_token_pos

	// NOTE: a `musttail` call must be directly followed by the `ret`, so with no deferred
	// statements to run after it, the asan unpoisoning and lifetime ends go before the call

	// TODO(lucas): In LLVM 21 use the 'use-after-scope' asan option which does this for us.

	count := len(p.defer_stmts)
	for i := count; i > 0; {
		i -= 1
		d := &p.defer_stmts[i]

		if kind == lbDeferExit_Default {
			if int(p.scope_index) == d.scope_index && d.scope_index > 0 {
				lb_build_defer_stmt(p, d^)
				pop(&p.defer_stmts)
				continue
			} else {
				break
			}
		} else if kind == lbDeferExit_Return {
			lb_build_defer_stmt(p, d^)
		} else if kind == lbDeferExit_Branch {
			assert(block != nil)
			lower_limit := block.scope_index
			if lower_limit < d.scope_index {
				lb_build_defer_stmt(p, d^)
			}
		}
	}

	// end lifetimes after the defer bodies, a defer may reference the locals
}

// Odin/src/llvm_backend_stmt.cpp:4079-4091
lb_emit_defer_stmts_Ast :: proc(
	p: ^lbProcedure,
	kind: lbDeferExitKind,
	block: ^lbBlock,
	node: ^checker.Ast,
) {
	pos: checker.TokenPos
	if node != nil {
		if node.kind == checker.Ast_BlockStmt {
			pos = checker.ast_end_token(node).pos
		} else if node.kind == checker.Ast_CaseClause {
			pos = checker.ast_end_token(node).pos
		} else {
			pos = checker.ast_token(node).pos
		}
	}
	lb_emit_defer_stmts(p, kind, block, pos)
}

lb_emit_defer_stmts :: proc {
	lb_emit_defer_stmts_TokenPos,
	lb_emit_defer_stmts_Ast,
}

// Odin/src/llvm_backend_stmt.cpp:4094-4108
lb_add_defer_node :: proc(
	p: ^lbProcedure,
	scope_index: int,
	stmt: ^checker.Ast,
) {
	pt := checker.base_type(p.type)
	assert(pt.kind == checker.Type_Proc)
	if pt.Proc.calling_convention == checker.ProcCC_Odin {
		assert(len(p.context_stack) != 0)
	}

	append(&p.defer_stmts, lbDefer{})
	d := &p.defer_stmts[len(p.defer_stmts) - 1]
	d.kind = lbDefer_Node
	d.scope_index = scope_index
	d.context_stack_count = len(p.context_stack)
	d.block = p.current
	d.pos = checker.ast_token(stmt).pos
	d.stmt = stmt
}

// Odin/src/llvm_backend_stmt.cpp:4110-4125
lb_add_defer_proc :: proc(
	p: ^lbProcedure,
	scope_index: int,
	deferred: lbValue,
	result_as_args: [dynamic]lbValue,
	pos: checker.TokenPos,
) {
	pt := checker.base_type(p.type)
	assert(pt.kind == checker.Type_Proc)
	if pt.Proc.calling_convention == checker.ProcCC_Odin {
		assert(len(p.context_stack) != 0)
	}

	append(&p.defer_stmts, lbDefer{})
	d := &p.defer_stmts[len(p.defer_stmts) - 1]
	d.kind = lbDefer_Proc
	d.scope_index = int(p.scope_index)
	d.block = p.current
	d.pos = pos
	d.context_stack_count = len(p.context_stack)
	d.proc_.deferred = deferred
	d.proc_.result_as_args = result_as_args
}
