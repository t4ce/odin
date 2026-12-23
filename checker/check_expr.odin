package checker

import "../host"
import "core:fmt"
import "core:hash"
import "core:math"
import "core:slice"
import "core:strings"
import "core:sync"

MAXIMUM_TYPE_DISTANCE :: 10

@(thread_local)
in_progress_alias_expansions: [dynamic]^Entity

DistanceAndTarget :: struct {
	distance: int,
	target:   string,
}

DidYouMeanAnswers :: struct {
	distances: [dynamic]DistanceAndTarget,
	key:       string,
}

SeenMap :: MultiMap(uintptr, TypeAndToken)

valid_index_and_score_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	si := (^ValidIndexAndScore)(a).score
	sj := (^ValidIndexAndScore)(b).score
	return -1 if sj < si else i32(sj > si)
}

is_load_directive_call :: proc(call: ^Ast) -> bool {
	call := unparen_expr(call)
	if call.kind != .Ast_CallExpr {
		return false
	}
	ce := &call.CallExpr
	if ce.proc_.kind != .Ast_BasicDirective {
		return false
	}
	bd := &ce.proc_.BasicDirective
	name := bd.name.string
	return name == "load"
}

check_did_you_mean_print :: proc(d: ^DidYouMeanAnswers, prefix: cstring = "") {
	limit := build_context.did_you_mean_limit
	results := did_you_mean_results(d)
	count: i32
	if len(results) != 0 {
		error_line("\tSuggestion: Did you mean?\n")
		for result in results {
			target := result.target
			error_line("\t\t%s%s\n", prefix, target)
			// error_line("\t\t%.*s %td\n", LIT(target), results[i].distance);
			if limit > 0 {
				count += 1
				if count == limit {
					error_line("\t\t... and %d more ...", len(results) - int(limit))
					break
				}
			}
		}
	}
}

populate_check_did_you_mean_objc_entity :: proc(
	set: ^StringSet,
	e: ^Entity,
	is_type: bool,
) {
	if e.kind != .Entity_TypeName {
		return
	}
	objc_metadata := entity_objc_metadata(e)
	if objc_metadata == nil {
		return
	}
	t := base_type(e.type)
	assert(t.kind == .Type_Struct)
	if is_type {
		for entry in objc_metadata.type_entries {
			string_set_add(set, string_interner_load(entry.interned))
		}
	} else {
		for entry in objc_metadata.value_entries {
			string_set_add(set, string_interner_load(entry.interned))
		}
	}
	for f in t.Struct.fields {
		if (sync.atomic_load(&f.flags) & EntityFlag_Using) != 0 && f.type != nil {
			if f.type.kind == .Type_Named && f.type.Named.type_name != nil {
				populate_check_did_you_mean_objc_entity(
					set,
					f.type.Named.type_name,
					is_type,
				)
			}
		}
	}
}

check_did_you_mean_objc_entity :: proc(
	name: string,
	e: ^Entity,
	is_type: bool,
	prefix: cstring = "",
) {
	if build_context.terse_errors {return}
	begin_error_block()
	defer end_error_block()
	assert(e.kind == .Entity_TypeName)
	objc_metadata := entity_objc_metadata(e)
	assert(objc_metadata != nil)
	mutex_lock(objc_metadata.mutex)
	defer mutex_unlock(objc_metadata.mutex)
	set: StringSet
	defer string_set_destroy(&set)
	populate_check_did_you_mean_objc_entity(&set, e, is_type)
	d := did_you_mean_make(heap_allocator(), len(set.entries), name)
	defer did_you_mean_destroy(&d)
	for target in set.entries {
		did_you_mean_append(&d, target)
	}
	check_did_you_mean_print(&d, prefix)
}

check_did_you_mean_type_Array :: proc(
	name: string,
	fields: ^[dynamic]^Entity,
	prefix: cstring = "",
) {
	if build_context.terse_errors {return}
	begin_error_block()
	defer end_error_block()
	d := did_you_mean_make(heap_allocator(), len(fields^), name)
	defer did_you_mean_destroy(&d)
	for e in fields^ {
		did_you_mean_append(&d, e.token.string)
	}
	check_did_you_mean_print(&d, prefix)
}

check_did_you_mean_type_Slice :: proc(
	name: string,
	fields: []^Entity,
	prefix: cstring = "",
) {
	if build_context.terse_errors {return}
	begin_error_block()
	defer end_error_block()
	d := did_you_mean_make(heap_allocator(), len(fields), name)
	defer did_you_mean_destroy(&d)
	for e in fields {
		did_you_mean_append(&d, e.token.string)
	}
	check_did_you_mean_print(&d, prefix)
}

check_did_you_mean_scope :: proc(
	name: string,
	scope: ^Scope,
	prefix: cstring = "",
) {
	if build_context.terse_errors {return}
	begin_error_block()
	defer end_error_block()
	d := did_you_mean_make(heap_allocator(), int(scope.elements.count), name)
	defer did_you_mean_destroy(&d)
	rw_mutex_shared_lock(&scope.mutex)
	it := scope_map_begin(&scope.elements)
	end := scope_map_end(&scope.elements)
	for !ScopeMapIterator_operator_equal(&it, end) {
		entry := ScopeMapIterator_operator_cast(&it)
		e := entry[0].value
		did_you_mean_append(&d, e.token.string)
		ScopeMapIterator_operator_increment(&it)
	}
	rw_mutex_shared_unlock(&scope.mutex)
	check_did_you_mean_print(&d, prefix)
}

entity_from_expr :: proc(expr: ^Ast) -> ^Entity {
	expr := unparen_expr(expr)
	if expr == nil {
		return nil
	}
	#partial switch expr.kind {
	case .Ast_Ident:
		return sync.atomic_load(&expr.Ident.entity)
	case .Ast_SelectorExpr:
		return entity_from_expr(expr.SelectorExpr.selector)
	}
	return nil
}

error_operand_not_expression :: proc(o: ^Operand) {
	if o.mode == .Addressing_Type {
		err := expr_to_string(o.expr)
		error(
			o.expr,
			"'%s' is not an expression but a type",
			strings.to_string(err),
		)
		gb_string_free(err)
		o.mode = .Addressing_Invalid
	}
}

error_operand_no_value :: proc(o: ^Operand) {
	if o.mode == .Addressing_NoValue {
		x := unparen_expr(o.expr)
		if x != nil && x.kind == .Ast_CallExpr {
			p := unparen_expr(x.CallExpr.proc_)
			if p.kind == .Ast_BasicDirective {
				tag := p.BasicDirective.name.string
				if tag == "panic" || tag == "assert" {
					return
				}
			}
		}
		err := expr_to_string(o.expr)
		if x != nil && x.kind == .Ast_CallExpr {
			error(
				o.expr,
				"'%s' call does not return a value and cannot be used as a value",
				strings.to_string(err),
			)
		} else {
			error(o.expr, "'%s' used as a value", strings.to_string(err))
		}
		gb_string_free(err)
		o.mode = .Addressing_Invalid
	}
}

add_map_get_dependencies :: proc(c: ^CheckerContext) {
	if build_context.bedrock {
		return
	}
	if build_context.dynamic_map_calls {
		add_package_dependency(c, "runtime", "__dynamic_map_get")
	} else {
		add_package_dependency(c, "runtime", "map_desired_position")
		add_package_dependency(c, "runtime", "map_probe_distance")
	}
}

add_map_set_dependencies :: proc(c: ^CheckerContext) {
	if build_context.bedrock {
		return
	}
	init_core_source_code_location(c.checker)
	if t_map_set_proc == nil {
		map_set_args := [5]^Type { /*map*/
			t_rawptr, /*hash*/
			t_uintptr, /*key*/
			t_rawptr, /*value*/
			t_rawptr, /*#caller_location*/
			t_source_code_location,
		}
		t_map_set_proc = alloc_type_proc_from_types(
			raw_data(map_set_args[:]),
			len(map_set_args),
			t_rawptr,
			false,
			.ProcCC_Odin,
		)
	}
	if build_context.dynamic_map_calls {
		add_package_dependency(c, "runtime", "__dynamic_map_set")
	} else {
		add_package_dependency(c, "runtime", "__dynamic_map_check_grow")
		add_package_dependency(c, "runtime", "map_insert_hash_dynamic")
	}
}

add_map_reserve_dependencies :: proc(c: ^CheckerContext) {
	if build_context.bedrock {
		return
	}
	init_core_source_code_location(c.checker)
	add_package_dependency(c, "runtime", "__dynamic_map_reserve")
}

check_scope_decls :: proc(
	c: ^CheckerContext,
	nodes: []^Ast,
	reserve_size: int,
) {
	s := c.scope
	check_collect_entities(c, nodes)
	entities := make(
		[dynamic]^Entity,
		0,
		int(s.elements.count),
		heap_allocator(),
	)
	defer delete(entities)
	// NOTE: the declarations are copied out of `s->elements` and sorted by source position before any is checked,
	// so they are checked in the order they were written, and checking one cannot invalidate the iteration when it
	// inserts into this very scope (a procedure alias goes through `override_entity_in_scope`).
	it := scope_map_begin(&s.elements)
	end := scope_map_end(&s.elements)
	for !ScopeMapIterator_operator_equal(&it, end) {
		entry := ScopeMapIterator_operator_cast(&it)
		e := entry[0].value
		#partial switch e.kind {
		case .Entity_Constant,
		     .Entity_TypeName,
		     .Entity_Procedure,
		     .Entity_AsmTemplate:
			append(&entities, e)
		}
		ScopeMapIterator_operator_increment(&it)
	}
	gb_sort(
		raw_data(entities),
		len(entities),
		size_of(^Entity),
		entity_variable_pos_cmp,
	)
	for e in entities {
		d := decl_info_of_entity(e)
		if d != nil {
			check_entity_decl(c, e, d, nil)
		}
	}
}

poly_specialization_shape_mismatch :: proc(
	s: ^Type,
	o: ^Type,
	depth: int,
) -> bool {
	s := s
	if s == nil || o == nil || depth > 8 {
		return false
	}
	if s.kind == .Type_Generic {
		if s.Generic.specialized == nil {
			return false
		}
		s = s.Generic.specialized
	}
	bs := base_type(s)
	bo := base_type(o)
	if bs == nil ||
	   bo == nil ||
	   bs.kind == .Type_Generic ||
	   bo.kind == .Type_Generic {
		return false
	}
	if bs.kind == .Type_Array && bo.kind == .Type_EnumeratedArray {
		// `[$N]$E` can bind to an enumerated array; leave it to subst_unify
		return false
	}
	if bs.kind != bo.kind {
		return true
	}
	#partial switch bs.kind {
	case .Type_Pointer:
		return poly_specialization_shape_mismatch(
			bs.Pointer.elem,
			bo.Pointer.elem,
			depth + 1,
		)
	case .Type_MultiPointer:
		return poly_specialization_shape_mismatch(
			bs.MultiPointer.elem,
			bo.MultiPointer.elem,
			depth + 1,
		)
	case .Type_Slice:
		return poly_specialization_shape_mismatch(
			bs.Slice.elem,
			bo.Slice.elem,
			depth + 1,
		)
	case .Type_DynamicArray:
		return poly_specialization_shape_mismatch(
			bs.DynamicArray.elem,
			bo.DynamicArray.elem,
			depth + 1,
		)
	case .Type_Array:
		return poly_specialization_shape_mismatch(
			bs.Array.elem,
			bo.Array.elem,
			depth + 1,
		)
	case .Type_FixedCapacityDynamicArray:
		return poly_specialization_shape_mismatch(
			bs.FixedCapacityDynamicArray.elem,
			bo.FixedCapacityDynamicArray.elem,
			depth + 1,
		)
	case .Type_Map:
		return(
			poly_specialization_shape_mismatch(bs.Map.key, bo.Map.key, depth + 1) ||
			poly_specialization_shape_mismatch(
				bs.Map.value,
				bo.Map.value,
				depth + 1,
			) \
		)
	case .Type_Struct:
		return bs.Struct.soa_kind != bo.Struct.soa_kind
	}
	return false
}

poly_candidate_cannot_match :: proc(
	pt: ^TypeProc,
	operands: ^[dynamic]Operand,
) -> bool {
	if pt.params == nil {
		return false
	}
	params := &pt.params.Tuple.variables
	for i := 0; i < len(params^) && i < len(operands^); i += 1 {
		if pt.variadic && i == int(pt.variadic_index) {
			continue
		}
		param := params^[i]
		o := &operands^[i]
		if param == nil ||
		   o.type == nil ||
		   o.deferred_untyped_arg ||
		   is_type_untyped(o.type) {
			continue
		}

		t := param.type
		ot := o.type
		if param.kind == Entity_TypeName {
			if o.mode != Addressing_Type {
				continue
			}
		} else if param.kind == Entity_Variable {
			if o.mode != Addressing_Value &&
			   o.mode != Addressing_Variable &&
			   o.mode != Addressing_Constant {
				continue
			}
			if t != nil && t.kind == Type_Pointer {
				bot := base_type(ot)
				if bot == nil || bot.kind != Type_Pointer {
					continue
				}
				t = t.Pointer.elem
				ot = bot.Pointer.elem
			}
		} else {
			continue
		}
		if t != nil &&
		   t.kind == Type_Generic &&
		   t.Generic.specialized != nil &&
		   poly_specialization_shape_mismatch(t, ot, 0) {
			return true
		}
	}
	return false
}

type_identity_hash :: proc(t: ^Type, depth: int) -> u64 {
	if t == nil {
		return 0
	}
	if t.kind == Type_Named &&
	   t.Named.type_name != nil &&
	   t.Named.type_name.TypeName.is_type_alias {
		return type_identity_hash(t.Named.base, depth)
	}
	h := (u64(t.kind) + 1) * 0x9e3779b97f4a7c15
	if depth > 8 {
		return h
	}
	#partial switch t.kind {
	case Type_Named:
		mix(&h, u64(uintptr(t.Named.type_name)))
	case Type_Basic:
		mix(&h, u64(t.Basic.kind))

	case Type_Pointer:
		mix(&h, type_identity_hash(t.Pointer.elem, depth + 1))
	case Type_MultiPointer:
		mix(&h, type_identity_hash(t.MultiPointer.elem, depth + 1))
	case Type_SoaPointer:
		mix(&h, type_identity_hash(t.SoaPointer.elem, depth + 1))
	case Type_Slice:
		mix(&h, type_identity_hash(t.Slice.elem, depth + 1))
	case Type_DynamicArray:
		mix(&h, type_identity_hash(t.DynamicArray.elem, depth + 1))
	case Type_FixedCapacityDynamicArray:
		mix(&h, type_identity_hash(t.FixedCapacityDynamicArray.elem, depth + 1))
	case Type_EnumeratedArray:
		mix(&h, type_identity_hash(t.EnumeratedArray.elem, depth + 1))
	case Type_Matrix:
		mix(&h, type_identity_hash(t.Matrix.elem, depth + 1))

	case Type_Array:
		mix(&h, u64(t.Array.count))
		mix(&h, type_identity_hash(t.Array.elem, depth + 1))

	case Type_Map:
		mix(&h, type_identity_hash(t.Map.key, depth + 1))
		mix(&h, type_identity_hash(t.Map.value, depth + 1))
	}
	return h

	mix :: proc(h: ^u64, x: u64) {
		h^ ~= x + 0x9e3779b97f4a7c15 + (h^ << 6) + (h^ >> 2)
	}
}

tuple_identity_hash :: proc(t: ^Type) -> u64 {
	h: u64 = 0x84222325cbf29ce4
	if t != nil && t.kind == Type_Tuple {
		h ~= u64(len(t.Tuple.variables)) * 31 + u64(t.Tuple.is_packed)
		for e in t.Tuple.variables {
			h = (h ~ (u64(e.kind) * 0x100000001b3)) * 0x100000001b3
			h ~=
				type_identity_hash(e.type, 0) +
				0x9e3779b97f4a7c15 +
				(h << 6) +
				(h >> 2)
		}
	}
	return h
}

proc_type_identity_hash :: proc(t: ^Type) -> u64 {
	t := base_type(t)
	assert(t.kind == Type_Proc)
	h := u64(t.Proc.calling_convention)
	h = h * 31 + u64(t.Proc.c_vararg)
	h = h * 31 + u64(t.Proc.variadic)
	h = h * 31 + u64(t.Proc.diverging)
	h = h * 31 + u64(t.Proc.optional_ok)
	h ~=
		tuple_identity_hash(t.Proc.params) +
		0x9e3779b97f4a7c15 +
		(h << 6) +
		(h >> 2)
	h ~=
		tuple_identity_hash(t.Proc.results) +
		0x9e3779b97f4a7c15 +
		(h << 6) +
		(h >> 2)
	return h
}

strip_poly_specialized_proc_type :: proc(full: ^Type) -> ^Type {
	fp := &full.Proc
	vars := make([dynamic]^Entity, 0, int(fp.param_count), permanent_allocator())
	variadic_index: i32 = -1
	if fp.params != nil {
		for i in 0 ..< len(fp.params.Tuple.variables) {
			e := fp.params.Tuple.variables[i]
			if e.kind != Entity_Variable {
				continue
			}
			if fp.variadic && i == int(fp.variadic_index) {
				variadic_index = i32(len(vars))
			}
			append(&vars, e)
		}
	}
	params: ^Type
	if len(vars) > 0 {
		params = alloc_type_tuple()
		params.Tuple.variables = vars[:]
	}

	t := alloc_type_proc(
		fp.scope,
		params,
		len(vars),
		fp.results,
		int(fp.result_count),
		false,
		fp.calling_convention,
	)
	t.Proc.variadic = fp.variadic
	t.Proc.variadic_index = variadic_index
	t.Proc.require_results = fp.require_results
	t.Proc.c_vararg = fp.c_vararg
	t.Proc.has_named_results = fp.has_named_results
	t.Proc.diverging = fp.diverging
	t.Proc.return_by_pointer = fp.return_by_pointer
	t.Proc.optional_ok = fp.optional_ok
	t.Proc.enable_target_feature = fp.enable_target_feature
	t.Proc.require_target_feature = fp.require_target_feature
	return t
}

// Reuse an existing generated specialization `other`, whose body is checked once it is used
reuse_gen_polymorphic_procedure :: proc(
	other: ^Entity,
	poly_proc_data: ^PolyProcData,
) -> bool {
	if poly_proc_data != nil {
		poly_proc_data.gen_entity = other
	}
	return true
}

poly_proc_lookup_operands :: proc(
	src: ^Type,
	dst: ^Type,
	operands: ^[dynamic]Operand,
	out_: ^[dynamic]PolyProcLookupOperand,
	hash_: ^u64,
) -> bool {
	params: []^Entity
	if src.Proc.params != nil {
		params = src.Proc.params.Tuple.variables
	}

	h: u64 = 0xcbf29ce484222325
	mix(&h, u64(uintptr(dst)))
	mix(&h, u64(len(operands^)))

	for i in 0 ..< len(operands^) {
		o := &operands^[i]
		if o.deferred_untyped_arg {
			return false
		}

		is_constant_param := true
		if len(params) > 0 {
			is_constant_param =
				params[min(i, len(params) - 1)].kind == Entity_Constant
		}

		lo: PolyProcLookupOperand
		lo.type = o.type
		lo.proc_group = o.proc_group
		lo.builtin_id = o.builtin_id
		lo.mode = o.mode
		lo.has_expr = o.expr != nil

		#partial switch o.mode {
		case Addressing_Constant:
			if is_constant_param {
				lo.value = o.value
			} else {
				lo.mode = Addressing_Value
			}
		case Addressing_Value:
			if is_constant_param && o.value.kind == ExactValue_Procedure {
				// NOTE: keyed by the procedure's declaration: the expression naming it differs at every call
				proc_ := strip_entity_wrapping(o.value.value_procedure)
				ident := proc_ != nil ? sync.atomic_load(&proc_.identifier) : nil
				lo.value = exact_value_procedure(
					ident != nil ? ident : o.value.value_procedure,
				)
			}
		case Addressing_Context,
		     Addressing_Variable,
		     Addressing_MapIndex,
		     Addressing_OptionalOk,
		     Addressing_OptionalOkPtr,
		     Addressing_SoaVariable,
		     Addressing_SwizzleValue,
		     Addressing_SwizzleVariable:
			lo.mode = Addressing_Value
		}

		mix(&h, u64(lo.mode))
		mix(&h, u64(uintptr(lo.type)))
		mix(&h, u64(uintptr(lo.proc_group)))
		mix(&h, u64(lo.builtin_id))
		mix(&h, u64(lo.has_expr))

		v := &lo.value
		mix(&h, u64(v.kind))
		#partial switch v.kind {
		case ExactValue_Invalid:
		case ExactValue_Bool:
			mix(&h, u64(v.value_bool))
		case ExactValue_String:
			mix(&h, hash.fnv64a(transmute([]u8)v.value_string))
		case ExactValue_Integer:
			mix(&h, u64(big_int_to_i64(&v.value_integer)))
		case ExactValue_Float:
			bits := transmute(u64)v.value_float
			mix(&h, bits)
		case ExactValue_Pointer:
			mix(&h, u64(v.value_pointer))
		case ExactValue_Typeid:
			mix(&h, u64(uintptr(v.value_typeid)))
		case ExactValue_Procedure:
			mix(&h, u64(uintptr(v.value_procedure)))
		case ExactValue_Compound:
			mix(&h, u64(uintptr(v.value_compound)))
		case:
			return false
		}

		append(out_, lo)
	}

	hash_^ = h
	return true

	mix :: proc(h: ^u64, x: u64) {
		h^ = (h^ ~ x) * 0x100000001b3
	}
}

poly_proc_lookup_operands_equal :: proc(
	a: []PolyProcLookupOperand,
	b: ^[dynamic]PolyProcLookupOperand,
) -> bool {
	if len(a) != len(b^) {
		return false
	}
	for i in 0 ..< len(a) {
		x := &a[i]
		y := &b^[i]
		if x.type != y.type ||
		   x.proc_group != y.proc_group ||
		   x.builtin_id != y.builtin_id ||
		   x.mode != y.mode ||
		   x.has_expr != y.has_expr ||
		   x.value.kind != y.value.kind {
			return false
		}
		vx := &x.value
		vy := &y.value
		#partial switch vx.kind {
		case ExactValue_Bool:
			if vx.value_bool != vy.value_bool {
				return false
			}
		case ExactValue_String:
			if vx.value_string != vy.value_string {
				return false
			}
		case ExactValue_Integer:
			if big_int_cmp(&vx.value_integer, &vy.value_integer) != 0 {
				return false
			}
		case ExactValue_Float:
			if transmute(u64)vx.value_float != transmute(u64)vy.value_float {
				return false
			}
		case ExactValue_Pointer:
			if vx.value_pointer != vy.value_pointer {
				return false
			}
		case ExactValue_Typeid:
			if vx.value_typeid != vy.value_typeid {
				return false
			}
		case ExactValue_Procedure:
			if vx.value_procedure != vy.value_procedure {
				return false
			}
		case ExactValue_Compound:
			if vx.value_compound != vy.value_compound {
				return false
			}
		}
	}
	return true
}

check_polymorphic_instantiation_depth :: proc(
	depth: int,
	token: ^Token,
	name: string,
) {
	if depth <= MAX_POLYMORPHIC_INSTANTIATION_DEPTH {
		return
	}

	// NOTE(bill): This stops the compiler and is reported even whilst errors are muted.
	global_error_context.mute_depth = 0
	error(
		token^,
		"Polymorphic instantiations are nested too deeply: the limit is %d levels. '%s' probably instantiates itself with a new type each time",
		MAX_POLYMORPHIC_INSTANTIATION_DEPTH,
		name,
	)
	exit_with_errors()
}

find_or_generate_polymorphic_procedure :: proc(
	old_c: ^CheckerContext,
	base_entity: ^Entity,
	type_: ^Type,
	param_operands: ^[dynamic]Operand,
	poly_def_node: ^Ast,
	poly_proc_data: ^PolyProcData,
) -> bool {
	///////////////////////////////////////////////////////////////////////////////
	//                                                                           //
	// TODO CLEANUP(bill): This procedure is very messy and hacky. Clean this!!! //
	//                                                                           //
	///////////////////////////////////////////////////////////////////////////////

	info := old_c.info

	if base_entity == nil {
		return false
	}

	if !is_type_proc(base_entity.type) {
		return false
	}

	if (sync.atomic_load(&base_entity.flags) & EntityFlag_Disabled) != 0 {
		return false
	}

	name := base_entity.token.string

	src := base_type(proc_entity_full_type(base_entity))
	dst: ^Type
	if type_ != nil {
		dst = base_type(type_)
	}

	if param_operands == nil {
		assert(dst != nil)
	}
	if param_operands != nil {
		assert(dst == nil)
	}

	if !src.Proc.is_polymorphic || src.Proc.is_poly_specialized {
		// NOTE: polymorphic procedure check not idempotent without this
		if src.Proc.is_poly_specialized &&
		   base_entity.Procedure.generated_from_polymorphic {
			if dst != nil {
				bt := base_type(base_entity.type)
				if are_types_identical(src, dst) ||
				   are_types_identical(bt, dst) ||
				   (are_proc_properties_identical(dst, bt) &&
						   check_proc_params_assignable(old_c, dst, bt)) {
					if poly_proc_data != nil {
						poly_proc_data.gen_entity = base_entity
					}
					return true
				}
			}
		}
		return false
	}

	if dst != nil {
		if dst.Proc.is_polymorphic {
			return false
		}

		if dst.Proc.param_count != src.Proc.param_count ||
		   dst.Proc.result_count != src.Proc.result_count ||
		   !are_proc_properties_identical(src, dst) {
			return false
		}
	}

	// NOTE(bill): only whilst trying a procedure group's candidates as their errors are not reported
	if param_operands != nil &&
	   old_c.no_polymorphic_errors &&
	   poly_candidate_cannot_match(&src.Proc, param_operands) {
		return false
	}

	old_decl := decl_info_of_entity(base_entity)
	if old_decl == nil {
		return false
	}

	a := heap_allocator()

	operands: [dynamic]Operand
	if param_operands != nil {
		operands = param_operands^
		bound := poly_operands_with_definite_types(old_c, &src.Proc, operands)
		if raw_data(bound) != nil {
			operands = bound
			if poly_proc_data != nil {
				poly_proc_data.bound_by_later_arg = true
			}
		}
	} else {
		operands = make([dynamic]Operand, 0, dst.Proc.param_count, a)
		for i in 0 ..< dst.Proc.param_count {
			param := dst.Proc.params.Tuple.variables[i]
			o := Operand {
				mode = Addressing_Value,
			}
			o.type = param.type
			append(&operands, o)
		}
	}

	defer if param_operands == nil {
		delete(operands)
	}

	assert(sync.atomic_load(&base_entity.identifier).kind == Ast_Ident)
	assert(base_entity.kind == Entity_Procedure)

	gen_procs: ^GenProcsData

	mutex_lock(&base_entity.Procedure.gen_procs_mutex)
	gen_procs = base_entity.Procedure.gen_procs
	if gen_procs == nil {
		gen_procs = permanent_alloc_item(GenProcsData)
		gen_procs.procs.allocator = heap_allocator()
		gen_procs.hashes.allocator = heap_allocator()
		gen_procs.lookups.allocator = heap_allocator()
		base_entity.Procedure.gen_procs = gen_procs
	}
	mutex_unlock(&base_entity.Procedure.gen_procs_mutex)

	is_probe := old_c.no_polymorphic_errors

	lookup_operands := make(
		[dynamic]PolyProcLookupOperand,
		0,
		len(operands),
		heap_allocator(),
	)
	defer delete(lookup_operands)
	lookup_hash: u64
	use_lookup :=
		old_c.decl != nil &&
		poly_proc_lookup_operands(
			src,
			dst,
			&operands,
			&lookup_operands,
			&lookup_hash,
		)
	if use_lookup {
		found: PolyProcLookup
		is_found := false
		rw_mutex_shared_lock(&gen_procs.mutex)
		for &l in gen_procs.lookups {
			if l.hash == lookup_hash &&
			   l.dst == dst &&
			   poly_proc_lookup_operands_equal(l.operands, &lookup_operands) {
				found = l
				is_found = true
				break
			}
		}
		rw_mutex_shared_unlock(&gen_procs.mutex)

		// NOTE(bill): A failed candidate is checked again when called directly to get its errors reported
		if is_found && (found.result != nil || is_probe) {
			for e in found.deps {
				add_dependency(info, old_c.decl, e)
				poly_dep_capture_entity(old_c, e)
			}
			for t in found.type_info_deps {
				add_type_info_dependency(info, old_c.decl, t)
				poly_dep_capture_type_info(old_c, t)
			}
			if found.result == nil {
				return false
			}
			return reuse_gen_polymorphic_procedure(found.result, poly_proc_data)
		}
	}

	capture: PolyProcDepCapture
	capture.parent = old_c.poly_dep_capture
	capture.decl = old_c.decl
	capture.deps.allocator = heap_allocator()
	capture.type_info_deps.allocator = heap_allocator()
	defer delete(capture.deps)
	defer delete(capture.type_info_deps)

	errors_before :=
		sync.atomic_load(&global_error_collector.count) +
		sync.atomic_load(&global_error_collector.held_count)

	nctx := old_c^

	scope := create_scope(info, nil)
	scope.parent = base_entity.scope
	sync.atomic_or(
		&scope.flags,
		ScopeFlag_Proc |
		(sync.atomic_load(&base_entity.scope.flags) & ScopeFlag_ContextDefined),
	)

	nctx.scope = scope
	nctx.allow_polymorphic_types = true
	nctx.polymorphic_scope = scope
	if use_lookup {
		nctx.poly_dep_capture = &capture
	}

	pt := &src.Proc

	// NOTE(bill): This is slightly memory leaking if the type already exists
	// Maybe it's better to check with the previous types first?
	final_proc_type := alloc_type_proc(
		scope,
		nil,
		0,
		nil,
		0,
		false,
		pt.calling_convention,
	)
	// NOTE: a clone, as other threads may be instantiating the same procedure, from the same AST
	success := false
	if is_probe {
		// A procedure group candidate is checked with its polymorphic parameters bound but quietly
		nctx.no_polymorphic_errors = false
		muted_before := error_mute_count()
		begin_error_mute()
		success = check_procedure_type(
			&nctx,
			final_proc_type,
			clone_ast(pt.node),
			&operands,
		)
		end_error_mute()
		nctx.no_polymorphic_errors = true
		if error_mute_count() != muted_before {
			success = false
		}
	} else {
		success = check_procedure_type(
			&nctx,
			final_proc_type,
			clone_ast(pt.node),
			&operands,
		)
	}
	nctx.poly_dep_capture = old_c.poly_dep_capture

	if !success {
		record_lookup(
			nil,
			use_lookup,
			&capture,
			is_probe,
			errors_before,
			lookup_hash,
			dst,
			lookup_operands[:],
			gen_procs,
		)
		return false
	}

	if dst != nil {
		// NOTE: only the parameters are inferred from `dst`, so the specialization must still be
		// assignable to it (e.g. `proc(^$T) -> T` must not become `proc(^i32) -> f32`)
		if !are_types_identical(final_proc_type, dst) &&
		   !(are_proc_properties_identical(dst, final_proc_type) &&
				   check_proc_params_assignable(old_c, dst, final_proc_type)) {
			record_lookup(
				nil,
				use_lookup,
				&capture,
				is_probe,
				errors_before,
				lookup_hash,
				dst,
				lookup_operands[:],
				gen_procs,
			)
			return false
		}
	}

	final_hash := proc_type_identity_hash(final_proc_type)
	rw_mutex_shared_lock(&gen_procs.mutex) // @local-mutex
	for i in 0 ..< len(gen_procs.procs) {
		if gen_procs.hashes[i] != final_hash {
			continue
		}
		other := gen_procs.procs[i]
		pt := base_type(proc_entity_full_type(other))
		// NOTE(bill): parameter names need to be included too as `typeid`s and link names include them
		if are_types_identical_unique_tuples(pt, final_proc_type) {
			rw_mutex_shared_unlock(&gen_procs.mutex) // @local-mutex
			record_lookup(
				other,
				use_lookup,
				&capture,
				is_probe,
				errors_before,
				lookup_hash,
				dst,
				lookup_operands[:],
				gen_procs,
			)
			return reuse_gen_polymorphic_procedure(other, poly_proc_data)
		}
	}
	rw_mutex_shared_unlock(&gen_procs.mutex) // @local-mutex

	instantiation_depth := 1
	for pi := global_error_context.instantiations.proc_;
	    pi != nil;
	    pi = pi.poly_parent {
		if pi.generated_from_polymorphic {
			instantiation_depth += 1
		}
	}
	instantiation_token :=
		ast_token(poly_def_node) if poly_def_node != nil else base_entity.token
	check_polymorphic_instantiation_depth(
		instantiation_depth,
		&instantiation_token,
		name,
	)

	// NOTE(bill): Clone a polymorphic procedure's body before taking `gen_procs`' exclusive lock so lookups of it don't wait on the clone
	proc_lit := clone_ast(old_decl.proc_lit)
	ident := clone_ast(sync.atomic_load(&base_entity.identifier))

	// Re-check under the exclusive lock (the lookups above ran under a released shared lock) and
	// hold it across construction + array_add so find-then-publish is atomic. (@local-mutex)
	rw_mutex_lock(&gen_procs.mutex) // @local-mutex
	for i in 0 ..< len(gen_procs.procs) {
		other := gen_procs.procs[i]
		if gen_procs.hashes[i] == final_hash &&
		   are_types_identical_unique_tuples(
			   base_type(proc_entity_full_type(other)),
			   final_proc_type,
		   ) {
			rw_mutex_unlock(&gen_procs.mutex) // @local-mutex
			record_lookup(
				other,
				use_lookup,
				&capture,
				is_probe,
				errors_before,
				lookup_hash,
				dst,
				lookup_operands[:],
				gen_procs,
			)
			return reuse_gen_polymorphic_procedure(other, poly_proc_data)
		}
	}

	if proc_lit.kind != Ast_ProcLit {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_ProcLit],
			ast_strings[proc_lit.kind],
		)
	}
	pl := &proc_lit.ProcLit
	// NOTE(bill): Associate the scope declared above withinth this procedure declaration's type
	add_scope(&nctx, pl.type, final_proc_type.Proc.scope)
	final_proc_type.Proc.is_poly_specialized = true
	final_proc_type.Proc.is_polymorphic = true

	final_proc_type.Proc.variadic = src.Proc.variadic
	final_proc_type.Proc.require_results = src.Proc.require_results
	final_proc_type.Proc.c_vararg = src.Proc.c_vararg
	final_proc_type.Proc.has_named_results = src.Proc.has_named_results
	final_proc_type.Proc.diverging = src.Proc.diverging
	final_proc_type.Proc.return_by_pointer = src.Proc.return_by_pointer
	final_proc_type.Proc.optional_ok = src.Proc.optional_ok
	final_proc_type.Proc.enable_target_feature = src.Proc.enable_target_feature
	final_proc_type.Proc.require_target_feature = src.Proc.require_target_feature

	for o in operands {
		if final_proc_type == o.type || base_entity.type == o.type {
			// NOTE(bill): Cycle
			final_proc_type.Proc.is_poly_specialized = false
			break
		}
	}

	tags := base_entity.Procedure.tags
	token := ident.Ident.token
	d := make_decl_info(scope, old_decl.parent)
	init_decl_info_proc(d, proc_lit)
	d.proc_.gen_proc_type = final_proc_type
	d.type_expr = pl.type
	sync.atomic_store(&d.proc_.proc_checked_state, ProcCheckedState_Unchecked)
	sync.atomic_store(&d.proc_.defer_use_checked, false)
	d.proc_.para_poly_original = sync.atomic_load(&old_decl.entity)

	entity_type := final_proc_type
	if final_proc_type.Proc.is_poly_specialized {
		entity_type = strip_poly_specialized_proc_type(final_proc_type)
	}
	entity := alloc_entity_procedure(nil, token, entity_type, tags)
	sync.atomic_store(&entity.state, EntityState_Resolved)
	sync.atomic_store(&entity.identifier, ident)

	add_entity_and_decl_info(&nctx, ident, entity, d)
	// NOTE(bill): Set the scope afterwards as this is not real overloading
	entity.scope = scope.parent
	entity.file = base_entity.file
	entity.pkg = base_entity.pkg
	sync.atomic_store(&entity.flags, 0)

	entity.Procedure.optimization_mode = base_entity.Procedure.optimization_mode
	entity.Procedure.futex = base_entity.Procedure.futex
	entity.Procedure.futex_parameter = base_entity.Procedure.futex_parameter
	entity.Procedure.synchronizes = base_entity.Procedure.synchronizes
	entity.Procedure.synchronizes_shared =
		base_entity.Procedure.synchronizes_shared
	entity.Procedure.fast_math_flags = base_entity.Procedure.fast_math_flags
	entity.Procedure.generated_from_polymorphic = true

	if (sync.atomic_load(&base_entity.flags) & EntityFlag_Cold) != 0 {
		sync.atomic_or(&entity.flags, EntityFlag_Cold)
	}
	if (sync.atomic_load(&base_entity.flags) & EntityFlag_Disabled) != 0 {
		sync.atomic_or(&entity.flags, EntityFlag_Disabled)
	}
	if (sync.atomic_load(&base_entity.flags) & EntityFlag_NotExported) != 0 {
		sync.atomic_or(&entity.flags, EntityFlag_NotExported)
	}

	sync.atomic_store(&d.entity, entity)

	file := base_entity.file

	proc_info := permanent_alloc_item(ProcInfo)
	proc_info.file = file
	proc_info.token = token
	proc_info.decl = d
	proc_info.type = final_proc_type
	proc_info.body = pl.body
	proc_info.tags = tags
	proc_info.generated_from_polymorphic = true
	proc_info.poly_def_node = poly_def_node
	proc_info.poly_parent = global_error_context.instantiations.proc_

	// Before it can be found by another thread which could use it first
	sync.atomic_store(&d.proc_.gen_proc_info, proc_info)

	append(&gen_procs.procs, entity)
	append(&gen_procs.hashes, proc_type_identity_hash(final_proc_type))
	rw_mutex_unlock(&gen_procs.mutex) // @local-mutex

	record_lookup(
		entity,
		use_lookup,
		&capture,
		is_probe,
		errors_before,
		lookup_hash,
		dst,
		lookup_operands[:],
		gen_procs,
	)

	if poly_proc_data != nil {
		poly_proc_data.gen_entity = entity
		poly_proc_data.proc_info = proc_info
	}

	if base_entity.Procedure.deferred_procedure.entity != nil {
		dp := base_entity.Procedure.deferred_procedure
		dst := dp.entity
		// NOTE(bill): Skip self-deferral and chaining (both invalid, reported by check_deferred_procedures).
		// handling them here would otherwise recurse through find_or_generate_polymorphic_procedure.
		if dst == nil ||
		   dst == base_entity ||
		   dst.Procedure.deferred_procedure.entity != nil {
			// Leave this instantiation without a deferred procedure
			// The error is reported during validation
		} else if !is_type_polymorphic(dst.type) {
			entity.Procedure.deferred_procedure = dp
		} else {
			by_ptr :=
				dp.kind == DeferredProcedure_in_by_ptr ||
				dp.kind == DeferredProcedure_out_by_ptr ||
				dp.kind == DeferredProcedure_in_out_by_ptr
			use_in :=
				dp.kind == DeferredProcedure_in ||
				dp.kind == DeferredProcedure_in_by_ptr ||
				dp.kind == DeferredProcedure_in_out ||
				dp.kind == DeferredProcedure_in_out_by_ptr
			use_out :=
				dp.kind == DeferredProcedure_out ||
				dp.kind == DeferredProcedure_out_by_ptr ||
				dp.kind == DeferredProcedure_in_out ||
				dp.kind == DeferredProcedure_in_out_by_ptr

			dst_ops := make([dynamic]Operand, 0, len(operands) + 4, heap_allocator())
			defer delete(dst_ops)

			if use_in {
				for o in operands {
					po := o
					if by_ptr && po.type != nil {
						po.type = alloc_type_pointer(po.type)
					}
					append(&dst_ops, po)
				}
			}
			if use_out {
				res := base_type(final_proc_type).Proc.results
				if res != nil && res.kind == Type_Tuple {
					for rv in res.Tuple.variables {
						po := Operand {
							mode = Addressing_Value,
						}
						po.type = alloc_type_pointer(rv.type) if by_ptr else rv.type
						po.expr = ident
						append(&dst_ops, po)
					}
				}
			}
			dpd: PolyProcData
			if find_or_generate_polymorphic_procedure(
				&nctx,
				dst,
				nil,
				&dst_ops,
				poly_def_node,
				&dpd,
			) {
				entity.Procedure.deferred_procedure.kind = dp.kind
				entity.Procedure.deferred_procedure.entity = dpd.gen_entity
			}
		}
	}

	return true

	record_lookup :: proc(
		result: ^Entity,
		use_lookup: bool,
		capture: ^PolyProcDepCapture,
		is_probe: bool,
		errors_before: i64,
		lookup_hash: u64,
		dst: ^Type,
		lookup_operands: []PolyProcLookupOperand,
		gen_procs: ^GenProcsData,
	) {
		if !use_lookup || capture.unreplayable {
			return
		}
		if !is_probe {
			// NOTE(bill): a check which reported errors is not recorded meaning that every later call reports them too
			errors_now :=
				sync.atomic_load(&global_error_collector.count) +
				sync.atomic_load(&global_error_collector.held_count)
			if result == nil || errors_now != errors_before {
				return
			}
		}
		l: PolyProcLookup
		l.hash = lookup_hash
		l.dst = dst
		l.operands = slice.clone(lookup_operands, permanent_allocator())
		l.result = result
		l.deps = slice.clone(capture.deps[:], permanent_allocator())
		l.type_info_deps = slice.clone(
			capture.type_info_deps[:],
			permanent_allocator(),
		)

		rw_mutex_lock(&gen_procs.mutex)
		append(&gen_procs.lookups, l)
		rw_mutex_unlock(&gen_procs.mutex)
	}
}

check_polymorphic_procedure_assignment :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	type_: ^Type,
	poly_def_node: ^Ast,
	poly_proc_data: ^PolyProcData,
) -> bool {
	if operand.expr == nil {return false}
	base_entity := entity_from_expr(operand.expr)
	if base_entity == nil {return false}
	return find_or_generate_polymorphic_procedure(
		c,
		base_entity,
		type_,
		nil,
		poly_def_node,
		poly_proc_data,
	)
}

find_or_generate_polymorphic_procedure_from_parameters :: proc(
	c: ^CheckerContext,
	base_entity: ^Entity,
	operands: ^[dynamic]Operand,
	poly_def_node: ^Ast,
	poly_proc_data: ^PolyProcData,
) -> bool {
	return find_or_generate_polymorphic_procedure(
		c,
		base_entity,
		nil,
		operands,
		poly_def_node,
		poly_proc_data,
	)
}

check_distance_between_types :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	type_: ^Type,
	allow_array_programming: bool,
	allow_unions: bool = true,
) -> i64 {
	if c == nil {
		assert(operand.mode == Addressing_Value)
		assert(is_type_typed(operand.type))
	}
	if (operand.mode == Addressing_Invalid || type_ == t_invalid) {
		return -1
	}

	if operand.mode == Addressing_Builtin {
		return -1
	}

	if operand.mode == Addressing_Type {
		if is_type_typeid(type_) {
			if is_type_polymorphic(operand.type) {
				return -1
			}
			add_type_info_type(c, operand.type)
			return 4
		}
		return -1
	}
	if operand.mode == Addressing_ProcGroup && !is_type_proc(type_) {
		return -1
	}

	s := operand.type

	if are_types_identical(s, type_) {
		return 0
	}

	src := base_type(s)
	dst := base_type(type_)

	if is_type_untyped_uninit(src) {
		return 1
	}

	if is_type_untyped_nil(src) {
		if type_has_nil(dst) {
			return 1
		}
		return -1
	}
	if is_type_untyped(src) {
		if is_type_any(dst) {
			// NOTE(bill): Anything can cast to 'Any'
			add_type_info_type(c, s)
			return MAXIMUM_TYPE_DISTANCE
		}
		if dst.kind == Type_Basic {
			if operand.mode == Addressing_Constant {
				if check_representable_as_constant(c, operand.value, dst, nil) {
					if is_type_typed(dst) && src.kind == Type_Basic {
						// NOTE: prefer the untyped constant's default type (int, f64, string, bool,
						// rune) over other members of the same family, so a call like g(1) picks
						// `int` over `i64` instead of scoring them identically and going ambiguous.
						#partial switch src.Basic.kind {
						case Basic_UntypedBool:
							if is_type_boolean(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						case Basic_UntypedRune:
							if is_type_integer(dst) || is_type_rune(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						case Basic_UntypedInteger:
							if is_type_integer(dst) || is_type_rune(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						case Basic_UntypedString:
							if is_type_string(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						case Basic_UntypedFloat:
							if is_type_float(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						case Basic_UntypedComplex:
							if is_type_complex(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}
							if is_type_quaternion(dst) {
								return 2
							}

						case Basic_UntypedQuaternion:
							if is_type_quaternion(dst) {
								return 1 if are_types_identical(dst, default_type(src)) else 2
							}

						}
					}
					// A cross-family constant conversion ranks below a same-family one.
					return 3
				}
				return -1
			}
			if src.kind == Type_Basic {
				d := base_array_type(dst)
				score: i64 = -1
				#partial switch src.Basic.kind {
				case Basic_UntypedBool:
					if is_type_boolean(d) {
						score = 1
					}

				case Basic_UntypedRune:
					if is_type_integer(d) || is_type_rune(d) {
						score = 1
					}

				case Basic_UntypedInteger:
					if is_type_integer(d) || is_type_rune(d) {
						score = 1
					}

				case Basic_UntypedString:
					if is_type_string(d) {
						score = 1
					}

				case Basic_UntypedFloat:
					if is_type_float(d) {
						score = 1
					}

				case Basic_UntypedComplex:
					if is_type_complex(d) {
						score = 1
					}
					if is_type_quaternion(d) {
						score = 2
					}

				case Basic_UntypedQuaternion:
					if is_type_quaternion(d) {
						score = 1
					}

				}
				if score > 0 {
					if is_type_typed(d) {
						score += 1
					}
					if d != dst {
						score += 6
					}
				}
				return score
			}
		}
	}

	if c != nil {
		if is_type_enum(dst) &&
		   are_types_identical(dst.Enum.base_type, operand.type) {
			if c.in_enum_type {
				return 3
			}
		}
	}

	{
		subtype_level := check_is_assignable_to_using_subtype(operand.type, type_)
		if subtype_level > 0 {
			return 4 + i64(subtype_level)
		}
	}

	// rawptr <- ^T
	if are_types_identical(type_, t_rawptr) && is_type_pointer(src) {
		return 5
	}
	// rawptr <- [^]T
	if are_types_identical(type_, t_rawptr) && is_type_multi_pointer(src) {
		return 5
	}
	// ^T <- [^]T
	if dst.kind == Type_Pointer && src.kind == Type_MultiPointer {
		if are_types_identical(dst.Pointer.elem, src.MultiPointer.elem) {
			return 4
		}
	}
	// [^]T <- ^T
	if dst.kind == Type_MultiPointer && src.kind == Type_Pointer {
		if are_types_identical(dst.MultiPointer.elem, src.Pointer.elem) {
			return 4
		}
	}

	if is_type_polymorphic(dst) && !is_type_polymorphic(src) {
		modify_type := !c.no_polymorphic_errors
		if subst_poly_assignable(c, type_, s, modify_type) {
			return 2
		}
	}

	if is_type_union(dst) && allow_unions {
		wait_for_record_signal(
			&dst.Union.variants_wait_signal,
			&dst.Union.checking_thread,
		)
		for vt in dst.Union.variants {
			if are_types_identical(vt, s) {
				return 1
			}
			if is_type_proc(vt) {
				if are_types_identical(base_type(vt), src) {
					return 1
				}
			}
		}

		if len(dst.Union.variants) == 1 {
			vt := dst.Union.variants[0]
			score := check_distance_between_types(
				c,
				operand,
				vt,
				allow_array_programming,
			)
			if score >= 0 {
				return score + 2
			}
		} else if is_type_untyped(src) || is_type_struct(type_deref(src)) { 	// allow for subtyping of structs
			prev_lowest_score: i64 = -1
			lowest_score: i64 = -1
			for vt in dst.Union.variants {
				score := check_distance_between_types(
					c,
					operand,
					vt,
					allow_array_programming,
					/*allow_unions*/
					false,
				)
				if score >= 0 {
					if lowest_score < 0 {
						lowest_score = score
					} else {
						if prev_lowest_score < 0 {
							prev_lowest_score = lowest_score
						} else {
							prev_lowest_score = min(prev_lowest_score, lowest_score)
						}
						lowest_score = min(lowest_score, score)
					}
				}
			}
			if lowest_score >= 0 {
				if (prev_lowest_score != lowest_score) { 	// remove possible ambiguities
					return lowest_score + 2
				}
			}
		}
	}

	if is_type_proc(dst) {
		if are_types_identical(src, dst) {
			return 3
		}
		poly_proc_data: PolyProcData
		if check_polymorphic_procedure_assignment(
			c,
			operand,
			type_,
			operand.expr,
			&poly_proc_data,
		) {
			e := poly_proc_data.gen_entity
			if !c.in_proc_group && !c.no_polymorphic_errors {
				add_type_and_value(
					c,
					operand.expr,
					Addressing_Value,
					e.type,
					exact_value_procedure(operand.expr),
				)
				expr := unparen_expr(operand.expr)
				if expr.kind == Ast_SelectorExpr {
					add_entity_use(c, expr.SelectorExpr.selector, e)
				} else {
					add_entity_use(c, expr, e)
				}
			}
			return 4
		}

		if is_type_proc(src) &&
		   are_proc_properties_identical(dst, src) &&
		   check_proc_params_assignable(c, dst, src) {
			return 4
		}
	}

	if is_type_complex_or_quaternion(dst) {
		elem := base_complex_elem_type(dst)
		if are_types_identical(elem, base_type(src)) {
			return 5
		}
	}

	if allow_array_programming {
		if is_type_array(dst) {
			elem := base_array_type(dst)
			distance := check_distance_between_types(
				c,
				operand,
				elem,
				allow_array_programming,
			)
			if distance >= 0 {
				return distance + 6
			}
		}

		if is_type_simd_vector(dst) {
			dst_elem := base_array_type(dst)
			distance := check_distance_between_types(
				c,
				operand,
				dst_elem,
				allow_array_programming,
			)
			if distance >= 0 {
				return distance + 6
			}
		}
	}

	if is_type_matrix(dst) {
		if are_types_identical(src, dst) {
			return 5
		}
		if dst.Matrix.row_count == dst.Matrix.column_count {
			dst_elem := base_array_type(dst)
			distance := check_distance_between_types(
				c,
				operand,
				dst_elem,
				allow_array_programming,
			)
			if distance >= 0 {
				return distance + 7
			}
		}
	}

	if is_type_any(dst) {
		if !is_type_polymorphic(src) {
			if operand.mode == Addressing_Context && operand.type == t_context {
				return -1
			} else {
				// NOTE(bill): Anything can cast to 'Any'
				add_type_info_type(c, s)
				return MAXIMUM_TYPE_DISTANCE
			}
		}
	}

	expr := unparen_expr(operand.expr)
	if expr != nil {
		if expr.kind == Ast_AutoCast {
			x := operand^
			x.expr = expr.AutoCast.expr
			if check_cast_internal(c, &x, type_) {
				return MAXIMUM_TYPE_DISTANCE
			}
		}
	}

	return -1
}

assign_score_function :: proc(
	distance: i64,
	is_variadic: bool = false,
) -> i64 {
	// 3*x^2 + 1 > x^2 + x + 1 (for positive x)
	c: i64 = 3 * MAXIMUM_TYPE_DISTANCE * MAXIMUM_TYPE_DISTANCE + 1

	// TODO(bill): A decent score function
	d := distance * distance // x^2
	if is_variadic && d >= 0 {
		d += distance + 1 // x^2 + x + 1
	}
	return max(c - d, 0)
}

check_is_assignable_to_with_score :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	type_: ^Type,
	score_: ^i64,
	is_variadic: bool = false,
	allow_array_programming: bool = true,
	allow_unions: bool = true,
) -> bool {
	if c == nil {
		assert(operand.mode == Addressing_Value)
		assert(is_type_typed(operand.type))
	}
	if operand.mode == Addressing_Invalid || type_ == t_invalid {
		if score_ != nil {score_^ = 0}
		return false
	}

	score := check_distance_between_types(
		c,
		operand,
		type_,
		allow_array_programming,
		allow_unions,
	)
	if score >= 0 {
		if score_ != nil {score_^ = assign_score_function(score, is_variadic)}
		return true
	}

	if score_ != nil {score_^ = 0}
	return false
}

check_is_assignable_to :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	type_: ^Type,
	allow_array_programming: bool = true,
) -> bool {
	score: i64 = 0
	return check_is_assignable_to_with_score(
		c,
		operand,
		type_,
		&score,
		/*is_variadic*/
		false,
		allow_array_programming,
	)
}

internal_check_is_assignable_to :: proc(src: ^Type, dst: ^Type) -> bool {
	x: Operand
	x.type = src
	x.mode = .Addressing_Value
	return check_is_assignable_to(nil, &x, dst)
}

check_proc_params_assignable :: proc(
	c: ^CheckerContext,
	dst: ^Type,
	src: ^Type,
) -> bool {
	assert(dst.kind == .Type_Proc)
	assert(src.kind == .Type_Proc)

	if dst.Proc.params == nil || src.Proc.params == nil {
		return false
	}

	if !are_types_identical(src.Proc.results, dst.Proc.results) {
		return false
	}

	dst_tuple := &dst.Proc.params.Tuple
	src_tuple := &src.Proc.params.Tuple

	if len(dst_tuple.variables) == len(src_tuple.variables) &&
	   dst_tuple.is_packed == src_tuple.is_packed {
		for i in 0 ..< len(dst_tuple.variables) {
			edst := dst_tuple.variables[i]
			esrc := src_tuple.variables[i]

			if edst.kind != esrc.kind || !are_types_identical(edst.type, esrc.type) {
				// Pointers to subtype fields that are at byte offset 0 are OK
				if edst.type.kind == .Type_Pointer &&
				   esrc.type.kind == .Type_Pointer &&
				   is_type_struct(esrc.type.Pointer.elem) &&
				   check_is_assignable_to_using_offset_zero_subtype(
					   esrc.type.Pointer.elem,
					   edst.type.Pointer.elem,
				   ) {
					continue
				}

				return false
			}

			if edst.kind == .Entity_Constant &&
			   !compare_exact_values(
					   .Token_CmpEq,
					   edst.Constant.value,
					   esrc.Constant.value,
				   ) {
				// NOTE(bill): This is needed for polymorphic procedures
				return false
			}
		}

		return true
	}

	return false
}

get_package_of_type :: proc(type_: ^Type) -> ^AstPackage {
	type_ := type_
	for {
		if type_ == nil {
			return nil
		}
		#partial switch type_.kind {
		case .Type_Basic:
			return builtin_pkg
		case .Type_Named:
			if type_.Named.type_name != nil {
				return type_.Named.type_name.pkg
			}
			return nil
		case .Type_Pointer:
			type_ = type_.Pointer.elem
			continue
		case .Type_Array:
			type_ = type_.Array.elem
			continue
		case .Type_Slice:
			type_ = type_.Slice.elem
			continue
		case .Type_DynamicArray:
			type_ = type_.DynamicArray.elem
			continue
		}
		return nil
	}
}

check_using_subtype_value_cut :: proc(src: ^Type, dst: ^Type) -> ^Type {
	if src == nil ||
	   dst == nil ||
	   is_type_untyped(src) ||
	   is_type_pointer(src) ||
	   are_types_identical(src, dst) {
		return nil
	}

	embedded: ^Type
	if check_is_assignable_to_using_subtype(src, dst) > 0 {
		embedded = dst
	} else {
		bdst := base_type(dst)
		if bdst == nil || bdst.kind != .Type_Union {
			return nil
		}
		wait_for_record_signal(
			&bdst.Union.variants_wait_signal,
			&bdst.Union.checking_thread,
		)
		for vt in bdst.Union.variants {
			if are_types_identical(vt, src) {
				return nil
			}
		}
		for vt in bdst.Union.variants {
			if check_is_assignable_to_using_subtype(src, vt) > 0 {
				embedded = vt
				break
			}
		}
	}
	if embedded == nil || is_type_pointer(embedded) {
		return nil
	}
	return embedded
}

error_using_subtype_value_cut :: proc(
	expr: ^Ast,
	src: ^Type,
	expected: ^Type,
	embedded: ^Type,
	role: cstring,
	where_: string,
	where_type: cstring,
) {
	src_str := type_to_string(src)
	expected_str := type_to_string(expected)
	embedded_str := type_to_string(embedded)

	begin_error_block()
	defer end_error_block()
	error(
		expr,
		"Wrong %s type '%s' in %s of type '%s', expected '%s'",
		role,
		strings.to_string(src_str),
		where_,
		where_type,
		strings.to_string(expected_str),
	)
	error_line(
		"\t'%s' embeds '%s' through 'using', but is a different type and does not fit in it\n",
		strings.to_string(src_str),
		strings.to_string(embedded_str),
	)

	gb_string_free(embedded_str)
	gb_string_free(expected_str)
	gb_string_free(src_str)
}

check_compound_literal_elem_fits :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	elem_type: ^Type,
	literal_type: ^Type,
	role: cstring,
	context_name: string,
) -> bool {
	if o.mode == .Addressing_Invalid || o.mode == .Addressing_Type {
		return true
	}
	embedded := check_using_subtype_value_cut(o.type, elem_type)
	if embedded == nil {
		return true
	}

	literal_str: gbString
	blt := base_type(literal_type)
	if blt.kind == .Type_Array && blt.Array.count < 0 {
		elem_str := type_to_string(blt.Array.elem)
		literal_str = gb_string_make(heap_allocator(), "[?]")
		literal_str = gb_string_append_length(
			literal_str,
			raw_data(elem_str.buf),
			gb_string_length(elem_str),
		)
		gb_string_free(elem_str)
	} else {
		literal_str = type_to_string(literal_type)
	}

	error_using_subtype_value_cut(
		o.expr,
		o.type,
		elem_type,
		embedded,
		role,
		context_name,
		cstring(raw_data(literal_str.buf)),
	)
	gb_string_free(literal_str)

	o.mode = .Addressing_Invalid
	return false
}

// NOTE(bill): 'context_name' is for debugging and error messages
check_assignment :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	type_: ^Type,
	context_name: string,
) {
	check_not_tuple(c, operand)
	if operand.mode == Addressing_Invalid {
		return
	}

	if operand.mode == Addressing_Type && is_type_typeid(type_) {
		add_type_info_type(c, operand.type)
		add_type_and_value(
			c,
			operand.expr,
			Addressing_Constant,
			type_,
			exact_value_typeid(operand.type),
		)
		return
	}

	if is_type_untyped(operand.type) {
		target_type := type_
		elem_type := core_broadcastable_elem_type(type_)
		if is_type_union(elem_type) && !is_type_untyped_nil(operand.type) {
			target_type = elem_type
		}
		if type_ == nil ||
		   is_type_any(type_) ||
		   (is_type_any(elem_type) &&
				   !is_type_untyped_nil(operand.type) &&
				   !is_type_untyped_uninit(operand.type)) {
			if type_ == nil && is_type_untyped_uninit(operand.type) {
				article := error_article(context_name) // Grab definite or indefinite article matching `context_name`, or "" if not found.

				error(operand.expr, "Use of --- in %s%s", article, context_name)
				operand.mode = Addressing_Invalid
				return
			}
			if type_ == nil && is_type_untyped_nil(operand.type) {
				article := error_article(context_name) // Grab definite or indefinite article matching `context_name`, or "" if not found.

				error(
					operand.expr,
					"Use of untyped nil in %s%s",
					article,
					context_name,
				)
				operand.mode = Addressing_Invalid
				return
			}
			target_type = default_type(operand.type)
			if type_ != nil && !is_type_any(type_) {
				if !is_type_typed(target_type) {
					fmt.assertf(false, "%s", strings.to_string(type_to_string(type_)))
				}
			}
			add_type_info_type(c, type_)
			add_type_info_type(c, target_type)
		}

		convert_to_typed(c, operand, target_type)
		if operand.mode == Addressing_Invalid {
			return
		}
	}

	if type_ == nil {
		return
	}

	// a bit_field field's width is on its entity, not its type
	if c.bit_field_bit_size != 0 &&
	   operand.mode == Addressing_Constant &&
	   is_type_typed(operand.type) {
		check_is_expressible(c, operand, type_)
		if operand.mode == Addressing_Invalid {
			return
		}
	}

	if operand.mode == Addressing_ProcGroup {
		good := false
		if type_ != nil && is_type_proc(type_) {
			procs := proc_group_entities(c, operand^)
			// NOTE(bill): These should be done
			for e in procs {
				t := base_type(e.type)
				if t == t_invalid {
					continue
				}
				x: Operand
				x.mode = Addressing_Value
				x.type = t
				if check_is_assignable_to(c, &x, type_) {
					if operand.expr.kind == Ast_SelectorExpr {
						add_entity_use(c, operand.expr.SelectorExpr.selector, e)
					} else {
						add_entity_use(c, operand.expr, e)
					}
					good = true
					break
				}
			}
		}

		if !good {
			expr_str := expr_to_string(operand.expr)
			op_type_str := type_to_string(operand.type)
			type_str := type_to_string(type_)

			defer gb_string_free(type_str)
			defer gb_string_free(op_type_str)
			defer gb_string_free(expr_str)

			article := error_article(context_name) // Grab definite or indefinite article matching `context_name`, or "" if not found.

			// TODO(bill): is this a good enough error message?
			error(
				operand.expr,
				"Cannot assign overloaded procedure group '%s' to '%s' in %s%s",
				strings.to_string(expr_str),
				strings.to_string(op_type_str),
				article,
				context_name,
			)
			operand.mode = Addressing_Invalid
		}

		convert_to_typed(c, operand, type_)
		return
	}

	if check_is_assignable_to(c, operand, type_) {
		if operand.mode == Addressing_Constant &&
		   type_conversion_is_variant(type_, operand.type) {
			// NOTE(bill): : never re-check the expression because a procedure literal within it would have its body checked twice
			operand.value.variant_type = operand.type
			add_type_and_value(
				c,
				operand.expr,
				operand.mode,
				operand.type,
				operand.value,
			)
			operand.value = exact_value_variant(operand.expr)
		}
		if operand.mode == Addressing_Type && is_type_typeid(type_) {
			add_type_info_type(c, operand.type)
			add_type_and_value(
				c,
				operand.expr,
				Addressing_Value,
				type_,
				exact_value_typeid(operand.type),
			)
		}
	} else {
		expr_str := expr_to_string(operand.expr)
		op_type_str := type_to_string(operand.type)
		type_str := type_to_string(type_)

		defer gb_string_free(type_str)
		defer gb_string_free(op_type_str)
		defer gb_string_free(expr_str)

		article := error_article(context_name) // Grab definite or indefinite article matching `context_name`, or "" if not found.

		#partial switch operand.mode {
		case Addressing_Builtin:
			error(
				operand.expr,
				"Cannot assign built-in procedure '%s' to %s%s",
				strings.to_string(expr_str),
				article,
				context_name,
			)
		case Addressing_Type:
			if is_type_polymorphic(operand.type) {
				error(
					operand.expr,
					"Cannot assign '%s', a polymorphic type, to %s%s",
					strings.to_string(op_type_str),
					article,
					context_name,
				)
			} else {
				begin_error_block()
				defer end_error_block()
				error(
					operand.expr,
					"Cannot assign '%s', a type, to %s%s",
					strings.to_string(op_type_str),
					article,
					context_name,
				)
				if type_ != nil && are_types_identical(type_, t_any) {
					error_line(
						"\tSuggestion: 'typeid_of(%s)'",
						strings.to_string(expr_str),
					)
				}
			}
		case:
			// TODO(bill): is this a good enough error message?
			{
				op_type_extra := gb_string_make(heap_allocator(), "")
				type_extra := gb_string_make(heap_allocator(), "")
				defer gb_string_free(op_type_extra)
				defer gb_string_free(type_extra)

				on := gb_string_length(op_type_str)
				tn := gb_string_length(type_str)
				if on == tn &&
				   string(op_type_str.buf[:on]) == string(type_str.buf[:on]) {
					op_pkg := get_package_of_type(operand.type)
					type_pkg := get_package_of_type(type_)
					if op_pkg != nil {
						op_type_extra = gb_string_append_fmt(
							op_type_extra,
							" (package %s)",
							op_pkg.name,
						)
					}
					if type_pkg != nil {
						type_extra = gb_string_append_fmt(
							type_extra,
							" (package %s)",
							type_pkg.name,
						)
					}
				}

				begin_error_block()
				defer end_error_block()
				error(
					operand.expr,
					"Cannot assign value '%s' of type '%s%s' to '%s%s' in %s%s",
					strings.to_string(expr_str),
					strings.to_string(op_type_str),
					strings.to_string(op_type_extra),
					strings.to_string(type_str),
					strings.to_string(type_extra),
					article,
					context_name,
				)
				check_assignment_error_suggestion(c, operand, type_)

				src := base_type(operand.type)
				dst := base_type(type_)
				if context_name == "procedure argument" {
					if is_type_slice(src) && are_types_identical(src.Slice.elem, dst) {
						a := expr_to_string(operand.expr)
						error_line(
							"\tSuggestion: Did you mean to pass the slice into the variadic parameter with ..%s?\n",
							strings.to_string(a),
						)
						gb_string_free(a)
					}
				} else if context_name == "bit_set 'in'" {
					if is_type_bit_set(operand.type) {
						error_line("\tSuggestion: Prefer <= if you want a superset\n")
					}
				}
				if src.kind == dst.kind && src.kind == Type_Proc {
					x := src
					y := dst
					same_inputs := are_types_identical_internal(
						x.Proc.params,
						y.Proc.params,
						false,
					)
					same_outputs := are_types_identical_internal(
						x.Proc.results,
						y.Proc.results,
						false,
					)
					if same_inputs &&
					   same_outputs &&
					   x.Proc.calling_convention != y.Proc.calling_convention {
						s_expected := type_to_string(y)
						s_got := type_to_string(x)

						error_line(
							"\tNote: The calling conventions differ between the procedure signature types\n",
						)
						error_line(
							"\t      Expected \"%s\", got \"%s\"\n",
							proc_calling_convention_strings[y.Proc.calling_convention],
							proc_calling_convention_strings[x.Proc.calling_convention],
						)
						error_line("\t      Expected: %s\n", strings.to_string(s_expected))
						error_line("\t      Got:      %s\n", strings.to_string(s_got))
						gb_string_free(s_got)
						gb_string_free(s_expected)
					} else if same_inputs &&
					   same_outputs &&
					   x.Proc.diverging != y.Proc.diverging {

						s_expected := type_to_string(y)
						if y.Proc.diverging {
							s_expected = gb_string_appendc(s_expected, " -> !")
						}

						s_got := type_to_string(x)
						if x.Proc.diverging {
							s_got = gb_string_appendc(s_got, " -> !")
						}

						error_line(
							"\tNote: One of the procedures is diverging while the other isn't\n",
						)
						error_line("\t      Expected: %s\n", strings.to_string(s_expected))
						error_line("\t      Got:      %s\n", strings.to_string(s_got))
						gb_string_free(s_got)
						gb_string_free(s_expected)
					} else if same_inputs && !same_outputs {
						s_expected := type_to_string(y.Proc.results)
						s_got := type_to_string(x.Proc.results)
						error_line(
							"\tNote: The return types differ between the procedure signature types\n",
						)
						error_line("\t      Expected: %s\n", strings.to_string(s_expected))
						error_line("\t      Got:      %s\n", strings.to_string(s_got))
						gb_string_free(s_got)
						gb_string_free(s_expected)
					} else if !same_inputs && same_outputs {
						s_expected := type_to_string(y.Proc.params)
						s_got := type_to_string(x.Proc.params)
						error_line(
							"\tNote: The input parameter types differ between the procedure signature types\n",
						)
						error_line("\t      Expected: %s\n", strings.to_string(s_expected))
						error_line("\t      Got:      %s\n", strings.to_string(s_got))
						gb_string_free(s_got)
						gb_string_free(s_expected)
					} else {
						s_expected := type_to_string(y)
						s_got := type_to_string(x)
						error_line("\tNote: The signature type do not match whatsoever\n")
						error_line("\t      Expected: %s\n", strings.to_string(s_expected))
						error_line("\t      Got:      %s\n", strings.to_string(s_got))
						gb_string_free(s_got)
						gb_string_free(s_expected)
					}
				}
			}
		}
		operand.mode = Addressing_Invalid

		return
	}
}

polymorphic_assign_index :: proc(
	gt_: ^^Type,
	dst_count: ^i64,
	source_count: i64,
	modify_type: bool,
) -> bool {
	gt := gt_^
	assert(gt.kind == Type_Generic)
	e := scope_lookup(gt.Generic.scope, gt.Generic.interned_name, 0)
	assert(e != nil)
	if e.kind == Entity_TypeName {
		dst_count^ = source_count

		if modify_type {
			gt_^ = nil
			e.kind = Entity_Constant
			e.Constant.value = exact_value_i64(source_count)
			e.type = t_untyped_integer
		}
		return true
	} else if e.kind == Entity_Constant {
		if e.Constant.value.kind != ExactValue_Integer {
			return false
		}
		count := big_int_to_i64(&e.Constant.value.value_integer)
		if count != source_count {
			return false
		}
		dst_count^ = source_count
		if modify_type {
			gt_^ = nil
		}
		return true
	}
	return false
}

check_cycle :: proc(c: ^CheckerContext, curr: ^Entity, report: bool) -> bool {
	if sync.atomic_load(&curr.state) != EntityState_InProgress {
		return false
	}
	for i in 0 ..< len(c.type_path^) {
		prev := c.type_path^[i]
		if prev == curr {
			if report {
				error(
					curr.token,
					"Illegal declaration cycle of `%s`",
					curr.token.string,
				)
				for j := i; j < len(c.type_path^); j += 1 {
					curr := c.type_path^[j]
					error(curr.token, "\t%s refers to", curr.token.string)
				}
				error(curr.token, "\t%s", curr.token.string)
				curr.type = t_invalid
			}
			return true
		}
	}
	return false
}

// NOTE(bill): this linear look-up table might be slow but because it's an error case, it should be fine
c_ident_suggestions :: [?]CIdentSuggestion {
	{"while", "'for'? Odin only has one loop construct: 'for'"},
	{"sizeof", "'size_of'?"},
	{"alignof", "'align_of'?"},
	{"offsetof", "'offset_of'?"},
	{"_Bool", "'bool'?"},
	{"char", "'u8', 'i8', or 'c.char' (which is part of 'core:c')?"},
	{"short", "'i16' or 'c.short' (which is part of 'core:c')?"},
	{"long", "'c.long' (which is part of 'core:c')?"},
	{"float", "'f32'?"},
	{"double", "'f64'?"},
	{"unsigned", "'c.uint' (which is part of 'core:c')?"},
	{"signed", "'c.int' (which is part of 'core:c')?"},
	{"size_t", "'uint', or 'c.size_t' (which is part of 'core:c')?"},
	{"ssize_t", "'int', or 'c.ssize_t' (which is part of 'core:c')?"},
	{"uintptr_t", "'uintptr'?"},
	{"intptr_t", "'uintptr' or `int` or something else?"},
	{"ptrdiff_t", "'int' or 'c.ptrdiff_t' (which is part of 'core:c')?"},
	{"intmax_t", "'c.intmax_t' (which is part of 'core:c')?"},
	{"uintmax_t", "'c.uintmax_t' (which is part of 'core:c')?"},
	{"uint8_t", "'u8'?"},
	{"int8_t", "'i8'?"},
	{"uint16_t", "'u16'?"},
	{"int16_t", "'i16'?"},
	{"uint32_t", "'u32'?"},
	{"int32_t", "'i32'?"},
	{"uint64_t", "'u64'?"},
	{"int64_t", "'i64'?"},
	{"uint128_t", "'u128'?"},
	{"int128_t", "'i128'?"},
	{"float32", "'f32'?"},
	{"float64", "'f64'?"},
	{"float32_t", "'f32'?"},
	{"float64_t", "'f64'?"},
}

resolve_alias_entity :: proc(
	c: ^CheckerContext,
	e: ^Entity,
	named_type: ^Type,
) -> ^Entity {
	e := e
	if e.kind == Entity_Constant && sync.atomic_load(&e.state) == EntityState_Unresolved {
		check_entity_decl(c, e, nil, named_type)
	}
	for (sync.atomic_load(&e.flags) & EntityFlag_Overridden) != 0 && e.aliased_of != nil {
		e = e.aliased_of
	}
	return e
}

check_in_progress_type_alias :: proc(c: ^CheckerContext, e: ^Entity) -> ^Type {
	for other in in_progress_alias_expansions {
		if other == e {
			// NOTE(bill): an alias-only cycle, which it is to be left to the usual error
			return nil
		}
	}
	d := decl_info_of_entity(e)
	if d == nil || d.init_expr == nil {
		return nil
	}
	nc := c^
	nc.scope = d.scope
	nc.decl = d
	nc.type_level = 0
	nc.curr_proc_calling_convention = ProcCC_Contextless
	if in_progress_alias_expansions.allocator.procedure == nil {
		in_progress_alias_expansions = make([dynamic]^Entity, heap_allocator())
	}
	append(&in_progress_alias_expansions, e)
	t := check_type(&nc, remove_type_alias_clutter(d.init_expr))
	pop(&in_progress_alias_expansions)
	return t
}

// Whether `e` is a column of `#soa[dynamic; N]T` reached through `using` on a value, which is not addressable
is_soa_inline_column_of_value :: proc(e: ^Entity) -> bool {
	if sync.atomic_load(&e.flags) & EntityFlag_Using == 0 || e.using_parent == nil {
		return false
	}
	if !is_type_slice(e.type) {
		return false
	}
	parent := e.using_parent
	if sync.atomic_load(&parent.flags) & EntityFlag_Value == 0 || is_type_pointer(parent.type) {
		return false
	}
	soa := base_type(parent.type)
	return(
		is_type_soa_struct(soa) &&
		soa.Struct.soa_kind == StructSoa_FixedCapacityDynamic \
	)
}

// Whether the variable `e` is an #soa element: the value of a for-in loop over an #soa array, or an #soa pointer
is_soa_element_variable :: proc(e: ^Entity) -> bool {
	if e == nil || e.kind != Entity_Variable {
		return false
	}
	if is_type_soa_pointer(e.type) {
		return true
	}
	return(
		sync.atomic_load(&e.flags) & EntityFlag_SoaPtrField != 0 &&
		e.Variable.for_loop_parent_type != nil &&
		is_type_soa_struct(type_deref(e.Variable.for_loop_parent_type)) \
	)
}

// Whether the operand `o` of `expr` is an #soa element, or a `#soa_split` field's value in one, spread over columns
is_soa_element_operand :: proc(o: ^Operand, expr: ^Ast) -> bool {
	expr := unparen_expr(expr)
	if o.mode == Addressing_SoaVariable {
		// NOTE(bill): a lane, `soa[i][j]`, is in a single column
		return(
			!(expr.kind == Ast_IndexExpr &&
				is_type_array(type_of_expr(expr.IndexExpr.expr))) \
		)
	}
	return(
		is_type_soa_pointer(o.type) ||
		is_soa_element_variable(entity_of_node(expr)) \
	)
}

// Whether `e`, reached through `using` on an #soa element, is a `#soa_split` field's value
is_soa_split_using_variable :: proc(e: ^Entity) -> bool {
	parent := e.using_parent
	return(
		sync.atomic_load(&e.flags) & EntityFlag_Using != 0 &&
		is_soa_element_variable(parent) &&
		is_soa_split_selection(
			type_deref(parent.type),
			lookup_field(parent.type, entity_interned_name(e), false),
		) \
	)
}

error_soa_column_not_addressable :: proc(o: ^Operand, node: ^Ast) {
	str := expr_to_string(node)
	error(
		node,
		"Cannot take the column '%s' of an #soa array, value is not addressable",
		strings.to_string(str),
	)
	gb_string_free(str)
	o.mode = Addressing_Invalid
	o.type = t_invalid
}

check_ident :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	n: ^Ast,
	named_type: ^Type,
	type_hint: ^Type,
	allow_import_name: bool,
) -> ^Entity {
	assert(n.kind == Ast_Ident)
	o.mode = Addressing_Invalid
	o.expr = n
	name := n.Ident.token.string
	e := scope_lookup(c.scope, n.Ident.interned, n.Ident.hash)
	if e == nil {
		if is_blank_ident(name) {
			error(n, "'_' cannot be used as a value")
		} else {
			begin_error_block()
			defer end_error_block()
			error(n, "Undeclared name: %s", name)
			// NOTE(bill): Loads of checks for C programmers
			for suggestion in c_ident_suggestions {
				if name == suggestion.name {
					error_line("\tSuggestion: Did you mean %s\n", suggestion.msg)
				}
			}
		}
		o.type = t_invalid
		o.mode = Addressing_Invalid
		if named_type != nil {
			set_base_type(named_type, t_invalid)
		}
		return nil
	}
	assert(sync.atomic_load(&e.flags) & EntityFlag_Overridden == 0)
	if sync.atomic_load(&e.parent_proc_decl) != nil && sync.atomic_load(&e.parent_proc_decl) != c.curr_proc_decl {
		if e.kind == Entity_Variable {
			if sync.atomic_load(&e.flags) & EntityFlag_Static == 0 {
				error(
					n,
					"Nested procedures do not capture its parent's variables: %s",
					name,
				)
				return nil
			}
		} else if e.kind == Entity_Label {
			error(
				n,
				"Nested procedures do not capture its parent's labels: %s",
				name,
			)
			return nil
		}
	}
	e = resolve_alias_entity(c, e, named_type)
	if e.kind == Entity_ProcGroup {
		pge := &e.ProcGroup
		d := decl_info_of_entity(e)
		check_entity_decl(c, e, d, nil)
		procs := pge.entities
		skip := false
		if type_hint != nil && is_type_proc(type_hint) {
			// NOTE(bill): These should be done
			for proc_ in procs {
				t := base_type(proc_.type)
				if t == t_invalid {
					continue
				}
				x: Operand
				x.mode = Addressing_Value
				x.type = t
				if check_is_assignable_to(c, &x, type_hint) {
					e = proc_
					add_entity_use(c, n, e)
					skip = true
					break
				}
			}
		}
		if !skip {
			o.mode = Addressing_ProcGroup
			o.type = t_invalid
			o.proc_group = e
			return nil
		}
	}
	add_entity_use(c, n, e)
	if sync.atomic_load(&e.state) == EntityState_Unresolved {
		check_entity_decl(c, e, nil, named_type)
	} else {
		wait_for_entity(e)
	}
	#partial switch e.kind {
	case Entity_Constant, Entity_Variable, Entity_TypeName:
		if check_cycle(c, e, true) {
			o.type = t_invalid
			return e
		}
	}
	if e.type == nil {
		// TODO(bill): Which is correct? return or compiler_error?
		// compiler_error("How did this happen? type: %s; identifier: %.*s\n", type_to_string(e->type), LIT(name));
		return nil
	}
	sync.atomic_or(&e.flags, EntityFlag_Used)
	type_ := e.type
	o.type = type_
	#partial switch e.kind {
	case Entity_Constant:
		if type_ == t_invalid {
			o.type = t_invalid
			return e
		}
		o.value = e.Constant.value
		if o.value.kind == ExactValue_Invalid {
			return e
		}
		if o.value.kind == ExactValue_Procedure {
			proc_ := strip_entity_wrapping(o.value.value_procedure)
			if proc_ != nil {
				o.mode = Addressing_Value
				o.type = proc_.type
				return proc_
			}
		}
		o.mode = Addressing_Constant
	case Entity_Variable:
		if sync.atomic_load(&e.flags) & EntityFlag_CVarArg != 0 && !c.allow_c_vararg_param {
			begin_error_block()
			defer end_error_block()
			error(o.expr, "'#c_vararg' parameter '%s' cannot be used directly", name)
			error_line(
				"\tSuggestion: use c_va_start to convert C varargs to c_va_list\n",
			)
			o.mode = Addressing_Invalid
			o.type = t_invalid
			return e
		}
		sync.atomic_or(&e.flags, EntityFlag_Used)
		if type_ == t_invalid {
			o.type = t_invalid
			return e
		}
		o.mode = Addressing_Variable
		if sync.atomic_load(&e.flags) & EntityFlag_Value != 0 {
			o.mode = Addressing_Value
		}
		if is_soa_inline_column_of_value(e) {
			error_soa_column_not_addressable(o, n)
		} else if o.mode == Addressing_Variable && is_soa_split_using_variable(e) {
			o.mode = Addressing_SoaVariable
		}
	case Entity_Procedure:
		o.mode = Addressing_Value
		o.value = exact_value_procedure(n)
	case Entity_Builtin:
		o.builtin_id = BuiltinProcId(e.Builtin.id)
		o.mode = Addressing_Builtin
	case Entity_TypeName:
		o.mode = Addressing_Type
		if check_cycle(c, e, true) {
			o.type = t_invalid
		}
		if o.type != nil &&
		   o.type.kind == Type_Named &&
		   o.type.Named.type_name.TypeName.is_type_alias {
			bt := base_type(o.type)
			if bt == nil && sync.atomic_load(&e.state) == EntityState_InProgress {
				bt = check_in_progress_type_alias(c, e)
			}
			if bt != nil && bt.kind != Type_Struct {
				if bt.kind == Type_Union {
					o.type = base_named_type(o.type)
				} else {
					o.type = bt
				}
			}
		}
	case Entity_ImportName:
		if !allow_import_name {
			error(n, "Use of import name '%s' not in the form of 'x.y'", name)
		}
		return e
	case Entity_LibraryName:
		if !allow_import_name {
			error(n, "Use of library '%s' not in foreign block", name)
		}
		return e
	case Entity_Label:
		o.mode = Addressing_NoValue
	case Entity_Nil:
		o.mode = Addressing_Value
	case Entity_AsmTemplate:
		if c.asm_template_hint != n {
			error(
				n,
				"'asm' templates must either be defined as a declaration or within a procedure call directly",
			)
			o.mode = Addressing_Invalid
			o.type = t_invalid
			return e
		}
		o.mode = Addressing_Value
	case:
		compiler_error("Unknown EntityKind %s", entity_strings[e.kind])
	}
	return e
}

check_unary_op :: proc(c: ^CheckerContext, o: ^Operand, op: Token) -> bool {
	if o.type == nil {
		str := expr_to_string(o.expr)
		error(o.expr, "Expression has no value '%s'", strings.to_string(str))
		gb_string_free(str)
		return false
	}
	if o.mode == Addressing_Type {
		str := type_to_string(o.type)
		error(
			o.expr,
			"Expected an expression for operator '%s', got type '%s'",
			op.string,
			strings.to_string(str),
		)
		gb_string_free(str)
		return false
	}
	type_ := base_type(core_array_type(o.type))
	str: gbString
	#partial switch op.kind {
	case Token_Add, Token_Sub:
		if !is_type_numeric(type_) {
			str = expr_to_string(o.expr)
			error(
				op,
				"Operator '%s' is not allowed with '%s'",
				op.string,
				strings.to_string(str),
			)
			gb_string_free(str)
		}
	case Token_Xor:
		if !is_type_integer(type_) &&
		   !is_type_boolean(type_) &&
		   !is_type_bit_set(type_) {
			error(
				op,
				"Operator '%s' is only allowed with integers, booleans, or bit sets",
				op.string,
			)
		}
	case Token_Not:
		if !is_type_boolean(type_) || is_type_array_like(o.type) {
			begin_error_block()
			defer end_error_block()
			error(
				op,
				"Operator '%s' is only allowed on boolean expressions",
				op.string,
			)
			if is_type_integer(type_) {
				str = expr_to_string(o.expr)
				error_line("\tSuggestion: Did you mean to do one of the following?\n")
				error_line("\t\t'%s == 0'?\n", strings.to_string(str))
				error_line("\t\tUse of the bitwise not operator '~'?\n")
				gb_string_free(str)
			}
		} else {
			o.type = t_untyped_bool
		}
	case Token_Mul:
		begin_error_block()
		defer end_error_block()
		error(op, "Operator '%s' is not a valid unary operator in Odin", op.string)
		if is_type_pointer(o.type) {
			str = expr_to_string(o.expr)
			error_line("\tSuggestion: Did you mean '%s^'?\n", strings.to_string(str))
			o.type = type_deref(o.type)
		} else if is_type_multi_pointer(o.type) {
			str = expr_to_string(o.expr)
			error_line(
				"\tSuggestion: The value is a multi-pointer, did you mean '%s[0]'?\n",
				strings.to_string(str),
			)
			o.type = type_deref(o.type, true)
		}
	case:
		error(op, "Unknown operator '%s'", op.string)
		return false
	}
	return true
}

check_binary_op :: proc(c: ^CheckerContext, o: ^Operand, op: Token) -> bool {
	main_type := o.type
	type_ := base_type(core_array_type(main_type))
	ct := core_type(type_)

	#partial switch op.kind {
	case Token_Sub, Token_SubEq:
		if is_type_bit_set(type_) {
			return true
		} else if !is_type_numeric(type_) {
			error(
				op,
				"Operator '%s' is only allowed with numeric expressions",
				op.string,
			)
			return false
		}
	case Token_Quo, Token_QuoEq:
		if is_type_matrix(main_type) {
			error(op, "Operator '%s' is not allowed with matrix types", op.string)
			return false
		} else if is_type_simd_vector(main_type) && is_type_integer(type_) {
			error(
				op,
				"Operator '%s' is not allowed with #simd types with integer elements",
				op.string,
			)
			return false
		}
		/*fallthrough*/
		fallthrough
	case Token_Mul, Token_MulEq:
		if is_type_bit_set(type_) {
			error(op, "Operator '%s' is not allowed with bit sets", op.string)
			return false
		}
		fallthrough
	case Token_AddEq:
		if is_type_bit_set(type_) {
			return true
		} else if !is_type_numeric(type_) {
			error(
				op,
				"Operator '%s' is only allowed with numeric expressions",
				op.string,
			)
			return false
		}
	case Token_Add:
		if is_type_string(type_) {
			if o.mode == Addressing_Constant {
				return true
			}
			error(op, "String concatenation is only allowed with constant strings")
			return false
		} else if is_type_bit_set(type_) {
			return true
		} else if !is_type_numeric(type_) {
			error(
				op,
				"Operator '%s' is only allowed with numeric expressions",
				op.string,
			)
			return false
		}
	case Token_And, Token_Or, Token_AndEq, Token_OrEq, Token_Xor, Token_XorEq:
		if !is_type_integer(ct) && !is_type_boolean(ct) && !is_type_bit_set(ct) {
			error(
				op,
				"Operator '%s' is only allowed with integers, booleans, or bit sets",
				op.string,
			)
			return false
		}
	case Token_Mod, Token_ModMod, Token_ModEq, Token_ModModEq:
		if is_type_matrix(main_type) {
			error(op, "Operator '%s' is not allowed with matrix types", op.string)
			return false
		}
		if !is_type_integer(type_) {
			error(op, "Operator '%s' is only allowed with integers", op.string)
			return false
		} else if is_type_simd_vector(main_type) {
			error(
				op,
				"Operator '%s' is not allowed with #simd types with integer elements",
				op.string,
			)
			return false
		}
	case Token_AndNot, Token_AndNotEq:
		if !is_type_integer(ct) && !is_type_bit_set(ct) {
			error(
				op,
				"Operator '%s' is only allowed with integers and bit sets",
				op.string,
			)
			return false
		}
	case Token_CmpAnd, Token_CmpOr, Token_CmpAndEq, Token_CmpOrEq:
		if !is_type_boolean(type_) {
			error(
				op,
				"Operator '%s' is only allowed with boolean expressions",
				op.string,
			)
			return false
		}
	case:
		error(op, "Unknown operator '%s'", op.string)
		return false
	}
	return true
}

check_update_float_precision :: proc(
	value: ^ExactValue,
	type_: ^Type,
) -> bool {
	type_ := core_type(type_)
	if type_.kind != Type_Basic {
		return false
	}
	#partial switch type_.Basic.kind {
	case Basic_f16, Basic_f16le, Basic_f16be:
		// TODO(bill): This is not technically correct for 16-bit floats, but it will be better than before
		/*fallthrough*/
		fallthrough
	case Basic_f32, Basic_f32le, Basic_f32be:
		x_64 := exact_value_to_f64(value^)
		x_32 := f32(x_64)
		if f64(x_32) != x_64 {
			// make sure there IS precision loss
			value^ = exact_value_float(f64(x_32))
			return true
		}
	}
	return false
}

exact_value_round_component_to_float :: proc(
	comp: ExactValue,
	mantissa_bits: i32,
	ebias: i32,
) -> ExactValue {
	comp := comp
	#partial switch comp.kind {
	case ExactValue_Rational:
		return exact_value_float(
			big_rat_to_float(
				&comp.value_rational.a,
				&comp.value_rational.b,
				int(mantissa_bits),
				int(ebias),
			),
		)
	case ExactValue_Integer:
		r := exact_value_rational_from_integer(&comp.value_integer)
		return exact_value_float(
			big_rat_to_float(
				&r.value_rational.a,
				&r.value_rational.b,
				int(mantissa_bits),
				int(ebias),
			),
		)
	}
	return exact_value_to_float(comp)
}

complex_quaternion_element_float_format :: proc(
	type_: ^Type,
	mantissa_bits: ^i32,
	ebias: ^i32,
) {
	mantissa_bits^ = 52
	ebias^ = 1023
	#partial switch type_.Basic.kind {
	case Basic_complex32, Basic_quaternion64:
		mantissa_bits^ = 10
		ebias^ = 15
	case Basic_complex64, Basic_quaternion128:
		mantissa_bits^ = 23
		ebias^ = 127
	}
}

exact_value_component_overflows_float :: proc(
	comp: ExactValue,
	mantissa_bits: i32,
	ebias: i32,
) -> bool {
	if comp.kind != ExactValue_Integer && comp.kind != ExactValue_Rational {
		return false
	}
	r := exact_value_round_component_to_float(comp, mantissa_bits, ebias)
	return math.is_inf(r.value_float) || math.is_nan(r.value_float)
}

check_representable_as_constant :: proc(
	c: ^CheckerContext,
	in_value: ExactValue,
	type_: ^Type,
	out_value: ^ExactValue,
) -> bool {
	in_value := in_value
	type_ := type_
	if in_value.kind == ExactValue_Invalid {
		// NOTE(bill): There's already been an error
		return true
	}

	type_ = core_type(type_)
	if type_ == t_invalid {
		return false
	} else if is_type_boolean(type_) {
		return in_value.kind == ExactValue_Bool
	} else if is_type_string(type_) {
		if in_value.kind == ExactValue_String16 {
			return is_type_string16(type_) || is_type_cstring16(type_)
		}
		if in_value.kind != ExactValue_String {
			return false
		}
		// NOTE: a UTF-8 constant has to be re-expressed in UTF-16, otherwise its length and
		// indices stay those of the UTF-8 encoding
		if is_type_string16(type_) || is_type_cstring16(type_) {
			if out_value != nil {
				out_value^ = exact_value_string16(
					string_to_string16(permanent_allocator(), in_value.value_string),
				)
			}
		}
		return true
	} else if is_type_integer(type_) || is_type_rune(type_) {
		v := exact_value_to_integer(in_value)
		if v.kind != ExactValue_Integer {
			return false
		}
		if out_value != nil do out_value^ = v

		if is_type_untyped(type_) {
			return true
		}

		i := v.value_integer
		byte_size := type_size_of(type_)
		umax, imin, imax: BigInt
		umax_64: u64
		imin_64, imax_64: i64
		if c.bit_field_bit_size > 0 {
			bit_size := min(i64(8 * byte_size), i64(c.bit_field_bit_size))
			big_int_from_u64(&umax, 1)
			big_int_from_i64(&imin, 1)
			big_int_from_i64(&imax, 1)
			bu, bi: BigInt
			big_int_from_i64(&bu, bit_size)
			big_int_from_i64(&bi, bit_size - 1)
			big_int_shl_eq(&umax, &bu)
			mp_decr(&umax)
			big_int_shl_eq(&imin, &bi)
			big_int_neg(&imin, &imin)
			big_int_shl_eq(&imax, &bi)
			mp_decr(&imax)
		} else {
			if byte_size <= 8 {
				umax_64 = unsigned_integer_maxs[byte_size]
				imin_64 = signed_integer_mins[byte_size]
				imax_64 = signed_integer_maxs[byte_size]
			} else {
				big_int_from_u64(&umax, 1)
				big_int_from_i64(&imin, 1)
				big_int_from_i64(&imax, 1)
				bi128, bi127: BigInt
				big_int_from_i64(&bi128, 128)
				big_int_from_i64(&bi127, 127)
				big_int_shl_eq(&umax, &bi128)
				mp_decr(&umax)
				big_int_shl_eq(&imin, &bi127)
				big_int_neg(&imin, &imin)
				big_int_shl_eq(&imax, &bi127)
				mp_decr(&imax)
			}
		}
		#partial switch type_.Basic.kind {
		case Basic_rune,
		     Basic_i8,
		     Basic_i16,
		     Basic_i32,
		     Basic_i64,
		     Basic_int,
		     Basic_i16le,
		     Basic_i32le,
		     Basic_i64le,
		     Basic_i16be,
		     Basic_i32be,
		     Basic_i64be:
			if c.bit_field_bit_size == 0 {
				// NOTE: the check below is a magnitude test (mp_count_bits() <= 64),
				// big_int_to_i64 would wrap u64 max to -1 and pass for any signed type.
				// Compare magnitudes instead
				if !big_int_can_be_represented_in_64_bits(&i) {
					return false
				}
				mag := mp_get_mag_u64(&i)
				if big_int_is_neg(&i) {
					return mag <= u64(-(imin_64 + 1)) + 1 // |imin_64|, without overflowing i64
				}
				return mag <= u64(imax_64)
			}
			/*fallthrough*/
			fallthrough
		case Basic_i128le, Basic_i128, Basic_i128be:
			// return imin <= i && i <= imax;
			a := big_int_cmp(&imin, &i)
			b := big_int_cmp(&i, &imax)
			return a <= 0 && b <= 0
		case Basic_u8,
		     Basic_u16,
		     Basic_u32,
		     Basic_u64,
		     Basic_uint,
		     Basic_uintptr,
		     Basic_u16le,
		     Basic_u32le,
		     Basic_u64le,
		     Basic_u16be,
		     Basic_u32be,
		     Basic_u64be:
			if c.bit_field_bit_size == 0 {
				if big_int_is_neg(&i) {
					return false
				}
				if !big_int_can_be_represented_in_64_bits(&i) {
					return false
				}
				val64 := big_int_to_u64(&i)
				return val64 <= umax_64
			}
			/*fallthrough*/
			fallthrough
		case Basic_u128, Basic_u128le, Basic_u128be:
			// return 0ull <= i && i <= umax;
			b := big_int_cmp(&i, &umax)
			return i.sign != .Negative && b <= 0
		case Basic_UntypedInteger:
			return true
		case:
			panic("Compiler error: Unknown integer type!")
		}
	} else if is_type_float(type_) {
		v: ExactValue
		if in_value.kind == ExactValue_Rational {
			// Round the exact rational directly to the target format (single rounding, ties-to-even),
			// rather than rational -> f64 -> f16/f32 which would round twice.
			mantissa_bits: i32 = 52
			ebias: i32 = 1023
			#partial switch type_.Basic.kind {
			case Basic_f16, Basic_f16le, Basic_f16be:
				mantissa_bits = 10
				ebias = 15
			case Basic_f32, Basic_f32le, Basic_f32be:
				mantissa_bits = 23
				ebias = 127
			}
			v = exact_value_float(
				big_rat_to_float(
					&in_value.value_rational.a,
					&in_value.value_rational.b,
					int(mantissa_bits),
					int(ebias),
				),
			)
		} else {
			v = exact_value_to_float(in_value)
			if v.kind != ExactValue_Float {
				return false
			}
			check_update_float_precision(&v, type_)
		}
		// An exact finite constant (integer or rational) that overflows the target float's range is not
		// representable by it; without this it would silently become +/-Inf (e.g. `x: f64 = 1.0e400`).
		if in_value.kind == ExactValue_Integer ||
		   in_value.kind == ExactValue_Rational {
			overflowed := math.is_inf(v.value_float) || math.is_nan(v.value_float)
			if !overflowed {
				#partial switch type_.Basic.kind {
				case Basic_f16, Basic_f16le, Basic_f16be:
					// `check_update_float_precision` only rounds `f16` to `f32` precision, so a value
					// that is finite as `f32` but out of range for `f16` must be caught explicitly.
					if math.is_inf(f64(f16_to_f32(f32_to_f16(f32(v.value_float))))) {
						overflowed = true
					}
				}
			}
			if overflowed {
				// Leave `out_value` unset so the diagnostic reports the exact (finite) source value.
				return false
			}
		}
		if out_value != nil do out_value^ = v
		#partial switch type_.Basic.kind {
		case Basic_f16, Basic_f16le, Basic_f16be:
			/*fallthrough*/
			fallthrough
		case Basic_f32, Basic_f32le, Basic_f32be:
			return true
		case Basic_f64, Basic_f64le, Basic_f64be:
			return true
		case Basic_UntypedFloat:
			return true
		case:
			panic("Compiler error: Unknown float type!")
		}
	} else if is_type_complex(type_) {
		v := exact_value_to_complex(in_value)
		if v.kind != ExactValue_Complex {
			return false
		}
		#partial switch type_.Basic.kind {
		case Basic_complex32, Basic_complex64, Basic_complex128:
			real := exact_value_real(v)
			imag := exact_value_imag(v)
			if real.kind != ExactValue_Invalid && imag.kind != ExactValue_Invalid {
				mantissa_bits, ebias: i32
				complex_quaternion_element_float_format(type_, &mantissa_bits, &ebias)
				// A finite component that overflows the element float is not representable (parity with
				// scalar floats). Leave out_value unset so the diagnostic reports the source value.
				if exact_value_component_overflows_float(real, mantissa_bits, ebias) ||
				   exact_value_component_overflows_float(imag, mantissa_bits, ebias) {
					return false
				}
				if out_value != nil {
					out_value^ = exact_value_complex_ev(
						exact_value_round_component_to_float(real, mantissa_bits, ebias),
						exact_value_round_component_to_float(imag, mantissa_bits, ebias),
					)
				}
				return true
			}
		case Basic_UntypedComplex:
			return true
		case:
			panic("Compiler error: Unknown complex type!")
		}
		return false
	} else if is_type_quaternion(type_) {
		v := exact_value_to_quaternion(in_value)
		if v.kind != ExactValue_Quaternion {
			return false
		}
		#partial switch type_.Basic.kind {
		case Basic_quaternion64, Basic_quaternion128, Basic_quaternion256:
			real := exact_value_real(v)
			imag := exact_value_imag(v)
			jmag := exact_value_jmag(v)
			kmag := exact_value_kmag(v)
			if real.kind != ExactValue_Invalid && imag.kind != ExactValue_Invalid {
				mantissa_bits, ebias: i32
				complex_quaternion_element_float_format(type_, &mantissa_bits, &ebias)
				// A finite component that overflows the element float is not representable (parity with
				// scalar floats). Leave out_value unset so the diagnostic reports the source value.
				if exact_value_component_overflows_float(real, mantissa_bits, ebias) ||
				   exact_value_component_overflows_float(imag, mantissa_bits, ebias) ||
				   exact_value_component_overflows_float(jmag, mantissa_bits, ebias) ||
				   exact_value_component_overflows_float(kmag, mantissa_bits, ebias) {
					return false
				}
				if out_value != nil {
					out_value^ = exact_value_quaternion_ev(
						exact_value_round_component_to_float(real, mantissa_bits, ebias),
						exact_value_round_component_to_float(imag, mantissa_bits, ebias),
						exact_value_round_component_to_float(jmag, mantissa_bits, ebias),
						exact_value_round_component_to_float(kmag, mantissa_bits, ebias),
					)
				}
				return true
			}
		case Basic_UntypedComplex:
			if out_value != nil do out_value^ = exact_value_to_quaternion(out_value^)
			return true
		case Basic_UntypedQuaternion:
			return true
		case:
			panic("Compiler error: Unknown complex type!")
		}
		return false
	} else if is_type_pointer(type_) {
		if in_value.kind == ExactValue_Pointer {
			return true
		}
		if in_value.kind == ExactValue_Integer {
			return false
			// return true;
		}
		if in_value.kind == ExactValue_String {
			return false
		}
		if in_value.kind == ExactValue_String16 {
			return false
		}
		if out_value != nil do out_value^ = in_value
	} else if is_type_bit_set(type_) {
		if in_value.kind == ExactValue_Integer {
			return true
		}
	} else if is_type_typeid(type_) {
		if in_value.kind == ExactValue_Compound {
			assert(in_value.value_compound.kind == Ast_CompoundLit)
			cl := &in_value.value_compound.CompoundLit
			if len(cl.elems) == 0 {
				in_value = exact_value_typeid(nil)
			} else {
				return false
			}
		}
		if in_value.kind == ExactValue_Typeid {
			if out_value != nil do out_value^ = in_value
			return true
		}
	}
	return false
}

check_integer_exceed_suggestion :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	type_: ^Type,
	max_bit_size: i64 = 0,
) -> bool {
	if is_type_integer(type_) && o.value.kind == ExactValue_Integer {
		b := type_to_string(type_)
		defer gb_string_free(b)
		if is_type_enum(o.type) {
			if check_is_castable_to(c, o, type_) {
				ot := type_to_string(o.type)
				error_line(
					"\tSuggestion: Try casting the '%s' expression to '%s'",
					strings.to_string(ot),
					strings.to_string(b),
				)
				gb_string_free(ot)
			}
			return true
		}
		sz := type_size_of(type_)
		bit_size := 8 * sz
		size_changed := false
		if max_bit_size > 0 {
			size_changed = bit_size != max_bit_size
			bit_size = min(bit_size, max_bit_size)
		}
		bi := &o.value.value_integer
		if is_type_unsigned(type_) {
			one := big_int_make_u64(1)
			max_size := big_int_make_u64(1)
			bits := big_int_make_i64(bit_size)
			big_int_shl_eq(&max_size, &bits)
			big_int_sub_eq(&max_size, &one)
			if big_int_is_neg(bi) {
				error_line(
					"\tA negative value cannot be represented by the unsigned integer type '%s'\n",
					strings.to_string(b),
				)
				dst: BigInt
				big_int_neg(&dst, bi)
				if big_int_cmp(&dst, &max_size) < 0 {
					big_int_sub_eq(&dst, &one)
					dst_str := big_int_to_string(temporary_allocator(), &dst)
					t := type_to_string(type_)
					error_line("\tSuggestion: ~%s(%s)\n", strings.to_string(t), dst_str)
					gb_string_free(t)
				}
			} else {
				max_size_str := big_int_to_string(temporary_allocator(), &max_size)
				if size_changed {
					error_line(
						"\tThe maximum value that can be represented with that bit_field's field of '%s | %d' is '%s'\n",
						strings.to_string(b),
						bit_size,
						max_size_str,
					)
				} else {
					error_line(
						"\tThe maximum value that can be represented by '%s' is '%s'\n",
						strings.to_string(b),
						max_size_str,
					)
				}
			}
		} else {
			zero := big_int_make_u64(0)
			_ = zero
			one := big_int_make_u64(1)
			max_size := big_int_make_u64(1)
			bits := big_int_make_i64(bit_size - 1)
			big_int_shl_eq(&max_size, &bits)
			max_size_str: string
			if big_int_is_neg(bi) {
				big_int_neg(&max_size, &max_size)
				max_size_str = big_int_to_string(temporary_allocator(), &max_size)
			} else {
				big_int_sub_eq(&max_size, &one)
				max_size_str = big_int_to_string(temporary_allocator(), &max_size)
			}
			if size_changed {
				error_line(
					"\tThe maximum value that can be represented with that bit_field's field of '%s | %d' is '%s'\n",
					strings.to_string(b),
					bit_size,
					max_size_str,
				)
			} else {
				error_line(
					"\tThe maximum value that can be represented by '%s' is '%s'\n",
					strings.to_string(b),
					max_size_str,
				)
			}
		}
		return true
	}
	return false
}

// Returns how the empty value of `type` should be spelled when a numeric zero was written,
// or nullptr if there is nothing worth suggesting.
zero_value_suggestion :: proc(o: ^Operand, type_: ^Type) -> cstring {
	if o.value.kind != ExactValue_Integer &&
	   o.value.kind != ExactValue_Float &&
	   o.value.kind != ExactValue_Rational {
		return nil
	}
	if !is_exact_value_zero(&o.value) {
		return nil
	}
	return type_zero_value_string(type_)
}

check_assignment_error_suggestion :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	type_: ^Type,
	max_bit_size: i64 = 0,
) {
	a := expr_to_string(o.expr)
	b := type_to_string(type_)
	defer {
		gb_string_free(b)
		gb_string_free(a)
	}
	src := base_type(o.type)
	dst := base_type(type_)
	if is_type_array(src) && is_type_slice(dst) {
		s := src.Array.elem
		d := dst.Slice.elem
		if are_types_identical(s, d) {
			error_line(
				"\tSuggestion: The array expression may be sliced with %s[:]\n",
				strings.to_string(a),
			)
		}
	} else if is_type_dynamic_array(src) && is_type_slice(dst) {
		s := src.DynamicArray.elem
		d := dst.Slice.elem
		if are_types_identical(s, d) {
			error_line(
				"\tSuggestion: The dynamic array expression may be sliced with %s[:]\n",
				strings.to_string(a),
			)
		}
	} else if are_types_identical(src, dst) &&
	   !are_types_identical(o.type, type_) {
		error_line(
			"\tSuggestion: The expression may be directly casted to type %s\n",
			strings.to_string(b),
		)
	} else if are_types_identical(src, t_string) && is_type_u8_slice(dst) {
		error_line(
			"\tSuggestion: A string may be transmuted to %s\n",
			strings.to_string(b),
		)
		error_line(
			"\t            This is an UNSAFE operation as string data is assumed to be immutable,\n",
		)
		error_line(
			"\t            whereas slices in general are assumed to be mutable.\n",
		)
	} else if is_type_u8_slice(src) &&
	   are_types_identical(dst, t_string) &&
	   o.mode != Addressing_Constant {
		error_line(
			"\tSuggestion: The expression may be casted to %s\n",
			strings.to_string(b),
		)
	} else if check_integer_exceed_suggestion(c, o, type_, max_bit_size) {
		return
	} else if is_expr_inferred_fixed_array(c.type_hint_expr) &&
	   is_type_array_like(type_) &&
	   is_type_array_like(o.type) {
		s := expr_to_string(c.type_hint_expr)
		error_line(
			"\tSuggestion: Make sure that `%s` is attached to the compound literal directly\n",
			strings.to_string(s),
		)
		gb_string_free(s)
	} else if is_type_pointer(type_) &&
	   o.mode == Addressing_Variable &&
	   are_types_identical(type_deref(type_), o.type) {
		s := expr_to_string(o.expr)
		error_line("\tSuggestion: Did you mean `&%s`\n", strings.to_string(s))
		gb_string_free(s)
	} else if is_type_pointer(o.type) &&
	   are_types_identical(type_deref(o.type), type_) {
		s := expr_to_string(o.expr)
		text := strings.to_string(s)
		if text[0] == '&' {
			error_line("\tSuggestion: Did you mean `%s`\n", text[1:])
		} else {
			error_line("\tSuggestion: Did you mean `%s^`\n", text)
		}
		gb_string_free(s)
	}
}

check_cast_error_suggestion :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	type_: ^Type,
) {
	a := expr_to_string(o.expr)
	b := type_to_string(type_)
	defer {
		gb_string_free(b)
		gb_string_free(a)
	}
	src := base_type(o.type)
	dst := base_type(type_)
	if is_type_proc(src) && is_type_polymorphic(src) {
		if is_type_proc(dst) {
			error_line(
				"\tNote: the polymorphic procedure cannot be specialized to this procedure type\n",
			)
		} else {
			error_line(
				"\tNote: a polymorphic procedure has no value until it is specialized, e.g. by assigning it to a concrete procedure type\n",
			)
		}
	} else if is_type_array(src) && is_type_slice(dst) {
		s := src.Array.elem
		d := dst.Slice.elem
		if are_types_identical(s, d) {
			error_line(
				"\tSuggestion: the array expression may be sliced with %s[:]\n",
				strings.to_string(a),
			)
		}
	} else if is_type_pointer(o.type) && is_type_integer(type_) {
		if is_type_uintptr(type_) {
			error_line(
				"\tSuggestion: a pointer may be directly casted to %s\n",
				strings.to_string(b),
			)
		} else {
			error_line(
				"\tSuggestion: for a pointer to be casted to an integer, it must be converted to 'uintptr' first\n",
			)
			x := type_size_of(o.type)
			y := type_size_of(type_)
			if x != y {
				error_line(
					"\tNote: the type of expression and the type of the cast have a different size in bytes, %d vs %d\n",
					x,
					y,
				)
			}
		}
	} else if is_type_integer(o.type) && is_type_pointer(type_) {
		if is_type_uintptr(o.type) {
			error_line(
				"\tSuggestion: %s may be directly casted to %s\n",
				strings.to_string(a),
				strings.to_string(b),
			)
		} else {
			error_line(
				"\tSuggestion: for an integer to be casted to a pointer, it must be converted to 'uintptr' first\n",
			)
		}
	} else if are_types_identical(src, t_string) && is_type_u8_slice(dst) {
		error_line(
			"\tSuggestion: a string may be transmuted to %s\n",
			strings.to_string(b),
		)
	} else if (is_type_soa_struct(src) &&
		   src.Struct.soa_kind == StructSoa_Fixed &&
		   dst.kind == Type_Array) ||
	   (is_type_soa_struct(dst) &&
			   dst.Struct.soa_kind == StructSoa_Fixed &&
			   src.kind == Type_Array) {
		src_count :=
			src.kind == Type_Array ? src.Array.count : i64(src.Struct.soa_count)
		dst_count :=
			dst.kind == Type_Array ? dst.Array.count : i64(dst.Struct.soa_count)
		src_elem := src.kind == Type_Array ? src.Array.elem : src.Struct.soa_elem
		dst_elem := dst.kind == Type_Array ? dst.Array.elem : dst.Struct.soa_elem
		if src_count != dst_count {
			error_line(
				"\tNote: an #soa array and an array convert only at the same length, %d vs %d\n",
				src_count,
				dst_count,
			)
		} else {
			se := type_to_string(src_elem)
			de := type_to_string(dst_elem)
			error_line(
				"\tNote: an #soa array and an array convert only with the same element type, '%s' vs '%s'\n",
				strings.to_string(se),
				strings.to_string(de),
			)
			gb_string_free(de)
			gb_string_free(se)
		}
	} else if (is_type_soa_slice(src) && is_type_slice(dst)) ||
	   (is_type_slice(src) && is_type_soa_slice(dst)) {
		error_line(
			"\tSuggestion: 'copy' copies the elements between a slice and an #soa slice\n",
		)
	} else if check_integer_exceed_suggestion(c, o, type_) {
		return
	}
}

check_is_expressible :: proc(
	ctx: ^CheckerContext,
	o: ^Operand,
	type_: ^Type,
) -> bool {
	assert(o.mode == Addressing_Constant)
	out_value := o.value
	if is_type_constant_type(type_) &&
	   check_representable_as_constant(ctx, o.value, type_, &out_value) {
		o.value = out_value
		return true
	} else {
		o.value = out_value
		a := expr_to_string(o.expr)
		b := type_to_string(type_)
		c := type_to_string(o.type)
		s := exact_value_to_string(o.value)
		defer {
			gb_string_free(s)
			gb_string_free(c)
			gb_string_free(b)
			gb_string_free(a)
			o.mode = Addressing_Invalid
		}
		begin_error_block()
		defer end_error_block()
		if is_type_numeric(o.type) && is_type_numeric(type_) {
			if !is_type_integer(o.type) && is_type_integer(type_) {
				error(
					o.expr,
					"'%s' truncated to '%s', got %s",
					strings.to_string(a),
					strings.to_string(b),
					strings.to_string(s),
				)
			} else {
				max_bit_size: i64
				if ctx.bit_field_bit_size != 0 {
					max_bit_size = i64(ctx.bit_field_bit_size)
				}
				if are_types_identical(o.type, type_) {
					error(
						o.expr,
						"Numeric value '%s' from '%s' cannot be represented by '%s'",
						strings.to_string(s),
						strings.to_string(a),
						strings.to_string(b),
					)
				} else {
					error(
						o.expr,
						"Cannot convert numeric value '%s' from '%s' to '%s' from '%s'",
						strings.to_string(s),
						strings.to_string(a),
						strings.to_string(b),
						strings.to_string(c),
					)
				}
				check_assignment_error_suggestion(ctx, o, type_, max_bit_size)
			}
		} else {
			extra_text := ""
			suggestion := zero_value_suggestion(o, type_)
			if suggestion != nil {
				extra_text = fmt.tprintf(" - Did you want '%s'?", suggestion)
				if len(extra_text) > 63 {
					extra_text = extra_text[:63]
				}
			}
			error(
				o.expr,
				"Cannot convert '%s' to '%s' from '%s', got %s%s",
				strings.to_string(a),
				strings.to_string(b),
				strings.to_string(c),
				strings.to_string(s),
				extra_text,
			)
			check_assignment_error_suggestion(ctx, o, type_)
		}
		return false
	}
}

check_is_not_addressable :: proc(c: ^CheckerContext, o: ^Operand) -> bool {
	if o.expr != nil && o.expr.kind == Ast_SelectorExpr {
		if o.expr.SelectorExpr.is_bit_field {
			return true
		}
	}
	if o.mode == Addressing_OptionalOk {
		expr := unselector_expr(o.expr)
		if expr.kind != Ast_TypeAssertion {
			return true
		}
		ta := &expr.TypeAssertion
		tv := type_and_value_of_expr(ta.expr)
		if is_type_pointer(tv.type) {
			return false
		}
		if is_type_union(tv.type) && tv.mode == Addressing_Variable {
			return false
		}
		if is_type_any(tv.type) {
			return false
		}
		return true
	}
	if o.mode == Addressing_MapIndex {
		return false
	}
	expr := unparen_expr(o.expr)
	if expr.kind == Ast_CompoundLit {
		return false
	}
	return o.mode != Addressing_Variable && o.mode != Addressing_SoaVariable
}

exact_bit_set_all_set_mask :: proc(type_: ^Type) -> ExactValue {
	type_ := base_type(type_)
	assert(type_.kind == Type_BitSet)
	lower := type_.BitSet.lower
	upper := type_.BitSet.upper
	elem := type_.BitSet.elem
	underlying := type_.BitSet.underlying
	is_backed := underlying != nil
	b_lower, b_upper: BigInt
	big_int_from_i64(&b_lower, lower)
	big_int_from_i64(&b_upper, upper)
	one: BigInt
	big_int_from_u64(&one, 1)
	mask: BigInt
	if elem == nil {
		big_int_from_i64(&mask, -1)
	} else if is_type_enum(elem) {
		e := base_type(elem)
		assert(e.kind == Type_Enum)
		if (big_int_cmp(&e.Enum.min_value.value_integer, &b_lower) == 0 ||
			   is_backed) &&
		   big_int_cmp(&e.Enum.max_value.value_integer, &b_upper) == 0 {
			lower_base := is_backed ? min(i64(0), lower) : lower
			b_lower_base: BigInt
			big_int_from_i64(&b_lower_base, lower_base)
			for f in e.Enum.fields {
				if f.kind != Entity_Constant {
					continue
				}
				if f.Constant.value.kind != ExactValue_Integer {
					continue
				}
				shift_amount: BigInt
				big_int_sub(
					&shift_amount,
					&f.Constant.value.value_integer,
					&b_lower_base,
				)
				value: BigInt
				big_int_shl(&value, &one, &shift_amount)
				big_int_or(&mask, &mask, &value)
			}
		} else {
			// TODO(bill): enum range based");
			big_int_from_i64(&mask, -1)
		}
	} else {
		lower_base := lower
		for x := lower; x <= upper; x += 1 {
			shift_amount: BigInt
			big_int_from_i64(&shift_amount, x - lower_base)
			value: BigInt
			big_int_shl(&value, &one, &shift_amount)
			big_int_or(&mask, &mask, &value)
		}
	}
	res: ExactValue
	res.kind = ExactValue_Integer
	res.value_integer = mask
	return res
}

check_unary_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	op: Token,
	node: ^Ast,
) {
	#partial switch op.kind {
	case Token_And:
		// Pointer address
		if check_is_not_addressable(c, o) {
			if ast_node_expect(node, Ast_UnaryExpr) {
				ue := &node.UnaryExpr
				str := expr_to_string(ue.expr)
				defer gb_string_free(str)

				e := entity_of_node(ue.expr)
				if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_Param) != 0 {
					error(
						op,
						"Cannot take the pointer address of '%s' which is a procedure parameter",
						str,
					)
				} else if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_BitFieldField) != 0 {
					error(
						op,
						"Cannot take the pointer address of '%s' which is a bit_field's field",
						str,
					)
				} else {
					#partial switch o.mode {
					case Addressing_Constant:
						error(
							op,
							"Cannot take the pointer address of '%s' which is a constant",
							str,
						)
					case Addressing_SwizzleValue, Addressing_SwizzleVariable:
						error(
							op,
							"Cannot take the pointer address of '%s' which is a swizzle intermediate array value",
							str,
						)
					case:
						begin_error_block()
						defer end_error_block()
						error(op, "Cannot take the pointer address of '%s'", str)
						if e != nil {
							if (sync.atomic_load(&e.flags) & EntityFlag_ForValue) != 0 {
								parent_type := type_deref(e.Variable.for_loop_parent_type)
								if parent_type != nil && is_type_string(parent_type) {
									error_line(
										"\tSuggestion: Iterating over a string produces an intermediate 'rune' value which cannot be addressed.\n",
									)
								} else if parent_type != nil && is_type_tuple(parent_type) {
									error_line(
										"\tSuggestion: Iterating over a procedure does not produce values which are addressable.\n",
									)
								} else {
									error_line(
										"\tSuggestion: Did you want to pass the iterable value to the for statement by pointer to get addressable semantics?\n",
									)
								}
								if parent_type != nil && is_type_map(parent_type) {
									error_line(
										"\t            Prefer doing 'for key, &%s in ...'\n",
										e.token.string,
									)
								} else {
									error_line(
										"\t            Prefer doing 'for &%s in ...'\n",
										e.token.string,
									)
								}
							}
							if (sync.atomic_load(&e.flags) & EntityFlag_SwitchValue) != 0 {
								error_line(
									"\tSuggestion: Did you want to pass the value to the switch statement by pointer to get addressable semantics?\n",
								)
								error_line(
									"\t            Prefer doing 'switch &%s in ...'\n",
									e.token.string,
								)
							}
						}
					}
				}
			}
			o.mode = Addressing_Invalid
			return
		}
		if o.mode == Addressing_SoaVariable && node.kind == Ast_UnaryExpr {
			// NOTE(bill): `soa[i]`, `p^` and `soa[i][j]` have pointers of their own
			expr := unparen_expr(node.UnaryExpr.expr)
			if expr.kind == Ast_SelectorExpr || expr.kind == Ast_Ident {
				begin_error_block()
				defer end_error_block()
				str := expr_to_string(expr)
				error(
					op,
					"Cannot take the pointer address of '%s' which is a '#soa_split' field of an #soa element",
					str,
				)
				error_line(
					"\tEach of its fields is stored in an #soa column of its own. Take the address of one of its fields instead.\n",
				)
				gb_string_free(str)
				o.mode = Addressing_Invalid
				return
			}
		}
		soa_for_in_type: ^Type
		if node.kind == Ast_UnaryExpr {
			ue := &node.UnaryExpr
			e := entity_of_node(ue.expr)
			if e != nil &&
			   e.kind == Entity_Variable &&
			   (sync.atomic_load(&e.flags) & EntityFlag_SoaPtrField) != 0 &&
			   e.Variable.for_loop_parent_type != nil {
				soa_type := type_deref(e.Variable.for_loop_parent_type)
				if is_type_soa_struct(soa_type) {
					soa_for_in_type = soa_type
				}
			}
		}
		if soa_for_in_type != nil {
			// &v in for-in loop over #soa container
			o.type = alloc_type_soa_pointer(soa_for_in_type)
		} else if o.mode == Addressing_SoaVariable {
			assert(node.kind == Ast_UnaryExpr)
			ue := &node.UnaryExpr
			index_expr := unparen_expr(ue.expr)
			if ast_node_expect(index_expr, Ast_IndexExpr) {
				ie := &index_expr.IndexExpr
				soa_type := type_deref(type_of_expr(ie.expr))
				if is_type_soa_struct(soa_type) {
					o.type = alloc_type_soa_pointer(soa_type)
				} else {
					// &soa[i][j]
					if !is_type_array(soa_type) {
						fmt.assertf(
							false,
							"%s",
							strings.to_string(type_to_string(soa_type)),
						)
					}
					o.type = alloc_type_pointer(o.type)
				}
			} else {
				o.type = alloc_type_pointer(o.type)
			}
		} else {
			o.type = alloc_type_pointer(o.type)
		}
		#partial switch o.mode {
		case Addressing_OptionalOk, Addressing_MapIndex:
			o.mode = Addressing_OptionalOkPtr
		case:
			o.mode = Addressing_Value
		}
		return

	case Token_MulMul:
		// 'expand_values' operator
		if o.type == nil {
			return
		}
		if o.mode == Addressing_Type {
			type_str := type_to_string(o.type)
			error(
				node,
				"Cannot apply '**' to a type '%s', the operand must be a value of struct or array type",
				type_str,
			)
			gb_string_free(type_str)
		}
		type := base_type(o.type)
		if !is_type_struct(type) && !is_type_array(type) {
			type_str := type_to_string(o.type)
			error(
				node,
				"Expected a struct or array type to 'expand_values', got '%s'",
				type_str,
			)
			gb_string_free(type_str)
			return
		}
		tuple := alloc_type_tuple()
		if is_type_struct(type) {
			variable_count := len(type.Struct.fields)
			tuple.Tuple.variables = make(
				[]^Entity,
				variable_count,
				permanent_allocator(),
			)
			// NOTE(bill): don't copy the entities, this should be good enough
			copy(tuple.Tuple.variables, type.Struct.fields[:])
		} else if is_type_array(type) {
			variable_count := int(type.Array.count)
			tuple.Tuple.variables = make(
				[]^Entity,
				variable_count,
				permanent_allocator(),
			)
			for i in 0 ..< variable_count {
				tuple.Tuple.variables[i] = alloc_entity_array_elem(
					nil,
					blank_token,
					type.Array.elem,
					i32(i),
				)
			}
		}
		o.type = tuple
		o.mode = Addressing_Value
		if len(tuple.Tuple.variables) == 1 {
			o.type = tuple.Tuple.variables[0].type
		}
		return
	}
	if !check_unary_op(c, o, op) {
		o.mode = Addressing_Invalid
		return
	}
	if o.mode == Addressing_Constant {
		type := base_type(o.type)
		if !is_type_constant_type(o.type) {
			if is_type_array_like(o.type) {
				o.mode = Addressing_Value
				return
			}
			xt := type_to_string(o.type)
			err_str := expr_to_string(node)
			error(
				op,
				"Invalid type, '%s', for constant unary expression '%s'",
				xt,
				err_str,
			)
			gb_string_free(err_str)
			gb_string_free(xt)
			o.mode = Addressing_Invalid
			return
		}
		if op.kind == Token_Xor && is_type_untyped(type) {
			err_str := expr_to_string(node)
			error(
				op,
				"Bitwise not cannot be applied to untyped constants '%s'",
				err_str,
			)
			gb_string_free(err_str)
			o.mode = Addressing_Invalid
			return
		}
		if op.kind == Token_Sub && is_type_unsigned(type) {
			err_str := expr_to_string(node)
			error(op, "A unsigned constant cannot be negated '%s'", err_str)
			gb_string_free(err_str)
			o.mode = Addressing_Invalid
			return
		}
		precision: i32
		if is_type_typed(type) {
			precision = i32(8 * type_size_of(type))
		}
		is_unsigned := is_type_unsigned(type)
		if is_type_rune(type) {
			assert(!is_unsigned)
		}
		o.value = exact_unary_operator_value(
			op.kind,
			o.value,
			precision,
			is_unsigned,
		)
		if op.kind == Token_Xor && is_type_bit_set(type) {
			mask := exact_bit_set_all_set_mask(type)
			o.value = exact_binary_operator_value(Token_And, o.value, mask)
		}
		if is_type_typed(type) {
			if node != nil {
				o.expr = node
			}
			check_is_expressible(c, o, type)
		}
		return
	}
	o.mode = Addressing_Value
}

add_comparison_procedures_for_fields :: proc(c: ^CheckerContext, t: ^Type) {
	if t == nil {
		return
	}
	t := base_type(t)
	if !is_type_comparable(t) {
		return
	}
	#partial switch t.kind {
	case Type_Basic:
		#partial switch t.Basic.kind {
		case Basic_complex32:
			add_package_dependency(c, "runtime", "complex32_eq")
			add_package_dependency(c, "runtime", "complex32_ne")
		case Basic_complex64:
			add_package_dependency(c, "runtime", "complex64_eq")
			add_package_dependency(c, "runtime", "complex64_ne")
		case Basic_complex128:
			add_package_dependency(c, "runtime", "complex128_eq")
			add_package_dependency(c, "runtime", "complex128_ne")
		case Basic_quaternion64:
			add_package_dependency(c, "runtime", "quaternion64_eq")
			add_package_dependency(c, "runtime", "quaternion64_ne")
		case Basic_quaternion128:
			add_package_dependency(c, "runtime", "quaternion128_eq")
			add_package_dependency(c, "runtime", "quaternion128_ne")
		case Basic_quaternion256:
			add_package_dependency(c, "runtime", "quaternion256_eq")
			add_package_dependency(c, "runtime", "quaternion256_ne")
		case Basic_cstring:
			add_package_dependency(c, "runtime", "cstring_eq")
			add_package_dependency(c, "runtime", "cstring_ne")
		case Basic_string:
			add_package_dependency(c, "runtime", "string_eq")
			add_package_dependency(c, "runtime", "string_ne")
		case Basic_cstring16:
			add_package_dependency(c, "runtime", "cstring16_eq")
			add_package_dependency(c, "runtime", "cstring16_ne")
		case Basic_string16:
			add_package_dependency(c, "runtime", "string16_eq")
			add_package_dependency(c, "runtime", "string16_ne")
		}
	case Type_Struct:
		for field in t.Struct.fields {
			add_comparison_procedures_for_fields(c, field.type)
		}
	case Type_Union:
		for variant in t.Union.variants {
			add_comparison_procedures_for_fields(c, variant)
		}
	case Type_Array:
		add_comparison_procedures_for_fields(c, t.Array.elem)
	case Type_EnumeratedArray:
		add_comparison_procedures_for_fields(c, t.EnumeratedArray.elem)
	}
}

check_comparison :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	x: ^Operand,
	y: ^Operand,
	op: TokenKind,
) {
	if x.mode == Addressing_Type && y.mode == Addressing_Type {
		comp := are_types_identical(x.type, y.type)
		#partial switch op {
		case Token_CmpEq: /* comp = comp; */
		case Token_NotEq:
			comp = !comp
		}
		x.mode = Addressing_Constant
		x.type = t_untyped_bool
		x.value = exact_value_bool(comp)
		return
	}

	if x.mode == Addressing_Type && is_type_typeid(y.type) {
		add_type_info_type(c, x.type)
		add_type_info_type(c, y.type)
		add_type_and_value(
			c,
			x.expr,
			Addressing_Value,
			y.type,
			exact_value_typeid(x.type),
		)
		if y.mode == Addressing_Constant {
			comp := are_types_identical(x.type, y.value.value_typeid)
			if op == Token_NotEq {
				comp = !comp
			}
			x.mode = Addressing_Constant
			x.type = t_untyped_bool
			x.value = exact_value_bool(comp)
		} else {
			x.mode = Addressing_Value
			x.type = t_untyped_bool
		}
		return
	} else if is_type_typeid(x.type) && y.mode == Addressing_Type {
		add_type_info_type(c, x.type)
		add_type_info_type(c, y.type)
		add_type_and_value(
			c,
			y.expr,
			Addressing_Value,
			x.type,
			exact_value_typeid(y.type),
		)
		if x.mode == Addressing_Constant {
			comp := are_types_identical(y.type, x.value.value_typeid)
			if op == Token_NotEq {
				comp = !comp
			}
			x.mode = Addressing_Constant
			x.type = t_untyped_bool
			x.value = exact_value_bool(comp)
		} else {
			x.mode = Addressing_Value
			x.type = t_untyped_bool
		}
		return
	}

	err_str: gbString
	has_error := false
	if check_is_assignable_to(c, x, y.type) ||
	   check_is_assignable_to(c, y, x.type) {
		if sync.atomic_load(&x.type.failure) || sync.atomic_load(&y.type.failure) {
			// // skip any failures
			x.mode = Addressing_Value
			x.type = t_untyped_bool
			return
		}
		err_type := x.type
		defined := false
		#partial switch op {
		case Token_CmpEq, Token_NotEq:
			defined =
				(is_operand_nil(x^) && type_has_nil(y.type)) ||
				(is_operand_nil(y^) && type_has_nil(x.type)) ||
				(is_type_comparable(x.type) && is_type_comparable(y.type))
		case Token_Lt, Token_Gt, Token_LtEq, Token_GtEq:
			if are_types_identical(x.type, y.type) && is_type_bit_set(x.type) {
				defined = true
			} else {
				defined = is_type_ordered(x.type) && is_type_ordered(y.type)
			}
		}
		if !defined {
			xs := type_to_string(x.type, temporary_allocator())
			ys := type_to_string(y.type, temporary_allocator())
			err_str = gb_string_make(temporary_allocator(), "")
			has_error = true
			if !is_type_comparable(x.type) {
				err_str = gb_string_append_fmt(
					err_str,
					"Type '%s' is not simply comparable, so operator '%s' is not defined for it",
					strings.to_string(xs),
					token_strings[op],
				)
			} else if !is_type_comparable(y.type) {
				err_str = gb_string_append_fmt(
					err_str,
					"Type '%s' is not simply comparable, so operator '%s' is not defined for it",
					strings.to_string(ys),
					token_strings[op],
				)
			} else {
				err_str = gb_string_append_fmt(
					err_str,
					"Operator '%s' not defined between the types '%s' and '%s'",
					token_strings[op],
					strings.to_string(xs),
					strings.to_string(ys),
				)
			}
		} else {
			comparison_type := x.type
			if x.type == err_type && is_operand_nil(x^) {
				comparison_type = y.type
			}
			add_comparison_procedures_for_fields(c, comparison_type)
		}
	} else {
		xt, yt: gbString
		if x.mode == Addressing_ProcGroup {
			xt = gb_string_make(temporary_allocator(), "procedure group")
		} else {
			xt = type_to_string(x.type)
		}
		if y.mode == Addressing_ProcGroup {
			yt = gb_string_make(temporary_allocator(), "procedure group")
		} else {
			yt = type_to_string(y.type)
		}
		err_str = gb_string_make(temporary_allocator(), "")
		err_str = gb_string_append_fmt(
			err_str,
			"Mismatched types '%s' and '%s'",
			strings.to_string(xt),
			strings.to_string(yt),
		)
		has_error = true
	}

	if has_error {
		error(node, "Cannot compare expression. %s.", strings.to_string(err_str))
		x.type = t_untyped_bool
	} else {
		if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
			if is_type_constant_type(x.type) {
				if is_type_bit_set(x.type) {
					#partial switch op {
					case Token_CmpEq, Token_NotEq:
						x.value = exact_value_bool(
							compare_exact_values(op, x.value, y.value),
						)
					case Token_Lt, Token_LtEq:
						// subset: (lhs & rhs) == lhs. a proper subset also requires lhs != rhs
						lhs := x.value
						rhs := y.value
						both := exact_binary_operator_value(Token_And, lhs, rhs)
						res := compare_exact_values(Token_CmpEq, both, lhs)
						if op == Token_Lt {
							res = res && compare_exact_values(Token_NotEq, lhs, rhs)
						}
						x.value = exact_value_bool(res)
					case Token_Gt, Token_GtEq:
						// superset: (lhs & rhs) == rhs
						lhs := x.value
						rhs := y.value
						both := exact_binary_operator_value(Token_And, lhs, rhs)
						res := compare_exact_values(Token_CmpEq, both, rhs)
						if op == Token_Gt {
							res = res && compare_exact_values(Token_NotEq, lhs, rhs)
						}
						x.value = exact_value_bool(res)
					}
				} else {
					x.value = exact_value_bool(
						compare_exact_values(op, x.value, y.value),
					)
				}
			} else {
				x.mode = Addressing_Value
			}
		} else {
			x.mode = Addressing_Value
			update_untyped_expr_type(c, x.expr, default_type(x.type), true)
			update_untyped_expr_type(c, y.expr, default_type(y.type), true)
			size: i64
			if !is_type_untyped(x.type) {
				size = max(size, type_size_of(x.type))
			}
			if !is_type_untyped(y.type) {
				size = max(size, type_size_of(y.type))
			}
			if is_type_cstring(x.type) && is_type_cstring(y.type) {
				#partial switch op {
				case Token_CmpEq:
					add_package_dependency(c, "runtime", "cstring_eq")
				case Token_NotEq:
					add_package_dependency(c, "runtime", "cstring_ne")
				case Token_Lt:
					add_package_dependency(c, "runtime", "cstring_lt")
				case Token_Gt:
					add_package_dependency(c, "runtime", "cstring_gt")
				case Token_LtEq:
					add_package_dependency(c, "runtime", "cstring_le")
				case Token_GtEq:
					add_package_dependency(c, "runtime", "cstring_ge")
				}
			} else if is_type_cstring16(x.type) && is_type_cstring16(y.type) {
				#partial switch op {
				case Token_CmpEq:
					add_package_dependency(c, "runtime", "cstring16_eq")
				case Token_NotEq:
					add_package_dependency(c, "runtime", "cstring16_ne")
				case Token_Lt:
					add_package_dependency(c, "runtime", "cstring16_lt")
				case Token_Gt:
					add_package_dependency(c, "runtime", "cstring16_gt")
				case Token_LtEq:
					add_package_dependency(c, "runtime", "cstring16_le")
				case Token_GtEq:
					add_package_dependency(c, "runtime", "cstring16_ge")
				}
			} else if is_type_string16(x.type) || is_type_string16(y.type) {
				#partial switch op {
				case Token_CmpEq:
					add_package_dependency(c, "runtime", "string16_eq")
				case Token_NotEq:
					add_package_dependency(c, "runtime", "string16_ne")
				case Token_Lt:
					add_package_dependency(c, "runtime", "string16_lt")
				case Token_Gt:
					add_package_dependency(c, "runtime", "string16_gt")
				case Token_LtEq:
					add_package_dependency(c, "runtime", "string16_le")
				case Token_GtEq:
					add_package_dependency(c, "runtime", "string16_ge")
				}
			} else if is_type_string(x.type) || is_type_string(y.type) {
				#partial switch op {
				case Token_CmpEq:
					add_package_dependency(c, "runtime", "string_eq")
				case Token_NotEq:
					add_package_dependency(c, "runtime", "string_ne")
				case Token_Lt:
					add_package_dependency(c, "runtime", "string_lt")
				case Token_Gt:
					add_package_dependency(c, "runtime", "string_gt")
				case Token_LtEq:
					add_package_dependency(c, "runtime", "string_le")
				case Token_GtEq:
					add_package_dependency(c, "runtime", "string_ge")
				}
			} else if is_type_complex(x.type) || is_type_complex(y.type) {
				#partial switch op {
				case Token_CmpEq:
					switch 8 * size {
					case 64:
						add_package_dependency(c, "runtime", "complex64_eq")
					case 128:
						add_package_dependency(c, "runtime", "complex128_eq")
					}
				case Token_NotEq:
					switch 8 * size {
					case 64:
						add_package_dependency(c, "runtime", "complex64_ne")
					case 128:
						add_package_dependency(c, "runtime", "complex128_ne")
					}
				}
			} else if is_type_quaternion(x.type) || is_type_quaternion(y.type) {
				#partial switch op {
				case Token_CmpEq:
					switch 8 * size {
					case 128:
						add_package_dependency(c, "runtime", "quaternion128_eq")
					case 256:
						add_package_dependency(c, "runtime", "quaternion256_eq")
					}
				case Token_NotEq:
					switch 8 * size {
					case 128:
						add_package_dependency(c, "runtime", "quaternion128_ne")
					case 256:
						add_package_dependency(c, "runtime", "quaternion256_ne")
					}
				}
			}
		}
		x.type = t_untyped_bool
	}
}

check_shift :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	y: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) {
	assert(node.kind == Ast_BinaryExpr)
	be := &node.BinaryExpr

	y_is_untyped := is_type_untyped(y.type)
	if y_is_untyped {
		convert_to_typed(c, y, t_untyped_integer)
		if y.mode == Addressing_Invalid {
			if is_type_simd_vector(x.type) {
				s := be.op.kind == Token_Shl ? "shl" : "shr"
				error_line("\tSuggestion: Use 'simd.%s' or 'simd.%s_masked'\n", s, s)
			}
			x.mode = Addressing_Invalid
			return
		}
	} else if !is_type_unsigned(y.type) {
		begin_error_block()
		defer end_error_block()

		y_str := expr_to_string(y.expr)
		error(
			y.expr,
			"Shift amount '%s' must be an unsigned integer",
			strings.to_string(y_str),
		)
		gb_string_free(y_str)
		if is_type_simd_vector(x.type) {
			s := be.op.kind == Token_Shl ? "shl" : "shr"
			error_line("\tSuggestion: Use 'simd.%s' or 'simd.%s_masked'\n", s, s)
		}
		x.mode = Addressing_Invalid
		return
	}

	x_is_untyped := is_type_untyped(x.type)
	if !(x_is_untyped || is_type_integer(x.type)) {
		x_str := expr_to_string(x.expr)
		error(
			x.expr,
			"Shifted operand '%s' must be an integer",
			strings.to_string(x_str),
		)
		gb_string_free(x_str)
		x.mode = Addressing_Invalid
		return
	}

	if y.mode == Addressing_Constant {
		if big_int_is_neg(&y.value.value_integer) {
			y_str := expr_to_string(y.expr)
			error(
				y.expr,
				"Shift amount '%s' cannot be negative",
				strings.to_string(y_str),
			)
			gb_string_free(y_str)
			x.mode = Addressing_Invalid
			return
		}

		max_shift: BigInt
		big_int_from_u64(&max_shift, MAX_BIG_INT_SHIFT)
		if big_int_cmp(&y.value.value_integer, &max_shift) > 0 {
			y_str := expr_to_string(y.expr)
			error(
				y.expr,
				"Shift amount '%s' must be <= %d",
				strings.to_string(y_str),
				MAX_BIG_INT_SHIFT,
			)
			gb_string_free(y_str)
			x.mode = Addressing_Invalid
			return
		}
		if x.mode == Addressing_Constant {
			if x_is_untyped {
				convert_to_typed(c, x, t_untyped_integer)
				if x.mode == Addressing_Invalid {
					return
				}
				x.expr = node
				x.value = exact_value_shift(
					be.op.kind,
					exact_value_to_integer(x.value),
					exact_value_to_integer(y.value),
				)
				check_is_expressible(c, x, x.type)
				return
			}
			x.expr = node
			x.value = exact_value_shift(be.op.kind, x.value, y.value)
			check_is_expressible(c, x, x.type)
			return
		}
		if y_is_untyped {
			convert_to_typed(c, y, t_uint)
		}
		return
	}
	if x.mode == Addressing_Constant {
		if x_is_untyped {
			if type_hint != nil {
				if is_type_integer(type_hint) {
					convert_to_typed(c, x, type_hint)
				} else if is_type_any(type_hint) {
					convert_to_typed(c, x, default_type(t_untyped_integer))
				} else {
					x_str := expr_to_string(x.expr)
					type_str := type_to_string(type_hint)
					error(
						x.expr,
						"Shifted operand '%s' cannot convert to non-integer type '%s'",
						strings.to_string(x_str),
						strings.to_string(type_str),
					)
					gb_string_free(x_str)
					gb_string_free(type_str)
					x.mode = Addressing_Invalid
					return
				}
			} else {
				check_is_expressible(c, x, default_type(t_untyped_integer))
			}
			if x.mode == Addressing_Invalid {
				return
			}
		}
		x.mode = Addressing_Value
	}
}

check_is_castable_to :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	y: ^Type,
) -> bool {
	if are_types_identical(operand.type, y) {
		return true
	}
	if check_is_assignable_to(c, operand, y) {
		return true
	}

	is_constant := operand.mode == Addressing_Constant

	x := operand.type
	src := core_type(x)
	dst := core_type(y)
	if are_types_identical(src, dst) {
		return true
	}

	// if (is_type_tuple(src)) {
	// 	Ast *expr = unparen_expr(operand->expr);
	// 	if (expr && expr->kind == Ast_CallExpr) {
	// 		// NOTE(bill, 2021-04-19): Allow casting procedure calls with #optional_ok
	// 		ast_node(ce, CallExpr, expr);
	// 		Type *pt = base_type(type_of_expr(ce->proc));
	// 		if (pt->kind == Type_Proc && pt->Proc.optional_ok) {
	// 			if (pt->Proc.result_count > 0) {
	// 				Operand op = *operand;
	// 				op.type = pt->Proc.results->Tuple.variables[0]->type;
	// 				bool ok = check_is_castable_to(c, &op, y);
	// 				if (ok) {
	// 					ce->optional_ok_one = true;
	// 				}
	// 				return ok;
	// 			}
	// 		}
	// 	}
	// }

	if is_constant && is_type_untyped(src) && is_type_string(src) {
		if is_type_u8_array(dst) {
			assert(operand.value.kind == ExactValue_String)
			s := operand.value.value_string
			return i64(len(s)) == dst.Array.count
		}
		if is_type_u16_array(dst) {
			if operand.value.kind == ExactValue_String16 {
				s := operand.value.value_string16
				return i64(s.len) == dst.Array.count
			}
			assert(operand.value.kind == ExactValue_String)
			s := string_to_string16(heap_allocator(), operand.value.value_string)
			defer {
				if s.text != nil {
					delete(s.text[:s.len + 1], heap_allocator())
				}
			}

			return i64(s.len) == dst.Array.count
		}
		if is_type_rune_array(dst) {
			assert(operand.value.kind == ExactValue_String)
			s := operand.value.value_string
			return i64(gb_utf8_strnlen(s)) == dst.Array.count
		}
	}

	if dst.kind == Type_Array && src.kind == Type_Array {
		if dst.Array.count == src.Array.count {
			if are_types_identical(dst.Array.elem, src.Array.elem) {
				return true
			}
			op := operand^
			op.type = src.Array.elem
			return check_is_castable_to(c, &op, dst.Array.elem)
		}
	}

	if dst.kind == Type_Slice && src.kind == Type_Slice {
		return are_types_identical(dst.Slice.elem, src.Slice.elem)
	}

	// NOTE(bill): `(#soa[N]T)(a)` and `([N]T)(s)` copy the elements into the other layout.
	if is_type_soa_of_array(dst, src) || is_type_soa_of_array(src, dst) {
		return true
	}

	// Cast between booleans and integers
	if is_type_boolean(src) || is_type_integer(src) {
		if is_type_boolean(dst) || is_type_integer(dst) {
			return true
		}
	}

	// Cast between numbers
	if is_type_integer(src) || is_type_float(src) {
		if is_type_integer(dst) || is_type_float(dst) {
			return true
		}
	}

	if is_type_bit_field(src) {
		return are_types_identical(core_type(src.BitField.backing_type), dst)
	}
	if is_type_bit_field(dst) {
		return are_types_identical(src, core_type(dst.BitField.backing_type))
	}

	if is_type_integer(src) && is_type_rune(dst) {
		return true
	}
	if is_type_rune(src) && is_type_integer(dst) {
		return true
	}

	if is_type_complex(src) && is_type_complex(dst) {
		return true
	}

	if is_type_float(src) && is_type_complex(dst) {
		return true
	}
	if is_type_float(src) && is_type_quaternion(dst) {
		return true
	}
	if is_type_complex(src) && is_type_quaternion(dst) {
		return true
	}

	if is_type_quaternion(src) && is_type_quaternion(dst) {
		return true
	}

	if is_type_matrix(src) && is_type_matrix(dst) {
		assert(src.kind == Type_Matrix)
		assert(dst.kind == Type_Matrix)
		op := operand^
		op.type = src.Matrix.elem
		if !check_is_castable_to(c, &op, dst.Matrix.elem) {
			return false
		}

		if src.Matrix.row_count != src.Matrix.column_count {
			src_count := src.Matrix.row_count * src.Matrix.column_count
			dst_count := dst.Matrix.row_count * dst.Matrix.column_count
			return src_count == dst_count
		}

		return is_matrix_square(dst) && is_matrix_square(src)
	}

	// Cast between pointers
	if is_type_pointer(src) && is_type_pointer(dst) {
		return true
	}
	if is_type_multi_pointer(src) && is_type_multi_pointer(dst) {
		return true
	}
	if is_type_multi_pointer(src) && is_type_pointer(dst) {
		return true
	}
	if is_type_pointer(src) && is_type_multi_pointer(dst) {
		return true
	}

	// uintptr <-> pointer
	if is_type_uintptr(src) && is_type_pointer(dst) {
		return true
	}
	if is_type_pointer(src) && is_type_uintptr(dst) {
		return true
	}
	if is_type_uintptr(src) && is_type_multi_pointer(dst) {
		return true
	}
	if is_type_multi_pointer(src) && is_type_uintptr(dst) {
		return true
	}

	// []byte/[]u8 <-> string (not cstring)
	if is_type_u8_slice(src) && (is_type_string(dst) && !is_type_cstring(dst)) {
		return true
	}

	// []u16 <-> string16 (not cstring16)
	if is_type_u16_slice(src) &&
	   (is_type_string16(dst) && !is_type_cstring16(dst)) {
		return true
	}

	// cstring -> string
	if are_types_identical(src, t_cstring) &&
	   are_types_identical(dst, t_string) {
		if operand.mode != Addressing_Constant {
			add_package_dependency(c, "runtime", "cstring_to_string")
		}
		return true
	}
	// cstring16 -> string16
	if are_types_identical(src, t_cstring16) &&
	   are_types_identical(dst, t_string16) {
		if operand.mode != Addressing_Constant {
			add_package_dependency(c, "runtime", "cstring16_to_string16")
		}
		return true
	}

	// cstring -> ^u8
	if are_types_identical(src, t_cstring) && is_type_u8_ptr(dst) {
		return !is_constant
	}
	// cstring -> [^]u8
	if are_types_identical(src, t_cstring) && is_type_u8_multi_ptr(dst) {
		return !is_constant
	}
	// cstring -> rawptr
	if are_types_identical(src, t_cstring) && is_type_rawptr(dst) {
		return !is_constant
	}

	// ^u8 -> cstring
	if is_type_u8_ptr(src) && are_types_identical(dst, t_cstring) {
		return !is_constant
	}
	// [^]u8 -> cstring
	if is_type_u8_multi_ptr(src) && are_types_identical(dst, t_cstring) {
		return !is_constant
	}
	// rawptr -> cstring
	if is_type_rawptr(src) && are_types_identical(dst, t_cstring) {
		return !is_constant
	}

	// cstring -> ^u16
	if are_types_identical(src, t_cstring16) && is_type_u16_ptr(dst) {
		return !is_constant
	}
	// cstring -> [^]u16
	if are_types_identical(src, t_cstring16) && is_type_u16_multi_ptr(dst) {
		return !is_constant
	}
	// cstring16 -> rawptr
	if are_types_identical(src, t_cstring16) && is_type_rawptr(dst) {
		return !is_constant
	}

	// ^u16 -> cstring16
	if is_type_u16_ptr(src) && are_types_identical(dst, t_cstring16) {
		return !is_constant
	}
	// [^]u16 -> cstring
	if is_type_u16_multi_ptr(src) && are_types_identical(dst, t_cstring16) {
		return !is_constant
	}
	// rawptr -> cstring16
	if is_type_rawptr(src) && are_types_identical(dst, t_cstring16) {
		return !is_constant
	}

	// proc <-> proc
	if is_type_proc(src) && is_type_proc(dst) {
		if is_type_polymorphic(dst) {
			if (is_type_polymorphic(src) && operand.mode == Addressing_Variable) {
				return true
			}
			return false
		}
		// a polymorphic procedure has no value until it is specialized, which only assignment does
		return !is_type_polymorphic(src)
	}

	// proc -> rawptr
	if is_type_proc(src) && is_type_rawptr(dst) {
		return !is_type_polymorphic(src)
	}
	// rawptr -> proc
	if is_type_rawptr(src) && is_type_proc(dst) {
		return true
	}

	if is_type_array(dst) {
		elem := base_array_type(dst)
		if check_is_castable_to(c, operand, elem) {
			return true
		}
	}

	if is_type_simd_vector(src) && is_type_simd_vector(dst) {
		if src.SimdVector.count != dst.SimdVector.count {
			return false
		}
		elem_src := base_array_type(src)
		elem_dst := base_array_type(dst)
		x: Operand
		x.type = elem_src
		x.mode = Addressing_Value
		return check_is_castable_to(c, &x, elem_dst)
	}

	if is_type_simd_vector(dst) {
		elem := base_array_type(dst)
		if check_is_castable_to(c, operand, elem) {
			return true
		}
	}

	return false
}

check_cast_internal :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	type_: ^Type,
) -> bool {
	is_const_expr := x.mode == Addressing_Constant

	bt := base_type(type_)
	if is_const_expr && is_type_constant_type(bt) {
		elem := core_array_type(bt)

		if core_type(bt).kind == Type_Basic {
			return(
				check_representable_as_constant(c, x.value, type_, &x.value) ||
				(is_type_pointer(type_) && check_is_castable_to(c, x, type_)) \
			)
		} else if !are_types_identical(elem, bt) &&
		   elem.kind == Type_Basic &&
		   x.type.kind == Type_Basic {
			return(
				check_representable_as_constant(c, x.value, elem, &x.value) ||
				(is_type_pointer(elem) && check_is_castable_to(c, x, elem)) \
			)
		} else if check_is_castable_to(c, x, type_) {
			x.value = {}
			x.mode = Addressing_Value
			return true
		}
	} else if check_is_castable_to(c, x, type_) {
		if x.mode != Addressing_Constant {
			x.mode = Addressing_Value
		} else if is_type_slice(type_) && is_type_string(x.type) {
			x.mode = Addressing_Value
		} else if is_type_any(type_) {
			x.mode = Addressing_Value
		} else if is_type_union(type_) {
			if is_type_union_constantable(type_) {
				x.value = exact_value_variant(x.expr)
				return true
			}
			x.mode = Addressing_Value
		}
		if x.mode == Addressing_Value {
			x.value = {}
		}
		return true
	}
	return false

}

check_cast :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	type_: ^Type,
	forbid_identical: bool = false,
) {
	if !is_operand_value(x^) {
		begin_error_block()
		defer end_error_block()
		error(x.expr, "Only values can be casted")
		if is_type_typeid(type_) {
			expr_str := expr_to_string(x.expr)
			defer gb_string_free(expr_str)
			error_line("\tSuggestion: 'typeid_of(%s)'", strings.to_string(expr_str))
		}
		x.mode = .Addressing_Invalid
		return
	}

	is_const_expr := x.mode == .Addressing_Constant
	can_convert := check_cast_internal(c, x, type_)
	if !can_convert {
		expr_str := expr_to_string(x.expr, temporary_allocator())
		to_type := type_to_string(type_, temporary_allocator())
		from_type := type_to_string(x.type, temporary_allocator())
		defer gb_string_free(expr_str)
		defer gb_string_free(to_type)
		defer gb_string_free(from_type)
		x.mode = .Addressing_Invalid

		begin_error_block()
		defer end_error_block()
		error(
			x.expr,
			"Cannot cast '%s' as '%s' from '%s'",
			strings.to_string(expr_str),
			strings.to_string(to_type),
			strings.to_string(from_type),
		)
		if is_const_expr {
			val_str := exact_value_to_string(x.value)
			if is_type_float(x.type) && is_type_integer(type_) {
				error_line(
					"\t%s cannot be represented without truncation/rounding as the type '%s'\n",
					strings.to_string(val_str),
					strings.to_string(to_type),
				)

				// NOTE(bill): keep the mode and modify the type to minimize errors further on
				x.mode = .Addressing_Constant
				x.type = type_
			} else {
				error_line(
					"\t'%s' cannot be represented as the type '%s'\n",
					strings.to_string(val_str),
					strings.to_string(to_type),
				)
				if is_type_numeric(type_) {
					// NOTE(bill): keep the mode and modify the type to minimize errors further on
					x.mode = .Addressing_Constant
					x.type = type_
				}
			}
			gb_string_free(val_str)
		}
		check_cast_error_suggestion(c, x, type_)
		return
	}

	if is_type_untyped(x.type) {
		final_type := type_
		if is_const_expr && !is_type_constant_type(type_) {
			elem_type := core_broadcastable_elem_type(type_)
			if is_type_union(elem_type) {
				convert_to_typed(c, x, elem_type)
			}
			final_type = default_type(x.type)
		}
		update_untyped_expr_type(c, x.expr, final_type, true)
	} else {
		src := core_type(x.type)
		dst := core_type(type_)
		if src != dst {
			REQUIRE :: true
			if is_type_integer_128bit(src) && is_type_float(dst) {
				add_package_dependency(c, "runtime", "floattidf_unsigned", REQUIRE)
				add_package_dependency(c, "runtime", "floattidf", REQUIRE)
			} else if is_type_integer_128bit(dst) && is_type_float(src) {
				add_package_dependency(c, "runtime", "fixunsdfti", REQUIRE)
				add_package_dependency(c, "runtime", "fixdfti", REQUIRE)
			} else if src == t_f16 && is_type_float(dst) {
				add_package_dependency(c, "runtime", "gnu_h2f_ieee", REQUIRE)
				add_package_dependency(c, "runtime", "extendhfsf2", REQUIRE)
			} else if is_type_float(dst) && dst == t_f16 {
				add_package_dependency(c, "runtime", "truncsfhf2", REQUIRE)
				add_package_dependency(c, "runtime", "truncdfhf2", REQUIRE)
				add_package_dependency(c, "runtime", "gnu_f2h_ieee", REQUIRE)
			}
		}
		// If we check polymorphic procedures, we risk erring on
		// identical casts that cannot be foreseen or otherwise
		// forbidden, so just skip them.
		if forbid_identical &&
		   check_vet_flags(c) & VetFlag_Cast != 0 &&
		   (c.curr_proc_sig == nil ||
				   !is_type_polymorphic_or_specialized_proc(c.curr_proc_sig)) {
			src_exact := x.type
			dst_exact := type_
			if src_exact != nil &&
			   dst_exact != nil &&
			   are_types_identical(src_exact, dst_exact) {
				oper_str := expr_to_string(x.expr)
				to_type := type_to_string(dst_exact)
				error(
					x.expr,
					"Unneeded cast of '%s' to identical type '%s'",
					strings.to_string(oper_str),
					strings.to_string(to_type),
				)
				gb_string_free(oper_str)
				gb_string_free(to_type)
			}
		}
	}

	if is_const_expr {
		src := core_type(x.type)
		dst := core_type(type_)
		if is_type_string(src) && is_type_string(dst) {
			dst_utf16 := is_type_string16(dst) || is_type_cstring16(dst)
			// NOTE: keyed off the value's encoding rather than the source type; it may have been re-expressed
			// when it was checked against the target type
			if dst_utf16 && x.value.kind == .ExactValue_String {
				x.value = exact_value_string16(
					string_to_string16(permanent_allocator(), x.value.value_string),
				)
			}
			if !dst_utf16 && x.value.kind == .ExactValue_String16 {
				x.value = exact_value_string(
					string16_to_string(permanent_allocator(), x.value.value_string16),
				)
			}
		}
	}

	// In this case, the cast involves array programming
	// so the operand needs to be a computed value
	if !is_type_array_like(x.type) &&
	   is_type_array_like(type_) &&
	   !is_type_soa_of_array(x.type, type_) {
		x.mode = .Addressing_Value
	}
	x.type = type_
}

check_transmute :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	o: ^Operand,
	t: ^Type,
	forbid_identical: bool = false,
) -> bool {
	if !is_operand_value(o^) {
		error(o.expr, "'transmute' can only be applied to values")
		o.mode = .Addressing_Invalid
		return false
	}
	src := o^
	src_t := o.type
	dst_t := t
	src_bt := base_type(src_t)
	dst_bt := base_type(dst_t)
	if is_type_untyped(src_t) {
		expr_str := expr_to_string(o.expr)
		error(
			o.expr,
			"Cannot transmute untyped expression: '%s'",
			strings.to_string(expr_str),
		)
		gb_string_free(expr_str)
		o.mode = .Addressing_Invalid
		o.expr = node
		return false
	}
	if dst_bt == nil || dst_bt == t_invalid {
		assert(sync.atomic_load(&global_error_collector.count) != 0)
		o.mode = .Addressing_Invalid
		o.expr = node
		return false
	}
	if src_bt == nil || src_bt == t_invalid {
		// NOTE(bill): this should be an error
		assert(sync.atomic_load(&global_error_collector.count) != 0)
		o.mode = .Addressing_Value
		o.expr = node
		o.type = dst_t
		return true
	}
	if is_type_proc(src_bt) && is_type_polymorphic(src_bt) {
		expr_str := expr_to_string(o.expr)
		type_str := type_to_string(src_t)
		error(
			o.expr,
			"Cannot transmute the non-specialized polymorphic procedure '%s' of type '%s'",
			strings.to_string(expr_str),
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		gb_string_free(expr_str)
		o.mode = .Addressing_Invalid
		o.expr = node
		return false
	}
	srcz := type_size_of(src_t)
	dstz := type_size_of(dst_t)
	if srcz != dstz {
		expr_str := expr_to_string(o.expr)
		type_str := type_to_string(dst_t)
		error(
			o.expr,
			"Cannot transmute '%s' to '%s', %d vs %d bytes",
			strings.to_string(expr_str),
			strings.to_string(type_str),
			srcz,
			dstz,
		)
		gb_string_free(type_str)
		gb_string_free(expr_str)
		o.mode = .Addressing_Invalid
		o.expr = node
		return false
	}
	o.expr = node
	o.type = dst_t
	if o.mode == .Addressing_Constant {
		if are_types_identical(src_bt, dst_bt) {
			return true
		}
		if (is_type_integer(src_t) && is_type_integer(dst_t)) ||
		   (is_type_integer(src_t) && is_type_bit_set(dst_t)) {
			if types_have_same_internal_endian(src_t, dst_t) {
				src_v := exact_value_to_integer(o.value)
				assert(
					src_v.kind == .ExactValue_Integer ||
					src_v.kind == .ExactValue_Invalid,
				)
				v := big_int_make(&src_v.value_integer)
				smax: BigInt
				umax: BigInt
				big_int_from_u64(&smax, 0)
				big_int_not(&smax, &smax, i32(srcz * 8 - 1), false)
				big_int_from_u64(&umax, 1)
				sz_in_bits := big_int_make_i64(srcz * 8)
				big_int_shl_eq(&umax, &sz_in_bits)
				if is_type_unsigned(src_t) && !is_type_unsigned(dst_t) {
					if big_int_cmp(&v, &smax) > 0 {
						big_int_sub_eq(&v, &umax)
					}
				} else if !is_type_unsigned(src_t) && is_type_unsigned(dst_t) {
					if big_int_is_neg(&v) {
						big_int_add_eq(&v, &umax)
					}
				}
				o.value.kind = .ExactValue_Integer
				o.value.value_integer = v
				return true
			}
		}
	} else {
		// If we check polymorphic procedures, we risk erring on
		// identical casts that cannot be foreseen or otherwise
		// forbidden, so just skip them.
		if forbid_identical &&
		   check_vet_flags(c) & VetFlag_Cast != 0 &&
		   (c.curr_proc_sig == nil ||
				   !is_type_polymorphic_or_specialized_proc(c.curr_proc_sig)) &&
		   check_is_castable_to(c, &src, dst_t) {
			if are_types_identical(src_t, dst_t) {
				oper_str := expr_to_string(o.expr)
				to_type := type_to_string(dst_t)
				error(
					o.expr,
					"Unneeded transmute of '%s' to identical type '%s'",
					strings.to_string(oper_str),
					strings.to_string(to_type),
				)
				gb_string_free(oper_str)
				gb_string_free(to_type)
			} else if is_type_internally_pointer_like(src_t) &&
			   is_type_internally_pointer_like(dst_t) {
				error(
					o.expr,
					"Use of 'transmute' where 'cast' would be preferred since the types are pointer-like",
				)
			} else if are_types_identical(src_bt, dst_bt) {
				oper_str := expr_to_string(o.expr)
				to_type := type_to_string(dst_t)
				error(
					o.expr,
					"Unneeded transmute of '%s' to identical type '%s'",
					strings.to_string(oper_str),
					strings.to_string(to_type),
				)
				gb_string_free(oper_str)
				gb_string_free(to_type)
			} else if is_type_integer(src_t) &&
			   is_type_integer(dst_t) &&
			   types_have_same_internal_endian(src_t, dst_t) &&
			   type_endian_kind_of(src_t) == type_endian_kind_of(dst_t) {
				oper_type := type_to_string(src_t)
				to_type := type_to_string(dst_t)
				error(
					o.expr,
					"Use of 'transmute' where 'cast' would be preferred since both are integers of the same endianness, from '%s' to '%s'",
					strings.to_string(oper_type),
					strings.to_string(to_type),
				)
				gb_string_free(to_type)
				gb_string_free(oper_type)
			}
		}
	}
	o.mode = .Addressing_Value
	o.value = {}
	return true
}

check_binary_array_expr :: proc(
	c: ^CheckerContext,
	op: Token,
	x: ^Operand,
	y: ^Operand,
) -> bool {
	if is_type_array_like(x.type) || is_type_array_like(y.type) {
		if op.kind == .Token_CmpAnd || op.kind == .Token_CmpOr {
			error(
				op,
				"Array programming is not allowed with the operator '%s'",
				op.string,
			)
		}
	}
	if is_type_array(x.type) && !is_type_array(y.type) {
		if check_is_assignable_to(c, y, x.type) {
			if check_binary_op(c, x, op) {
				return true
			}
		}
	}
	if is_type_simd_vector(x.type) && !is_type_simd_vector(y.type) {
		if check_is_assignable_to(c, y, x.type) {
			if check_binary_op(c, x, op) {
				return true
			}
		}
	}
	return false
}

is_ise_expr :: proc(node: ^Ast) -> bool {
	node := unparen_expr(node)
	return node.kind == .Ast_ImplicitSelectorExpr
}

arg_is_deferrable_untyped_expr :: proc(node: ^Ast) -> bool {
	if node == nil {
		return false
	}
	node := unparen_expr(node)
	if node == nil {
		return false
	}
	#partial switch node.kind {
	case .Ast_CompoundLit:
		return node.CompoundLit.type == nil
	case .Ast_ImplicitSelectorExpr:
		return true
	case .Ast_UnaryExpr:
		expr := unparen_expr(node.UnaryExpr.expr)
		return(
			node.UnaryExpr.op.kind == .Token_And &&
			expr != nil &&
			expr.kind == .Ast_CompoundLit &&
			expr.CompoundLit.type == nil \
		)
	case .Ast_TernaryIfExpr:
		return(
			arg_is_deferrable_untyped_expr(node.TernaryIfExpr.x) &&
			arg_is_deferrable_untyped_expr(node.TernaryIfExpr.y) \
		)
	case .Ast_TernaryWhenExpr:
		return(
			arg_is_deferrable_untyped_expr(node.TernaryWhenExpr.x) &&
			arg_is_deferrable_untyped_expr(node.TernaryWhenExpr.y) \
		)
	}
	return false
}

first_non_deferrable_arg :: proc(args: []^Ast) -> int {
	for i in 0 ..< len(args) {
		if !arg_is_deferrable_untyped_expr(args[i]) {
			return i
		}
	}
	return 0
}

can_use_other_type_as_type_hint :: proc(
	use_lhs_as_type_hint: bool,
	other_type: ^Type,
) -> bool {
	if use_lhs_as_type_hint { 	// RHS in this case
		return(
			other_type != nil &&
			other_type != t_invalid &&
			is_type_typed(other_type) \
		)
	}
	return false
}

check_matrix_type_hint :: proc(matrix_: ^Type, type_hint: ^Type) -> ^Type {
	xt := base_type(matrix_)
	if type_hint != nil {
		th := base_type(type_hint)
		if are_types_identical(th, xt) {
			return type_hint
		} else if xt.kind == .Type_Matrix && th.kind == .Type_Matrix {
			if !are_types_identical(xt.Matrix.elem, th.Matrix.elem) {
				// ignore
			} else if xt.Matrix.row_count == th.Matrix.row_count &&
			   xt.Matrix.column_count == th.Matrix.column_count &&
			   xt.Matrix.is_row_major == th.Matrix.is_row_major {
				return type_hint
			}
		} else if xt.kind == .Type_Matrix && th.kind == .Type_Array {
			if !are_types_identical(xt.Matrix.elem, th.Array.elem) {
				// ignore
			} else if xt.Matrix.row_count == 1 &&
			   xt.Matrix.column_count == th.Array.count {
				return type_hint
			} else if xt.Matrix.column_count == 1 &&
			   xt.Matrix.row_count == th.Array.count {
				return type_hint
			}
		}
	}
	return matrix_
}

check_binary_matrix :: proc(
	c: ^CheckerContext,
	op: ^Token,
	x: ^Operand,
	y: ^Operand,
	type_hint: ^Type,
	use_lhs_as_type_hint: bool,
) {
	if !check_binary_op(c, x, op^) {
		x.mode = Addressing_Invalid
		return
	}

	xt := base_type(x.type)
	yt := base_type(y.type)

	matrix_error: {
		matrix_success: {
			if is_type_matrix(x.type) {
				assert(xt.kind == Type_Matrix)
				if op.kind == Token_Mul {
					if yt.kind == Type_Matrix {
						if !are_types_identical(xt.Matrix.elem, yt.Matrix.elem) {
							break matrix_error
						}

						if xt.Matrix.column_count != yt.Matrix.row_count {
							break matrix_error
						}

						if xt.Matrix.is_row_major != yt.Matrix.is_row_major {
							break matrix_error
						}

						x.mode = Addressing_Value
						if are_types_identical(xt, yt) {
							if are_types_identical(x.type, y.type) {
								return
							}
							if !is_type_named(x.type) && is_type_named(y.type) {
								// prefer the named type
								x.type = y.type
							}
						} else {
							// the result takes its rows from one operand and its columns from the other,
							// so it can be larger than either. Each dimension is at least
							// MATRIX_ELEMENT_COUNT_MIN, so testing them first keeps the product in range.
							row_count := xt.Matrix.row_count
							column_count := yt.Matrix.column_count
							if row_count > MATRIX_ELEMENT_COUNT_MAX ||
							   column_count > MATRIX_ELEMENT_COUNT_MAX ||
							   row_count * column_count > MATRIX_ELEMENT_COUNT_MAX {
								error(
									x.expr,
									"Matrix multiplication result exceeds the maximum matrix element count, got %d, expected a maximum of %d",
									row_count * column_count,
									MATRIX_ELEMENT_COUNT_MAX,
								)
								x.mode = Addressing_Invalid
								x.type = t_invalid
								return
							}

							is_row_major := xt.Matrix.is_row_major && yt.Matrix.is_row_major
							x.type = alloc_type_matrix(
								xt.Matrix.elem,
								row_count,
								column_count,
								nil,
								nil,
								is_row_major,
							)
						}
						break matrix_success
					} else if yt.kind == Type_Array {
						if !are_types_identical(xt.Matrix.elem, yt.Array.elem) {
							break matrix_error
						}

						if xt.Matrix.column_count != yt.Array.count {
							break matrix_error
						}

						// Treat arrays as column vectors
						x.mode = Addressing_Value
						if xt.Matrix.row_count == yt.Array.count {
							x.type = y.type
						} else {
							x.type = alloc_type_matrix(
								xt.Matrix.elem,
								xt.Matrix.row_count,
								1,
								nil,
								nil,
								xt.Matrix.is_row_major,
							)
						}
						break matrix_success
					}
				}
				if !are_types_identical(xt, yt) {
					break matrix_error
				}
				x.mode = Addressing_Value
				x.type = xt
				break matrix_success
			} else {
				assert(!is_type_matrix(xt))
				assert(is_type_matrix(yt))

				if op.kind == Token_Mul {
					// NOTE(bill): no need to handle the matrix case here since it should be handled above
					if xt.kind == Type_Array {
						if !are_types_identical(yt.Matrix.elem, xt.Array.elem) {
							break matrix_error
						}

						if xt.Array.count != yt.Matrix.row_count {
							break matrix_error
						}

						// Treat arrays as row vectors
						x.mode = Addressing_Value
						if yt.Matrix.column_count == xt.Array.count {
							x.type = x.type
						} else {
							x.type = alloc_type_matrix(
								yt.Matrix.elem,
								1,
								yt.Matrix.column_count,
								nil,
								nil,
								yt.Matrix.is_row_major,
							)
						}
						break matrix_success
					} else if are_types_identical(yt.Matrix.elem, xt) {
						x.type = check_matrix_type_hint(y.type, type_hint)
						return
					}
				}
				if !are_types_identical(xt, yt) {
					break matrix_error
				}
				x.mode = Addressing_Value
				x.type = xt
				break matrix_success
			}
		}

		x.type = check_matrix_type_hint(x.type, type_hint)
		return
	}

	xts := type_to_string(x.type)
	yts := type_to_string(y.type)
	expr_str := expr_to_string(x.expr)
	error(
		op^,
		"Mismatched types in binary matrix expression '%s' for operator '%s' : '%s' vs '%s'",
		strings.to_string(expr_str),
		op.string,
		strings.to_string(xts),
		strings.to_string(yts),
	)
	gb_string_free(expr_str)
	gb_string_free(yts)
	gb_string_free(xts)
	x.type = t_invalid
	x.mode = Addressing_Invalid
	return
}

check_binary_expr_dependency :: proc(
	c: ^CheckerContext,
	op: Token,
	bt: ^Type,
	REQUIRE: bool,
) {
	if op.kind == Token_Mod ||
	   op.kind == Token_ModEq ||
	   op.kind == Token_ModMod ||
	   op.kind == Token_ModModEq {
		if bt.kind == Type_Basic {
			#partial switch bt.Basic.kind {
			case Basic_u128:
				add_package_dependency(c, "runtime", "umodti3", REQUIRE)
			case Basic_i128:
				add_package_dependency(c, "runtime", "modti3", REQUIRE)
			}
		}
	} else if op.kind == Token_Quo || op.kind == Token_QuoEq {
		if bt.kind == Type_Basic {
			#partial switch bt.Basic.kind {
			case Basic_complex32:
				add_package_dependency(c, "runtime", "quo_complex32")
			case Basic_complex64:
				add_package_dependency(c, "runtime", "quo_complex64")
			case Basic_complex128:
				add_package_dependency(c, "runtime", "quo_complex128")
			case Basic_quaternion64:
				add_package_dependency(c, "runtime", "quo_quaternion64")
			case Basic_quaternion128:
				add_package_dependency(c, "runtime", "quo_quaternion128")
			case Basic_quaternion256:
				add_package_dependency(c, "runtime", "quo_quaternion256")

			case Basic_u128:
				add_package_dependency(c, "runtime", "udivti3", REQUIRE)
			case Basic_i128:
				add_package_dependency(c, "runtime", "divti3", REQUIRE)
			}
		}
	} else if op.kind == Token_Mul || op.kind == Token_MulEq {
		if bt.kind == Type_Basic {
			#partial switch bt.Basic.kind {
			case Basic_quaternion64:
				add_package_dependency(c, "runtime", "mul_quaternion64")
			case Basic_quaternion128:
				add_package_dependency(c, "runtime", "mul_quaternion128")
			case Basic_quaternion256:
				add_package_dependency(c, "runtime", "mul_quaternion256")

			case Basic_u128, Basic_i128:
				if is_arch_wasm() {
					add_package_dependency(c, "runtime", "__multi3", REQUIRE)
				}
			}
		}
	} else if op.kind == Token_Shl || op.kind == Token_ShlEq {
		if bt.kind == Type_Basic {
			#partial switch bt.Basic.kind {
			case Basic_u128, Basic_i128:
				if is_arch_wasm() {
					add_package_dependency(c, "runtime", "__ashlti3", REQUIRE)
				}
			}
		}
	} else if op.kind == Token_Shr || op.kind == Token_ShrEq {
		if bt.kind == Type_Basic && is_arch_wasm() {
			#partial switch bt.Basic.kind {
			case Basic_u128:
				add_package_dependency(c, "runtime", "__lshrti3", REQUIRE)
			case Basic_i128:
				add_package_dependency(c, "runtime", "__ashrti3", REQUIRE)
			}
		}
	}
}

check_binary_expr :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
	use_lhs_as_type_hint: bool = false,
) {
	assert(node.kind == Ast_BinaryExpr)
	y_: Operand
	y := &y_

	be := &node.BinaryExpr
	if node.kind != Ast_BinaryExpr {
		fmt.assertf(
			node.kind == Ast_BinaryExpr,
			"expected '%s' got '%s'",
			ast_strings[Ast_BinaryExpr],
			ast_strings[node.kind],
		)
	}

	defer {
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&be.left.viral_state_flags),
		)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&be.right.viral_state_flags),
		)
	}

	op := be.op
	#partial switch op.kind {
	case Token_CmpEq, Token_NotEq:
		// NOTE(bill): Allow comparisons between types
		if arg_is_deferrable_untyped_expr(be.left) &&
		   !arg_is_deferrable_untyped_expr(be.right) {
			check_expr_or_type(
				c,
				y,
				be.right,
				nil,
				/* ignore type hint */
			)
			check_expr_or_type(c, x, be.left, y.type)
		} else {
			check_expr_or_type(
				c,
				x,
				be.left,
				nil,
				/* ignore type hint */
			)
			check_expr_or_type(c, y, be.right, x.type)
		}
		xt := x.mode == Addressing_Type
		yt := y.mode == Addressing_Type
		// If only one is a type, this is an error
		if xt != yt {
			assert(xt != yt)
			if xt {
				if !is_type_typeid(y.type) {
					error_operand_not_expression(x)
				}
			}
			if yt {
				if !is_type_typeid(x.type) {
					error_operand_not_expression(y)
				}
			}
		}
	case Token_in, Token_not_in:
		// IMPORTANT NOTE(bill): This uses right-left evaluation in type checking only no in
		check_expr(c, y, be.right)
		rhs_type := type_deref(y.type)
		if rhs_type == nil {
			error(
				y.expr,
				"Cannot use '%s' on an expression with no value",
				op.string,
			)
			x.mode = Addressing_Invalid
			x.expr = node
			return
		}
		if is_type_bit_set(rhs_type) {
			elem := base_type(rhs_type).BitSet.elem
			type_hint := elem
			left := unparen_expr(be.left)
			if left != nil && left.kind == Ast_CompoundLit {
				type_hint = rhs_type
			}
			check_expr_with_type_hint(c, x, left, type_hint)
		} else if is_type_map(rhs_type) {
			key := base_type(rhs_type).Map.key
			check_expr_with_type_hint(c, x, be.left, key)
		} else {
			check_expr(c, x, be.left)
		}
		if x.mode == Addressing_Invalid {
			return
		}
		if y.mode == Addressing_Invalid {
			x.mode = Addressing_Invalid
			x.expr = y.expr
			return
		}
		if is_type_map(rhs_type) {
			yt := base_type(rhs_type)
			if op.kind == Token_in {
				check_assignment(c, x, yt.Map.key, "map 'in'")
			} else {
				check_assignment(c, x, yt.Map.key, "map 'not_in'")
			}
			add_map_get_dependencies(c)
		} else if is_type_bit_set(rhs_type) {
			yt := base_type(rhs_type)
			if op.kind == Token_in {
				check_assignment(c, x, yt.BitSet.elem, "bit_set 'in'")
			} else {
				check_assignment(c, x, yt.BitSet.elem, "bit_set 'not_in'")
			}
			if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
				k := exact_value_to_integer(x.value)
				v := exact_value_to_integer(y.value)
				assert(k.kind == ExactValue_Integer)
				assert(v.kind == ExactValue_Integer)
				key := big_int_to_i64(&k.value_integer)
				lower := yt.BitSet.lower
				upper := yt.BitSet.upper
				if lower <= key && key <= upper {
					idx := big_int_make_i64(key - lower)
					bit := big_int_make_i64(1)
					big_int_shl_eq(&bit, &idx)
					mask: BigInt
					big_int_and(&mask, &bit, &v.value_integer)
					x.mode = Addressing_Constant
					x.type = t_untyped_bool
					if op.kind == Token_in {
						x.value = exact_value_bool(!big_int_is_zero(&mask))
					} else {
						x.value = exact_value_bool(big_int_is_zero(&mask))
					}
					x.expr = node
					return
				} else {
					error(
						x.expr,
						"key '%d' out of range of bit set, %d..%d",
						key,
						lower,
						upper,
					)
					x.mode = Addressing_Invalid
				}
			}
		} else {
			t := type_to_string(y.type)
			error(
				x.expr,
				"expected either a map or bitset for 'in', got %s",
				strings.to_string(t),
			)
			gb_string_free(t)
			x.expr = node
			x.mode = Addressing_Invalid
			return
		}
		if x.mode != Addressing_Invalid {
			x.mode = Addressing_Value
			x.type = t_untyped_bool
		}
		x.expr = node
		return
	case:
		right_first := is_ise_expr(be.left)
		if type_hint == nil || token_is_comparison(op.kind) {
			// NOTE(bill): '{...}' keeps an outer type hint, e.g. `v: [2]f32 = {1, 2} * scalar`
			right_first =
				arg_is_deferrable_untyped_expr(be.left) &&
				!arg_is_deferrable_untyped_expr(be.right)
		}
		if right_first {
			check_expr_or_type(
				c,
				y,
				be.right,
				token_is_comparison(op.kind) ? nil : type_hint,
			)
			if can_use_other_type_as_type_hint(use_lhs_as_type_hint, y.type) { 	// RHS in this case
				check_expr_or_type(c, x, be.left, y.type)
			} else {
				check_expr_with_type_hint(c, x, be.left, type_hint)
			}
		} else {
			check_expr_with_type_hint(c, x, be.left, type_hint)
			if can_use_other_type_as_type_hint(use_lhs_as_type_hint, x.type) {
				check_expr_with_type_hint(c, y, be.right, x.type)
			} else {
				check_expr_with_type_hint(
					c,
					y,
					be.right,
					token_is_comparison(op.kind) ? nil : type_hint,
				)
			}
		}
	}
	if x.mode == Addressing_Invalid {
		return
	}
	if y.mode == Addressing_Invalid {
		x.mode = Addressing_Invalid
		x.expr = y.expr
		return
	}
	if x.mode == Addressing_Builtin {
		x.mode = Addressing_Invalid
		error(x.expr, "built-in expression in binary expression")
		return
	}
	if y.mode == Addressing_Builtin {
		x.mode = Addressing_Invalid
		error(y.expr, "built-in expression in binary expression")
		return
	}
	if x.mode == Addressing_ProcGroup {
		x.mode = Addressing_Invalid
		if x.proc_group != nil {
			error(
				x.expr,
				"procedure group '%s' used in binary expression",
				x.proc_group.token.string,
			)
		} else {
			error(x.expr, "procedure group used in binary expression")
		}
		return
	}
	if y.mode == Addressing_ProcGroup {
		x.mode = Addressing_Invalid
		if x.proc_group != nil {
			error(
				y.expr,
				"procedure group '%s' used in binary expression",
				y.proc_group.token.string,
			)
		} else {
			error(y.expr, "procedure group used in binary expression")
		}
		return
	}
	REQUIRE := true
	btx := base_type(x.type)
	bty := base_type(y.type)
	check_binary_expr_dependency(c, op, btx, REQUIRE)
	check_binary_expr_dependency(c, op, bty, REQUIRE)
	if token_is_shift(op.kind) {
		check_shift(c, x, y, node, type_hint)
		return
	}
	#partial switch op.kind {
	case Token_Quo,
	     Token_Mod,
	     Token_ModMod,
	     Token_QuoEq,
	     Token_ModEq,
	     Token_ModModEq:
		if is_type_integer(y.type) &&
		   !is_type_untyped(y.type) &&
		   is_type_float(x.type) &&
		   is_type_untyped(x.type) {
			suggestion := "\tSuggestion: Try explicitly casting the constant value for clarity"
			t := type_to_string(y.type)
			if x.value.kind != ExactValue_Invalid {
				s := exact_value_to_string(x.value)
				warning(
					node,
					"Dividing an untyped float '%s' by '%s' will perform integer division\n%s",
					strings.to_string(s),
					strings.to_string(t),
					suggestion,
				)
				gb_string_free(s)
			} else {
				warning(
					node,
					"Dividing an untyped float by '%s' will perform integer division\n%s",
					strings.to_string(t),
					suggestion,
				)
			}
			gb_string_free(t)
		}
	}

	convert_to_typed(c, x, y.type)
	if x.mode == Addressing_Invalid {
		return
	}
	convert_to_typed(c, y, x.type)
	if y.mode == Addressing_Invalid {
		x.mode = Addressing_Invalid
		return
	}

	if token_is_comparison(op.kind) {
		check_comparison(c, node, x, y, op.kind)
		return
	}
	if check_binary_array_expr(c, op, x, y) {
		x.mode = Addressing_Value
		x.type = x.type
		return
	}
	if check_binary_array_expr(c, op, y, x) {
		x.mode = Addressing_Value
		x.type = y.type
		return
	}
	if is_type_matrix(x.type) || is_type_matrix(y.type) {
		check_binary_matrix(c, &op, x, y, type_hint, use_lhs_as_type_hint)
		x.expr = node
		return
	}
	if (op.kind == Token_CmpAnd || op.kind == Token_CmpOr) &&
	   is_type_boolean(x.type) &&
	   is_type_boolean(y.type) {
		// NOTE(bill, 2022-06-26)
		// Allow any boolean types within `&&` and `||`
		// This is an exception to all other binary expressions since the result
		// of a comparison will always be an untyped boolean, and allowing
		// any boolean between these two simplifies a lot of expressions
	} else if !are_types_identical(x.type, y.type) {
		if x.type != t_invalid && y.type != t_invalid {
			xt := type_to_string(x.type)
			yt := type_to_string(y.type)
			expr_str := expr_to_string(node)
			error(
				op,
				"Mismatched types in binary expression '%s' : '%s' vs '%s'",
				strings.to_string(expr_str),
				strings.to_string(xt),
				strings.to_string(yt),
			)
			gb_string_free(expr_str)
			gb_string_free(yt)
			gb_string_free(xt)
		}
		x.mode = Addressing_Invalid
		return
	}
	if !check_binary_op(c, x, op) {
		x.mode = Addressing_Invalid
		return
	}

	#partial switch op.kind {
	case Token_Quo,
	     Token_Mod,
	     Token_ModMod,
	     Token_QuoEq,
	     Token_ModEq,
	     Token_ModModEq:
		if (x.mode == Addressing_Constant || is_type_integer(x.type)) &&
		   y.mode == Addressing_Constant {
			fail := false
			#partial switch y.value.kind {
			case ExactValue_Integer:
				if big_int_is_zero(&y.value.value_integer) {
					fail = true
				}
			case ExactValue_Float:
				if y.value.value_float == 0.0 {
					fail = true
				}
			case ExactValue_Rational:
				if big_int_is_zero(&y.value.value_rational.a) {
					fail = true
				}
			}
			if fail {
				if is_type_integer(x.type) ||
				   (x.mode == Addressing_Constant &&
						   x.value.kind == ExactValue_Integer) {
					if check_for_integer_division_by_zero(c, node) !=
					   IntegerDivisionByZero_Trap {
						// Okay
						break
					}
				}
				#partial switch op.kind {
				case Token_Mod, Token_ModMod, Token_ModEq, Token_ModModEq:
					error(
						y.expr,
						"Division by zero through '%s' not allowed",
						token_strings[op.kind],
					)
				case Token_Quo, Token_QuoEq:
					error(y.expr, "Division by zero not allowed")
				}
				x.mode = Addressing_Invalid
				return
			}
		}
	case Token_CmpAnd, Token_CmpOr:
		if (sync.atomic_load(&be.left.viral_state_flags) &
			   ViralStateFlag_ContainsDeferredProcedure) !=
		   0 {
			error(
				be.left,
				"Procedure calls that have an associated deferred procedure are not allowed within logical binary expressions",
			)
		}
		if (sync.atomic_load(&be.right.viral_state_flags) &
			   ViralStateFlag_ContainsDeferredProcedure) !=
		   0 {
			error(
				be.right,
				"Procedure calls that have an associated deferred procedure are not allowed within logical binary expressions",
			)
		}
	}

	if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
		a := x.value
		b := y.value
		if !is_type_constant_type(x.type) {
			x.mode = Addressing_Value
			return
		}
		if op.kind == Token_Quo && is_type_integer(x.type) {
			op.kind = Token_QuoEq // NOTE(bill): Hack to get division of integers
		}
		if is_type_bit_set(x.type) {
			#partial switch op.kind {
			case Token_Add:
				op.kind = Token_Or
			case Token_Sub:
				op.kind = Token_AndNot
			}
		}
		match_exact_values(&a, &b)

		zero_behaviour := check_for_integer_division_by_zero(c, node)
		if zero_behaviour != IntegerDivisionByZero_Trap &&
		   b.kind == ExactValue_Integer &&
		   big_int_is_zero(&b.value_integer) &&
		   (op.kind == Token_QuoEq ||
				   op.kind == Token_Mod ||
				   op.kind == Token_ModMod) {
			if op.kind == Token_QuoEq {
				#partial switch zero_behaviour {
				case IntegerDivisionByZero_Zero:
					// x/0 == 0
					x.value = b
				case IntegerDivisionByZero_Self:
					// x/0 == x
					x.value = a
				case IntegerDivisionByZero_AllBits:
					// x/0 == 0b111...111
					if is_type_untyped(x.type) {
						x.value = exact_value_i64(-1)
					} else {
						x.value = exact_unary_operator_value(
							Token_Xor,
							b,
							i32(8 * type_size_of(x.type)),
							is_type_unsigned(x.type),
						)
					}
				}
			} else {
				/*
					NOTE(bill): @integer division by zero rules

					truncated: r = a - b*trunc(a/b)
					floored:   r = a - b*floor(a/b)

					If and only if (⟺) a/0 == 0,        then (a%0 == a) or (a%%0 == a)
					If and only if (⟺) a/0 == a,        then (a%0 == 0) or (a%%0 == 0)
					If and only if (⟺) a/0 == 0b111..., then (a%0 == a) or (a%%0 == a)
				*/
				#partial switch zero_behaviour {
				case IntegerDivisionByZero_Zero, IntegerDivisionByZero_AllBits:
					// x%0 == x
					x.value = a
				case IntegerDivisionByZero_Self:
					// x%0 == 0
					x.value = b
				}
			}
		} else if is_type_array_like(x.type) {
			x.mode = Addressing_Value
			return
		} else {
			x.value = exact_binary_operator_value(op.kind, a, b)
		}
		if is_type_typed(x.type) {
			if node != nil {
				x.expr = node
			}
			check_is_expressible(c, x, x.type)
		}
		return
	} else if is_type_string(x.type) {
		error(node, "String concatenation is only allowed with constant strings")
		x.mode = Addressing_Invalid
		return
	}
	x.mode = Addressing_Value
}

make_operand_from_node :: proc(node: ^Ast) -> Operand {
	assert(node != nil)
	x: Operand
	x.expr = node
	x.mode = node.tav.mode
	x.type = node.tav.type
	x.value = AstTypeAndValue_value(&node.tav)^
	return x
}

update_untyped_expr_type :: proc(
	c: ^CheckerContext,
	e: ^Ast,
	type_: ^Type,
	final: bool,
) {
	assert(e != nil)
	old := check_get_expr_info(c, e)
	if old == nil {
		if type_ != nil && type_ != t_invalid {
			if e.tav.type == nil || e.tav.type == t_invalid {
				add_type_and_value(
					c,
					e,
					e.tav.mode,
					type_ if type_ != nil else e.tav.type,
					AstTypeAndValue_value(&e.tav)^,
				)
				if e.kind == Ast_TernaryIfExpr {
					update_untyped_expr_type(c, e.TernaryIfExpr.x, type_, final)
					update_untyped_expr_type(c, e.TernaryIfExpr.y, type_, final)
				}
			}
		}
		return
	}

	#partial switch e.kind {
	case Ast_UnaryExpr:
		ue := &e.UnaryExpr
		if old.value.kind != ExactValue_Invalid {
			// NOTE(bill): if 'e' is constant, the operands will be constant too.
			// They don't need to be updated as they will be updated later and
			// checked at the end of general checking stage.
			break
		}
		update_untyped_expr_type(c, ue.expr, type_, final)
	case Ast_BinaryExpr:
		be := &e.BinaryExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		if token_is_comparison(be.op.kind) {
			// NOTE(bill): Do nothing as the types are fine
		} else if token_is_shift(be.op.kind) {
			update_untyped_expr_type(c, be.left, type_, final)
		} else {
			update_untyped_expr_type(c, be.left, type_, final)
			update_untyped_expr_type(c, be.right, type_, final)
		}
	case Ast_TernaryIfExpr:
		te := &e.TernaryIfExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		// NOTE(bill): This is a bit of a hack to get around the edge cases of ternary if expressions
		// having an untyped value
		x := make_operand_from_node(te.x)
		y := make_operand_from_node(te.y)
		if x.mode != Addressing_Constant || check_is_expressible(c, &x, type_) {
			update_untyped_expr_type(c, te.x, type_, final)
		}
		if y.mode != Addressing_Constant || check_is_expressible(c, &y, type_) {
			update_untyped_expr_type(c, te.y, type_, final)
		}
	case Ast_TernaryWhenExpr:
		te := &e.TernaryWhenExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		update_untyped_expr_type(c, te.x, type_, final)
		update_untyped_expr_type(c, te.y, type_, final)
	case Ast_OrReturnExpr:
		ore := &e.OrReturnExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		update_untyped_expr_type(c, ore.expr, type_, final)
	case Ast_OrBranchExpr:
		obe := &e.OrBranchExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		update_untyped_expr_type(c, obe.expr, type_, final)
	case Ast_OrElseExpr:
		oee := &e.OrElseExpr
		if old.value.kind != ExactValue_Invalid {
			// See above note in UnaryExpr case
			break
		}
		update_untyped_expr_type(c, oee.x, type_, final)
		update_untyped_expr_type(c, oee.y, type_, final)
	case Ast_ParenExpr:
		pe := &e.ParenExpr
		update_untyped_expr_type(c, pe.expr, type_, final)
	}

	if !final && is_type_untyped(type_) {
		old.type = base_type(type_)
		return
	}

	// We need to remove it and then give it a new one
	check_remove_expr_info(c, e)
	if old.is_lhs && !is_type_integer(type_) {
		expr_str := expr_to_string(e)
		type_str := type_to_string(type_)
		error(
			e,
			"Shifted operand %s must be an integer, got %s",
			strings.to_string(expr_str),
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		gb_string_free(expr_str)
		return
	}
	add_type_and_value(c, e, old.mode, type_, old.value)
}

update_untyped_expr_value :: proc(
	c: ^CheckerContext,
	e: ^Ast,
	value: ExactValue,
) {
	assert(e != nil)
	found := check_get_expr_info(c, e)
	if found != nil {
		found.value = value
	}
}

convert_untyped_error :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	target_type: ^Type,
	ignore_error_block: bool = false,
) {
	expr_str := expr_to_string(operand.expr)
	type_str := type_to_string(target_type)
	from_type_str := type_to_string(operand.type)

	suggestion_buf: [64]u8
	extra_text := ""
	if suggestion := zero_value_suggestion(operand, target_type);
	   suggestion != nil {
		extra_text = fmt.bprintf(
			suggestion_buf[:63],
			" - Did you want '%s'?",
			string(suggestion),
		)
	}

	if !ignore_error_block {
		begin_error_block()
	}

	error(
		operand.expr,
		"Cannot convert untyped value '%s' to '%s' from '%s'%s",
		strings.to_string(expr_str),
		strings.to_string(type_str),
		strings.to_string(from_type_str),
		extra_text,
	)
	if operand.value.kind == ExactValue_String {
		key := operand.value.value_string
		if is_type_string(operand.type) && is_type_enum(target_type) {
			et := base_type(target_type)
			check_did_you_mean_type(key, et.Enum.fields[:], ".")
		}
	}

	gb_string_free(from_type_str)
	gb_string_free(type_str)
	gb_string_free(expr_str)
	operand.mode = Addressing_Invalid

	if !ignore_error_block {
		end_error_block()
	}
}

convert_exact_value_for_type :: proc(
	v: ExactValue,
	type_: ^Type,
) -> ExactValue {
	v := v
	t := core_type(type_)
	if is_type_boolean(t) {
		// v = exact_value_to_boolean(v);
	} else if is_type_float(t) {
		v = exact_value_to_float(v)
	} else if is_type_integer(t) {
		v = exact_value_to_integer(v)
	} else if is_type_pointer(t) {
		v = exact_value_to_integer(v)
	} else if is_type_complex(t) {
		v = exact_value_to_complex(v)
	} else if is_type_quaternion(t) {
		v = exact_value_to_quaternion(v)
	}
	return v
}

convert_to_typed :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	target_type: ^Type,
	no_final_update: bool = false,
) {
	target_type := target_type
	if target_type == nil ||
	   operand.mode == Addressing_Invalid ||
	   operand.mode == Addressing_Type ||
	   is_type_typed(operand.type) ||
	   target_type == t_invalid {
		return
	}

	if is_type_untyped(target_type) {
		assert(operand.type.kind == Type_Basic)
		assert(target_type.kind == Type_Basic)
		x_kind := operand.type.Basic.kind
		y_kind := target_type.Basic.kind
		if is_type_numeric(operand.type) && is_type_numeric(target_type) {
			if x_kind < y_kind {
				operand.type = target_type
				update_untyped_expr_type(c, operand.expr, target_type, false)
			}
		} else if x_kind != y_kind {
			convert_untyped_error(c, operand, target_type)
			return
		}
		return
	}

	t := base_type(target_type)
	if c.in_enum_type {
		t = core_type(target_type)
	}

	#partial switch t.kind {
	case Type_Basic:
		if operand.mode == Addressing_Constant {
			check_is_expressible(c, operand, target_type)
			if operand.mode == Addressing_Invalid {
				return
			}
			update_untyped_expr_value(c, operand.expr, operand.value)
		}

		#partial switch operand.type.Basic.kind {
		case Basic_UntypedBool:
			if !is_type_boolean(target_type) {
				convert_untyped_error(c, operand, target_type)
				return
			}
		case Basic_UntypedInteger,
		     Basic_UntypedFloat,
		     Basic_UntypedComplex,
		     Basic_UntypedQuaternion,
		     Basic_UntypedRune:
			if !is_type_numeric(target_type) {
				convert_untyped_error(c, operand, target_type)
				return
			}
		case Basic_UntypedNil:
			if is_type_any(target_type) {
				// target_type = t_untyped_nil;
			} else if is_type_cstring(target_type) {
				// target_type = t_untyped_nil;
			} else if is_type_cstring16(target_type) {
				// target_type = t_untyped_nil;
			} else if !type_has_nil(target_type) {
				convert_untyped_error(c, operand, target_type)
				return
			}
		}

		#partial switch operand.type.Basic.kind {
		case Basic_UntypedFloat:
			check_update_float_precision(&operand.value, t)
		}

	case Type_Array:
		elem := base_array_type(t)
		if check_is_assignable_to(c, operand, elem) {
			elem = core_broadcastable_elem_type(elem)
			operand.mode = Addressing_Value
			convert_to_typed(
				c,
				operand,
				elem,
				/*no_final_update*/
				true,
			)
			if is_type_union(elem) && !is_type_untyped_nil(operand.type) {
				target_type = operand.type
			}
		} else {
			valid := false
			if operand.value.kind == ExactValue_String {
				s := operand.value.value_string
				if is_type_u8_array(t) {
					if i64(len(s)) == t.Array.count {
						valid = true
					}
				} else if is_type_rune_array(t) {
					rune_count := gb_utf8_strnlen(s)
					if i64(rune_count) == t.Array.count {
						valid = true
					}
				} else if is_type_u16_array(t) {
					s := string_to_string16(heap_allocator(), operand.value.value_string)
					if s.text != nil {
						defer delete(s.text[:s.len + 1], heap_allocator())
						if i64(s.len) == t.Array.count {
							valid = true
						}
					} else if i64(s.len) == t.Array.count {
						valid = true
					}
				}
			} else if operand.value.kind == ExactValue_String16 {
				s := operand.value.value_string16
				if is_type_u16_array(t) {
					if i64(s.len) == t.Array.count {
						valid = true
					}
				}
			}
			if !valid {
				convert_untyped_error(c, operand, target_type)
				return
			}
		}

	case Type_SimdVector:
		elem := base_array_type(t)
		if check_is_assignable_to(c, operand, elem) {
			operand.mode = Addressing_Value
			convert_to_typed(
				c,
				operand,
				elem,
				/*no_final_update*/
				true,
			)
		} else {
			convert_untyped_error(c, operand, target_type)
			return
		}

	case Type_Matrix:
		elem := base_array_type(t)
		if check_is_assignable_to(c, operand, elem) {
			if t.Matrix.row_count != t.Matrix.column_count {
				begin_error_block()
				defer end_error_block()

				convert_untyped_error(c, operand, target_type, true)
				error_line(
					"\tNote: Only a square matrix types can be initialized with a scalar value\n",
				)
				return
			} else {
				operand.mode = Addressing_Value
				convert_to_typed(
					c,
					operand,
					elem,
					/*no_final_update*/
					true,
				)
			}
		} else {
			convert_untyped_error(c, operand, target_type)
			return
		}

	case Type_Union:
		if !is_operand_nil(operand^) && !is_operand_uninit(operand^) {
			wait_for_record_signal(
				&t.Union.variants_wait_signal,
				&t.Union.checking_thread,
			)

			count := len(t.Union.variants)
			valids, err := make([]ValidIndexAndScore, count, temporary_allocator())
			assert(err == nil)
			defer delete(valids, temporary_allocator())
			valid_count := 0
			first_success_index := -1
			for i in 0 ..< len(t.Union.variants) {
				vt := t.Union.variants[i]
				score: i64 = 0
				if check_is_assignable_to_with_score(
					c,
					operand,
					vt,
					&score,
					/*is_variadic*/
					false,
					/*allow_array_programming*/
					true,
					/*allow_unions*/
					len(t.Union.variants) == 1,
				) {
					valids[valid_count].index = i
					valids[valid_count].score = score
					valid_count += 1
					if first_success_index < 0 {
						first_success_index = i
					}
				}
			}

			if valid_count > 1 {
				gb_sort(
					raw_data(valids),
					valid_count,
					size_of(ValidIndexAndScore),
					valid_index_and_score_cmp,
				)
				best_score := valids[0].score
				for i in 1 ..< valid_count {
					v := valids[i]
					if best_score > v.score {
						valid_count = i
						break
					}
					best_score = v.score
				}
				first_success_index = valids[0].index
			}

			if valid_count == 1 {
				new_type := t.Union.variants[first_success_index]
				if operand.mode != Addressing_Constant ||
				   !elem_type_can_be_constant(new_type) {
					operand.mode = Addressing_Value
				}
				convert_to_typed(
					c,
					operand,
					new_type,
					/*no_final_update*/
					true,
				)
				target_type = operand.type
				break
			} else if valid_count > 1 {
				begin_error_block()
				defer end_error_block()
				type_str := type_to_string(target_type)
				defer gb_string_free(type_str)

				assert(first_success_index >= 0)
				convert_untyped_error(c, operand, target_type, true)

				error_line(
					"Ambiguous type conversion to '%s', which variant did you mean:\n\t",
					strings.to_string(type_str),
				)
				j: i32 = 0
				for i: i32 = 0; int(i) < valid_count; i += 1 {
					valid := valids[i]
					if j > 0 && valid_count > 2 {error_line(", ")}
					if int(j) == valid_count - 1 {
						if valid_count == 2 {error_line(" ")}
						error_line("or ")
					}
					str := type_to_string(t.Union.variants[valid.index])
					error_line("'%s'", strings.to_string(str))
					gb_string_free(str)
					j += 1
				}
				error_line("\n\n")

				return
			} else if is_type_untyped_uninit(operand.type) {
				target_type = t_untyped_uninit
			} else if !is_type_untyped_nil(operand.type) ||
			   !type_has_nil(target_type) {
				begin_error_block()
				defer end_error_block()
				type_str := type_to_string(target_type)
				defer gb_string_free(type_str)

				convert_untyped_error(c, operand, target_type, true)
				if count > 0 {
					error_line(
						"'%s' is a union which only accepts the following types:\n",
						strings.to_string(type_str),
					)

					error_line("\t")
					for i: i32 = 0; int(i) < count; i += 1 {
						v := t.Union.variants[i]
						if i > 0 && count > 2 {error_line(", ")}
						if int(i) == count - 1 {
							if count == 2 {error_line(" ")}
							if count > 1 {
								error_line("or ")
							}
						}
						str := type_to_string(v)
						error_line("'%s'", strings.to_string(str))
						gb_string_free(str)
					}
					error_line("\n\n")

				}
				return
			}
		}
		/* fallthrough */
		fallthrough

	case:
		if is_type_untyped_uninit(operand.type) {
			target_type = t_untyped_uninit
		} else if is_type_untyped_nil(operand.type) && type_has_nil(target_type) {
			target_type = t_untyped_nil
		} else {
			convert_untyped_error(c, operand, target_type)
			return
		}
	}

	if is_type_any(target_type) && is_type_untyped(operand.type) {
		if is_type_untyped_nil(operand.type) &&
		   is_type_untyped_uninit(operand.type) {

		} else {
			target_type = default_type(operand.type)
		}
	}

	if !no_final_update {
		update_untyped_expr_type(c, operand.expr, target_type, true)
	}
	operand.type = target_type
}

check_index_value :: proc(
	c: ^CheckerContext,
	indexable_operand: ^Operand,
	main_type: ^Type,
	open_range: bool,
	index_value: ^Ast,
	max_count: i64,
	value: ^i64,
	type_hint: ^Type = nil,
) -> bool {
	operand := Operand {
		mode = Addressing_Invalid,
	}
	check_expr_with_type_hint(c, &operand, index_value, type_hint)
	if operand.mode == Addressing_Invalid {
		if value != nil {value^ = 0}
		// NOTE(bill): return true here to propagate the errors better
		return true
	}
	index_type := t_int
	if type_hint != nil {index_type = type_hint}
	convert_to_typed(c, &operand, index_type)
	if operand.mode == Addressing_Invalid {
		if value != nil {value^ = 0}
		return false
	}
	if type_hint != nil {
		if !check_is_assignable_to(c, &operand, type_hint) {
			expr_str := expr_to_string(operand.expr)
			index_type_str := type_to_string(type_hint)
			error(
				operand.expr,
				"Index '%s' must be an enum of type '%s'",
				strings.to_string(expr_str),
				strings.to_string(index_type_str),
			)
			gb_string_free(index_type_str)
			gb_string_free(expr_str)
			if value != nil {value^ = 0}
			return false
		}
	} else if !is_type_integer(operand.type) && !is_type_enum(operand.type) {
		expr_str := expr_to_string(operand.expr)
		type_str := type_to_string(operand.type)
		error(
			operand.expr,
			"Index '%s' must be an integer, got %s",
			strings.to_string(expr_str),
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		gb_string_free(expr_str)
		if value != nil {value^ = 0}
		return false
	}
	if operand.mode == Addressing_Constant &&
	   ((c.state_flags & StateFlag_no_bounds_check) == 0 ||
			   indexable_operand.mode == Addressing_Constant) {
		i := exact_value_to_integer(operand.value).value_integer
		if i.sign == .Negative &&
		   !is_type_enum(index_type) &&
		   !is_type_multi_pointer(main_type) {
			idx_str := big_int_to_string(temporary_allocator(), &i)
			expr_str := expr_to_string(operand.expr, temporary_allocator())
			error(
				operand.expr,
				"Index '%s' cannot be a negative value, got %s",
				strings.to_string(expr_str),
				idx_str,
			)
			if value != nil {value^ = 0}
			return false
		}
		if max_count >= 0 {
			if is_type_enum(index_type) {
				bt := base_type(index_type)
				assert(bt.kind == Type_Enum)
				lo := bt.Enum.min_value^
				hi := bt.Enum.max_value^
				lo_str, hi_str: string
				if len(bt.Enum.fields) > 0 {
					lo_idx := clamp(bt.Enum.min_value_index, 0, len(bt.Enum.fields) - 1)
					hi_idx := clamp(bt.Enum.max_value_index, 0, len(bt.Enum.fields) - 1)
					lo_str = bt.Enum.fields[lo_idx].token.string
					hi_str = bt.Enum.fields[hi_idx].token.string
				}
				out_of_bounds := false
				if compare_exact_values(Token_Lt, operand.value, lo) ||
				   compare_exact_values(Token_Gt, operand.value, hi) {
					out_of_bounds = true
				}
				if out_of_bounds {
					expr_str := expr_to_string(operand.expr)
					if len(lo_str) > 0 {
						error(
							operand.expr,
							"Index '%s' is out of bounds range %s ..= %s",
							strings.to_string(expr_str),
							lo_str,
							hi_str,
						)
					} else {
						index_type_str := type_to_string(index_type)
						error(
							operand.expr,
							"Index '%s' is out of bounds range of enum type %s",
							strings.to_string(expr_str),
							strings.to_string(index_type_str),
						)
						gb_string_free(index_type_str)
					}
					gb_string_free(expr_str)
					return false
				}
				if value !=
				   nil {value^ = exact_value_to_i64(exact_value_sub(operand.value, lo))}
				return true
			} else { 	// NOTE(bill): Do array bound checking
				v: i64 = -1
				if i.used <= 1 {v = big_int_to_i64(&i)}
				if value != nil {value^ = v}
				out_of_bounds := false
				if v < 0 {out_of_bounds = true
				} else if open_range {out_of_bounds = v > max_count
				} else {out_of_bounds = v >= max_count}
				if out_of_bounds {
					idx_str := big_int_to_string(temporary_allocator(), &i)
					expr_str := expr_to_string(operand.expr, temporary_allocator())
					range_type: rune = '=' if open_range else '<'
					error(
						operand.expr,
						"Index '%s' is out of bounds range 0..%c%d, got %s",
						strings.to_string(expr_str),
						range_type,
						max_count,
						idx_str,
					)
					return false
				}
				return true
			}
		} else {
			if value != nil {value^ = exact_value_to_i64(operand.value)}
			return true
		}
	}
	// NOTE(bill): It's alright :D
	if value != nil {value^ = -1}
	return true
}

get_constant_field_single :: proc(
	c: ^CheckerContext,
	value: ExactValue,
	index: i32,
	success_: ^bool,
	finish_: ^bool,
) -> ExactValue {
	value := value
	if value.kind == ExactValue_String {
		assert(0 <= index && int(index) < len(value.value_string))
		val := value.value_string[index]
		if success_ != nil {success_^ = true}
		if finish_ != nil {finish_^ = true}
		return exact_value_u64(u64(val))
	} else if value.kind == ExactValue_String16 {
		assert(0 <= index && int(index) < len(value.value_string))
		val := value.value_string16.text[index]
		if success_ != nil {success_^ = true}
		if finish_ != nil {finish_^ = true}
		return exact_value_u64(u64(val))
	}
	if value.kind != ExactValue_Compound {
		if success_ != nil {success_^ = true}
		if finish_ != nil {finish_^ = true}
		return value
	}
	node := value.value_compound
	#partial switch node.kind {
	case Ast_CompoundLit:
		cl := &node.CompoundLit
		if len(cl.elems) == 0 {
			if success_ != nil {success_^ = true}
			if finish_ != nil {finish_^ = true}
			return empty_exact_value
		}
		if cl.elems[0].kind == Ast_FieldValue {
			if is_type_raw_union(node.tav.type) {
				if success_ != nil {success_^ = false}
				if finish_ != nil {finish_^ = true}
				return empty_exact_value
			} else if (is_type_struct(node.tav.type) &&
				   !is_type_soa_struct(node.tav.type)) ||
			   is_type_bit_field(node.tav.type) {
				found := false
				for elem in cl.elems {
					if elem.kind != Ast_FieldValue {continue}
					fv := &elem.FieldValue
					name := fv.field.Ident.interned
					sub_sel := lookup_field(node.tav.type, name, false)
					if len(sub_sel.index) > 0 && sub_sel.index[0] == index {
						value = AstTypeAndValue_value(&fv.value.tav)^
						found = true
						break
					}
				}
				if !found {
					// Use the zero value if it is not found
					value = {}
				}
			} else if is_type_array(node.tav.type) ||
			   is_type_enumerated_array(node.tav.type) ||
			   is_type_soa_struct(node.tav.type) {
				for elem in cl.elems {
					if elem.kind != Ast_FieldValue {continue}
					fv := &elem.FieldValue
					if is_ast_range(fv.field) {
						assert(fv.field.kind == Ast_BinaryExpr)
						ie := &fv.field.BinaryExpr
						lo_tav := type_and_value_of_expr(ie.left)
						hi_tav := type_and_value_of_expr(ie.right)
						assert(lo_tav.mode == Addressing_Constant)
						assert(hi_tav.mode == Addressing_Constant)
						op := ie.op.kind
						lo := exact_value_to_i64(lo_tav.value)
						hi := exact_value_to_i64(hi_tav.value)
						corrected_index := i64(index)
						if is_type_enumerated_array(node.tav.type) {
							bt := base_type(node.tav.type)
							assert(bt.kind == Type_EnumeratedArray)
							corrected_index =
								i64(index) + exact_value_to_i64(bt.EnumeratedArray.min_value^)
						}
						if op != Token_RangeHalf {
							if lo <= corrected_index && corrected_index <= hi {
								tav := type_and_value_of_expr(fv.value)
								if success_ != nil {success_^ = true}
								if finish_ != nil {finish_^ = false}
								return tav.value
							}
						} else {
							if lo <= corrected_index && corrected_index < hi {
								tav := type_and_value_of_expr(fv.value)
								if success_ != nil {success_^ = true}
								if finish_ != nil {finish_^ = false}
								return tav.value
							}
						}
					} else {
						index_tav := type_and_value_of_expr(fv.field)
						if index_tav.mode != Addressing_Constant {
							if success_ != nil {success_^ = false}
							if finish_ != nil {finish_^ = true}
							return empty_exact_value
						}
						assert(index_tav.mode == Addressing_Constant)
						index_value := index_tav.value
						if is_type_enumerated_array(node.tav.type) {
							bt := base_type(node.tav.type)
							assert(bt.kind == Type_EnumeratedArray)
							index_value = exact_value_sub(
								index_value,
								bt.EnumeratedArray.min_value^,
							)
						}
						field_index := exact_value_to_i64(index_value)
						if i64(index) == field_index {
							tav := type_and_value_of_expr(fv.value)
							if success_ != nil {success_^ = true}
							if finish_ != nil {finish_^ = false}
							return tav.value
						}
					}
				}
			}
		} else {
			count := i32(len(cl.elems))
			if count < index {
				if success_ != nil {success_^ = false}
				if finish_ != nil {finish_^ = true}
				return empty_exact_value
			}
			if len(cl.elems) <= int(index) {
				if success_ != nil {success_^ = false}
				if finish_ != nil {finish_^ = false}
				return value
			}
			tav := type_and_value_of_expr(cl.elems[index])
			if tav.mode == Addressing_Constant {
				if success_ != nil {success_^ = true}
				if finish_ != nil {finish_^ = false}
				return tav.value
			} else if tav.mode == Addressing_Type {
				if success_ != nil {success_^ = true}
				if finish_ != nil {finish_^ = false}
				return exact_value_typeid(tav.type)
			} else if is_type_proc(tav.type) || is_type_typeid(tav.type) {
				if success_ != nil {success_^ = true}
				if finish_ != nil {finish_^ = false}
				return tav.value
			} else {
				if !is_type_untyped_nil(
					tav.type,
				) {panic(strings.to_string(type_to_string(tav.type)))}
				if success_ != nil {success_^ = true}
				if finish_ != nil {finish_^ = false}
				return tav.value
			}
		}
	case:
		if success_ != nil {success_^ = true}
		if finish_ != nil {finish_^ = true}
		return empty_exact_value
	}
	if finish_ != nil {finish_^ = false}
	return value
}

constant_compound_elem_node :: proc(cl: ^AstCompoundLit, index: i64) -> ^Ast {
	if len(cl.elems) == 0 {return nil}
	if cl.elems[0].kind != Ast_FieldValue {
		return cl.elems[index] if index < i64(len(cl.elems)) else nil
	}
	for elem in cl.elems {
		assert(elem.kind == Ast_FieldValue)
		fv := &elem.FieldValue
		if is_ast_range(fv.field) {
			assert(fv.field.kind == Ast_BinaryExpr)
			ie := &fv.field.BinaryExpr
			lo := exact_value_to_i64(AstTypeAndValue_value(&ie.left.tav)^)
			hi := exact_value_to_i64(AstTypeAndValue_value(&ie.right.tav)^)
			if ie.op.kind != Token_RangeHalf {hi += 1}
			if lo <= index && index < hi {return fv.value}
		} else if fv.field.tav.mode == Addressing_Constant &&
		   exact_value_to_i64(AstTypeAndValue_value(&fv.field.tav)^) == index {
			return fv.value
		}
	}
	return nil
}

get_constant_soa_field :: proc(
	soa: ^Type,
	value: ExactValue,
	sel: Selection,
	success_: ^bool,
) -> ExactValue {
	if success_ != nil {success_^ = false}
	elem := base_type(soa.Struct.soa_elem)
	if len(sel.index) != 1 ||
	   soa.Struct.soa_kind != StructSoa_Fixed ||
	   value.value_compound.kind != Ast_CompoundLit ||
	   !(elem.kind == Type_Array ||
			   (elem.kind == Type_Struct && !elem.Struct.is_raw_union)) {
		return empty_exact_value
	}
	field_index := sel.index[0]
	field := soa.Struct.fields[field_index]
	// NOTE(bill): the element's field for the column, after the columns of any `#soa_split` fields before it
	if elem.kind == Type_Struct {
		column := field_index
		field_index = soa_split_column_field(elem, &column)
		if is_soa_split_field(
			elem.Struct.fields[field_index],
		) {return empty_exact_value}
	}
	field_elem_type := base_type(field.type).Array.elem
	count := soa.Struct.soa_count
	soa_node := value.value_compound
	f := Ast_file(soa_node)
	assert(soa_node.kind == Ast_CompoundLit)
	cl := &soa_node.CompoundLit
	nodes := make([]^Ast, int(count), permanent_allocator())
	last := -1
	has_gaps := false
	for i in 0 ..< int(count) {
		en := constant_compound_elem_node(cl, i64(i))
		if en == nil ||
		   AstTypeAndValue_value(&en.tav).kind == ExactValue_Invalid {continue}
		ev := AstTypeAndValue_value(&en.tav)^
		if ev.kind != ExactValue_Compound ||
		   ev.value_compound.kind != Ast_CompoundLit {return empty_exact_value}
		assert(ev.value_compound.kind == Ast_CompoundLit)
		ecl := &ev.value_compound.CompoundLit
		fn: ^Ast
		if elem.kind == Type_Struct &&
		   len(ecl.elems) > 0 &&
		   ecl.elems[0].kind == Ast_FieldValue {
			for e in ecl.elems {
				assert(e.kind == Ast_FieldValue)
				fv := &e.FieldValue
				if fv.field.kind == Ast_Ident &&
				   fv.field.Ident.token.string == field.token.string {
					fn = fv.value
					break
				}
			}
		} else {
			fn = constant_compound_elem_node(ecl, i64(field_index))
		}
		if fn == nil {continue}
		fvalue := AstTypeAndValue_value(&fn.tav)^
		if fn.tav.mode ==
		   Addressing_Type {fvalue = exact_value_typeid(fn.tav.type)}
		if fvalue.kind == ExactValue_Invalid {continue}
		node := alloc_ast_node(nil, fn.kind)
		size := ast_node_size(fn.kind)
		copy(([^]byte)(node)[:size], ([^]byte)(fn)[:size])
		node.tav.mode = Addressing_Constant
		node.tav.type = field_elem_type
		AstTypeAndValue_set_value(&node.tav, &fvalue)
		nodes[i] = node
		has_gaps = has_gaps || last + 1 != i
		last = i
	}
	elems := make([dynamic]^Ast, 0, last + 1, permanent_allocator())
	for i := 0; i <= last; i += 1 {
		if !has_gaps {
			append(&elems, nodes[i])
		} else if nodes[i] != nil {
			token := Token {
				kind = Token_Integer,
			}
			token.string = fmt.aprintf("%d", i, allocator = permanent_allocator())
			token.pos = ast_token(nodes[i]).pos
			token.flags = u8(TokenFlag_Synthesized)
			index := alloc_ast_node(f, Ast_BasicLit)
			index.BasicLit.token = token
			index.tav.mode = Addressing_Constant
			index.tav.type = t_untyped_integer
			index_value := exact_value_i64(i64(i))
			AstTypeAndValue_set_value(&index.tav, &index_value)
			eq := Token {
				kind = Token_Eq,
			}
			eq.string = "="
			append(&elems, ast_field_value(f, index, nodes[i], eq))
		}
	}
	result := ast_compound_lit(f, nil, elems, cl.open, cl.close)
	result.tav.mode = Addressing_Constant
	result.tav.type = field.type
	result_value := exact_value_compound(result)
	AstTypeAndValue_set_value(&result.tav, &result_value)
	if success_ != nil {success_^ = true}
	return AstTypeAndValue_value(&result.tav)^
}

get_constant_field :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	sel: Selection,
	success_: ^bool,
) -> ExactValue {
	sel := sel
	if operand.mode != Addressing_Constant {
		if success_ != nil {success_^ = false}
		return empty_exact_value
	}
	if sel.indirect {
		if success_ != nil {success_^ = false}
		return empty_exact_value
	}
	if len(sel.index) == 0 {
		if success_ != nil {success_^ = false}
		return empty_exact_value
	}
	value := operand.value
	if value.kind == ExactValue_Compound && is_type_soa_struct(operand.type) {
		return get_constant_soa_field(
			base_type(operand.type),
			value,
			sel,
			success_,
		)
	}
	if value.kind == ExactValue_Compound {
		for len(sel.index) > 0 {
			index := sel.index[0]
			sel = sub_selection(sel, 1)
			finish := false
			value = get_constant_field_single(c, value, index, success_, &finish)
			if finish {return value}
		}
		if success_ != nil {success_^ = true}
		return value
	} else if value.kind == ExactValue_Quaternion {
		// @QuaternionLayout
		q := value.value_quaternion^
		assert(len(sel.index) == 1)
		switch sel.index[0] {
		case 3:
			// w
			if success_ != nil {success_^ = true}
			return q.real
		case 0:
			// x
			if success_ != nil {success_^ = true}
			return q.imag
		case 1:
			// y
			if success_ != nil {success_^ = true}
			return q.jmag
		case 2:
			// z
			if success_ != nil {success_^ = true}
			return q.kmag
		}
		if success_ != nil {success_^ = false}
		return empty_exact_value
	} else if value.kind == ExactValue_Complex {
		// @QuaternionLayout
		c := value.value_complex^
		assert(len(sel.index) == 1)
		switch sel.index[0] {
		case 0:
			// real
			if success_ != nil {success_^ = true}
			return c.real
		case 1:
			// imag
			if success_ != nil {success_^ = true}
			return c.imag
		}
		if success_ != nil {success_^ = false}
		return empty_exact_value
	}
	if success_ != nil {success_^ = true}
	return empty_exact_value
}

determine_swizzle_array_type :: proc(
	original_type: ^Type,
	type_hint: ^Type,
	new_count: int,
) -> ^Type {
	array_type := base_type(type_deref(original_type))
	assert(array_type.kind == Type_Array || array_type.kind == Type_SimdVector)
	if array_type.kind == Type_SimdVector {
		elem_type := array_type.SimdVector.elem
		return alloc_type_simd_vector(i64(new_count), elem_type)
	}
	elem_type := array_type.Array.elem
	swizzle_array_type: ^Type
	bth := base_type(type_hint)
	if bth != nil &&
	   bth.kind == Type_Array &&
	   bth.Array.count == i64(new_count) &&
	   are_types_identical(bth.Array.elem, elem_type) {
		swizzle_array_type = type_hint
	} else {
		max_count := array_type.Array.count
		if i64(new_count) == max_count {
			swizzle_array_type = type_deref(original_type)
		} else {
			swizzle_array_type = alloc_type_array(elem_type, i64(new_count))
		}
	}
	return swizzle_array_type
}

is_entity_declared_for_selector :: proc(
	entity: ^Entity,
	import_scope: ^Scope,
	allow_builtin: ^bool,
) -> bool {
	is_declared := entity != nil
	if is_declared {
		if entity.kind == Entity_Builtin {
			// NOTE(bill): Builtin's are in the universal scope which is part of every scopes hierarchy
			// This means that we should just ignore the found result through it
			allow_builtin^ =
				entity.scope == import_scope ||
				(entity.scope != builtin_pkg.scope &&
						entity.scope != intrinsics_pkg.scope)
		} else if (sync.atomic_load(&entity.scope.flags) & ScopeFlag_Global) == ScopeFlag_Global &&
		   (sync.atomic_load(&import_scope.flags) & ScopeFlag_Global) == 0 {
			is_declared = false
		}
	}
	return is_declared
}

// NOTE(bill, 2022-02-03): see `check_const_decl` for why it exists reasoning
check_entity_from_ident_or_selector :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	ident_only: bool,
) -> ^Entity {
	if node == nil {return nil}
	/*if (node->kind == Ast_TernaryWhenExpr) {
		ast_node(we, TernaryWhenExpr, node);
		if (we->cond == nullptr) {
			return nullptr;
		}
		if (we->cond->tav.mode != Addressing_Constant) {
			return nullptr;
		}
		if (we->cond->tav.value().kind != ExactValue_Bool) {
			return nullptr;
		}
		if (we->cond->tav.value().value_bool) {
			return check_entity_from_ident_or_selector(c, we->x, ident_only);
		} else {
			Entity *e = check_entity_from_ident_or_selector(c, we->y, ident_only);
			return e;
		}
	} else */
	if node.kind == Ast_Ident {
		e := sync.atomic_load(&node.Ident.entity)
		if e ==
		   nil {e = scope_lookup(c.scope, node.Ident.interned, node.Ident.hash)}
		if e != nil {
			// its kind and type are read by the caller
			wait_for_entity(e)
		}
		return e
	} else if !ident_only && node.kind == Ast_SelectorExpr {
		se := &node.SelectorExpr
		if se.token.kind == Token_ArrowRight {return nil}
		op_expr := se.expr
		selector := unparen_expr(se.selector)
		if selector == nil {return nil}
		if selector.kind != Ast_Ident {return nil}
		entity: ^Entity
		expr_entity: ^Entity
		check_op_expr := true
		if op_expr.kind == Ast_Ident {
			op_name := op_expr.Ident.token.string
			e := scope_lookup(c.scope, op_expr.Ident.interned, op_expr.Ident.hash)
			if e == nil {return nil}
			add_entity_use(c, op_expr, e)
			expr_entity = e
			if e != nil &&
			   e.kind == Entity_ImportName &&
			   selector.kind == Ast_Ident {
				// IMPORTANT NOTE(bill): This is very sloppy code but it's also very fragile
				// It pretty much needs to be in this order and this way
				// If you can clean this up, please do but be really careful
				import_name := op_name
				import_scope := e.ImportName.scope
				entity_name := selector.Ident.interned
				check_op_expr = false
				entity = scope_lookup_current(import_scope, entity_name)
				allow_builtin := false
				if !is_entity_declared_for_selector(
					entity,
					import_scope,
					&allow_builtin,
				) {return nil}
				entity = resolve_alias_entity(c, entity, nil)
				check_entity_decl(c, entity, nil, nil)
				if entity.kind == Entity_ProcGroup {return entity}
				// GB_ASSERT_MSG(entity->type != nullptr, "%.*s (%.*s)", LIT(entity->token.string), LIT(entity_strings[entity->kind]));
				if entity.type == nil {return nil}
				_ = import_name
			}
		}
		_ = expr_entity
		operand: Operand
		if check_op_expr {
			check_expr_base(c, &operand, op_expr, nil)
			if operand.mode == Addressing_Invalid {return nil}
		}
		if entity == nil && selector.kind == Ast_Ident {
			field_name := selector.Ident.interned
			if is_type_dynamic_array(
				type_deref(operand.type),
			) {init_mem_allocator(c.checker)}
			sel := lookup_field(
				operand.type,
				field_name,
				operand.mode == Addressing_Type,
			)
			entity = sel.entity
		}
		if entity != nil {return entity}
	}
	return nil
}

// `s.f` for a `#soa_split` field `f` of the elements of the #soa array `s`: an `#soa[]` view of the field's columns
check_soa_split_view :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	node: ^Ast,
) -> ^Entity {
	assert(node.kind == Ast_SelectorExpr)
	se := &node.SelectorExpr
	soa := base_type(type_deref(operand.type))
	if operand.mode == Addressing_Type ||
	   !is_type_soa_struct(soa) ||
	   !is_type_struct(soa.Struct.soa_elem) {return nil}
	sel := lookup_field(soa.Struct.soa_elem, se.selector.Ident.interned, false)
	if sel.entity == nil ||
	   len(sel.index) != 1 ||
	   !is_soa_split_field(sel.entity) {return nil}
	operand.expr = node
	add_entity_use(c, se.selector, sel.entity)
	if soa_has_inline_fields(soa) &&
	   !is_type_pointer(operand.type) &&
	   operand.mode != Addressing_Variable {
		error_soa_column_not_addressable(operand, node)
		return sel.entity
	}
	se.is_soa_split_view = true
	operand.type = make_soa_struct_slice(c, nil, nil, sel.entity.type)
	operand.mode = Addressing_Value
	add_type_and_value(c, node, operand.mode, operand.type, operand.value)
	return sel.entity
}

check_selector :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ^Entity {
	se := &node.SelectorExpr
	if node.kind != Ast_SelectorExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_SelectorExpr],
			ast_strings[node.kind],
		)
	}

	check_op_expr := true
	expr_entity: ^Entity
	entity: ^Entity
	sel: Selection // NOTE(bill): Not used if it's an import name

	if !c.allow_arrow_right_selector_expr && se.token.kind == Token_ArrowRight {
		begin_error_block()
		defer end_error_block()
		error(node, "Illegal use of -> selector shorthand outside of a call")
		x := expr_to_string(se.expr)
		y := expr_to_string(se.selector)
		error_line(
			"\tSuggestion: Did you mean '%s.%s'?\n",
			strings.to_string(x),
			strings.to_string(y),
		)
		gb_string_free(y)
		gb_string_free(x)

		// TODO(bill): Should this terminate here or propagate onwards?
		// operand->mode = Addressing_Invalid;
		// operand->expr = node;
		// return nullptr;
	}

	operand.expr = node

	op_expr := se.expr
	selector := unparen_expr(se.selector)
	if selector == nil {
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	if selector.kind != Ast_Ident {
		error(selector, "Illegal selector kind: '%s'", ast_strings[selector.kind])
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	if op_expr.kind == Ast_Ident {
		op_name := op_expr.Ident.token.string
		e := scope_lookup(c.scope, op_expr.Ident.interned, op_expr.Ident.hash)
		add_entity_use(c, op_expr, e)
		expr_entity = e

		if e != nil &&
		   (e.kind == Entity_Procedure ||
				   e.kind == Entity_ProcGroup ||
				   e.kind == Entity_AsmTemplate) &&
		   selector.kind == Ast_Ident {
			sel_str := expr_to_string(selector)
			error(
				node,
				"'%s' is not declared by '%s'",
				strings.to_string(sel_str),
				e.token.string,
			)
			gb_string_free(sel_str)
			operand.mode = Addressing_Invalid
			operand.expr = node
			return nil
		} else if e != nil &&
		   e.kind == Entity_ImportName &&
		   selector.kind == Ast_Ident {
			// IMPORTANT NOTE(bill): This is very sloppy code but it's also very fragile
			// It pretty much needs to be in this order and this way
			// If you can clean this up, please do but be really careful
			import_name := op_name
			import_scope := e.ImportName.scope
			entity_name := selector.Ident.token.string
			entity_name_interned := selector.Ident.interned

			if import_scope == nil {
				begin_error_block()
				defer end_error_block()
				error(
					node,
					"'%s' is not imported in this file, '%s' is unavailable",
					import_name,
					entity_name,
				)
				operand.mode = Addressing_Invalid
				operand.expr = node
				return nil
			}

			check_op_expr = false
			entity = scope_lookup_current(import_scope, entity_name_interned)
			allow_builtin := false
			if !is_entity_declared_for_selector(
				entity,
				import_scope,
				&allow_builtin,
			) {
				begin_error_block()
				defer end_error_block()
				error(node, "'%s' is not declared by '%s'", entity_name, import_name)
				operand.mode = Addressing_Invalid
				operand.expr = node

				check_did_you_mean_scope(entity_name, import_scope)
				return nil
			}

			if !is_entity_exported(entity, allow_builtin) {
				sel_str := expr_to_string(selector)
				error(
					node,
					"'%s' is not exported by '%s'",
					strings.to_string(sel_str),
					import_name,
				)
				gb_string_free(sel_str)
				// NOTE(bill): make the state valid still, even if it's "invalid"
				// operand->mode = Addressing_Invalid;
				// operand->expr = node;
				// return nullptr;
			}

			entity = resolve_alias_entity(c, entity, nil)
			check_entity_decl(c, entity, nil, nil)
			if entity.kind == Entity_ProcGroup {
				operand.mode = Addressing_ProcGroup
				operand.proc_group = entity

				add_type_and_value(
					c,
					operand.expr,
					operand.mode,
					operand.type,
					operand.value,
				)
				return entity
			}
			// GB_ASSERT_MSG(entity->type != nullptr, "%.*s (%.*s)", LIT(entity->token.string), LIT(entity_strings[entity->kind]));
			if entity.type == nil {
				return nil
			}
		}
	}

	if check_op_expr {
		check_expr_base(c, operand, op_expr, nil)
		if operand.mode == Addressing_Invalid {
			operand.mode = Addressing_Invalid
			operand.expr = node
			return nil
		}
	}

	if operand.type != nil && is_type_soa_struct(type_deref(operand.type)) {
		complete_soa_type(c.checker, type_deref(operand.type), false)
	}

	if entity == nil && selector.kind == Ast_Ident {
		field_name := selector.Ident.interned
		t := type_deref(operand.type)
		if t == nil {
			error(
				operand.expr,
				"Cannot use a selector expression on 0-value expression",
			)
		} else {
			if is_type_dynamic_array(t) {
				init_mem_allocator(c.checker)
			}
			sel = lookup_field(
				operand.type,
				field_name,
				operand.mode == Addressing_Type,
			)
			entity = sel.entity

			// NOTE(bill): Add type info needed for fields like 'names'
			if entity != nil && (sync.atomic_load(&entity.flags) & EntityFlag_TypeField) != 0 {
				add_type_info_type(c, operand.type)
			}
			if is_type_enum(operand.type) {
				add_type_info_type(c, operand.type)
			}
		}
	}

	if operand.type != nil && is_type_simd_vector(type_deref(operand.type)) {
		field_name := selector.Ident.token.string
		if len(field_name) == 1 {
			error(
				op_expr,
				"Extracting an element from a #simd array using .%s syntax is disallowed, prefer `simd.extract`",
				field_name,
			)
		} else {
			error(
				op_expr,
				"Extracting elements from a #simd array using .%s syntax is disallowed, prefer `swizzle`",
				field_name,
			)
		}
		return nil
	}

	if entity == nil &&
	   selector.kind == Ast_Ident &&
	   operand.type != nil &&
	   is_type_array(type_deref(operand.type)) {
		field_name := selector.Ident.token.string
		end_of_array_selector_swizzle: {
			if 1 < len(field_name) && len(field_name) <= 4 {
				swizzles_xyzw := [4]u8{'x', 'y', 'z', 'w'}
				swizzles_rgba := [4]u8{'r', 'g', 'b', 'a'}
				found_xyzw := false
				found_rgba := false
				for i in 0 ..< len(field_name) {
					valid := false
					for j in 0 ..< 4 {
						if field_name[i] == swizzles_xyzw[j] {
							found_xyzw = true
							valid = true
							break
						}
						if field_name[i] == swizzles_rgba[j] {
							found_rgba = true
							valid = true
							break
						}
					}
					if !valid {
						break end_of_array_selector_swizzle
					}
				}

				swizzles: []u8

				index_count := u8(len(field_name))
				if found_xyzw && found_rgba {
					op_str := expr_to_string(op_expr)
					error(
						op_expr,
						"Mixture of swizzle kinds for field index, got %s",
						strings.to_string(op_str),
					)
					gb_string_free(op_str)
					operand.mode = Addressing_Invalid
					operand.expr = node
					return nil
				}
				indices: u8

				if found_xyzw {
					swizzles = swizzles_xyzw[:]
				} else if found_rgba {
					swizzles = swizzles_rgba[:]
				}
				for i in 0 ..< len(field_name) {
					for j in 0 ..< 4 {
						if field_name[i] == swizzles[j] {
							indices |= u8(j) << uint(i * 2)
							break
						}
					}
				}

				original_type := operand.type
				array_type := base_type(type_deref(original_type))
				assert(array_type.kind == Type_Array)

				array_count := get_array_type_count(array_type)

				for i: u8 = 0; i < index_count; i += 1 {
					idx := (indices >> (i * 2)) & 3
					if i64(idx) >= array_count {
						c: u8
						if found_xyzw {
							c = swizzles_xyzw[idx]
						} else if found_rgba {
							c = swizzles_rgba[idx]
						} else {
							panic("unknown swizzle kind")
						}
						error(
							selector.Ident.token,
							"Swizzle value is out of bounds, got %c, max count %d",
							rune(c),
							array_count,
						)
						break
					}
				}

				se.swizzle_count = index_count
				se.swizzle_indices = indices

				prev_mode := operand.mode
				operand.mode = Addressing_SwizzleValue
				operand.type = determine_swizzle_array_type(
					original_type,
					type_hint,
					int(index_count),
				)
				operand.expr = node

				#partial switch prev_mode {
				case Addressing_Variable,
				     Addressing_SoaVariable,
				     Addressing_SwizzleVariable:
					operand.mode = Addressing_SwizzleVariable
				case Addressing_Value:
					if is_type_pointer(original_type) {
						operand.mode = Addressing_SwizzleVariable
					}
				}

				swizzle_entity := alloc_entity_variable(
					nil,
					make_token_ident(field_name),
					operand.type,
					EntityState_Resolved,
				)
				add_type_and_value(
					c,
					operand.expr,
					operand.mode,
					operand.type,
					operand.value,
				)
				return swizzle_entity
			}
		}
	}

	if entity == nil && selector.kind == Ast_Ident && operand.type != nil {
		if field := check_soa_split_view(c, operand, node); field != nil {
			return field
		}
	}

	if entity == nil {
		op_str := expr_to_string(op_expr)
		type_str := type_to_string_shorthand(operand.type)
		sel_str := expr_to_string(selector)

		if operand.mode == Addressing_Type {
			if is_type_polymorphic(operand.type, true) {
				error(
					op_expr,
					"Type '%s' has no field nor polymorphic parameter '%s'",
					strings.to_string(op_str),
					strings.to_string(sel_str),
				)
			} else {
				error(
					op_expr,
					"Type '%s' has no field '%s'",
					strings.to_string(op_str),
					strings.to_string(sel_str),
				)
			}
		} else {
			begin_error_block()
			defer end_error_block()

			error(
				op_expr,
				"'%s' of type '%s' has no field '%s'",
				strings.to_string(op_str),
				strings.to_string(type_str),
				strings.to_string(sel_str),
			)

			if operand.type != nil && selector.kind == Ast_Ident {
				name := selector.Ident.token.string
				bt := base_type(operand.type)
				if operand.type.kind == Type_Named &&
				   operand.type.Named.type_name != nil &&
				   operand.type.Named.type_name.kind == Entity_TypeName &&
				   entity_objc_metadata(operand.type.Named.type_name) != nil {
					check_did_you_mean_objc_entity(
						name,
						operand.type.Named.type_name,
						operand.mode == Addressing_Type,
					)
				} else if bt.kind == Type_Struct {
					check_did_you_mean_type(name, bt.Struct.fields)
				} else if bt.kind == Type_Enum {
					check_did_you_mean_type(name, &bt.Enum.fields)
				}
			}
		}

		gb_string_free(sel_str)
		gb_string_free(type_str)
		gb_string_free(op_str)
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	if expr_entity != nil &&
	   expr_entity.kind == Entity_Constant &&
	   entity.kind != Entity_Constant {
		success := false
		field_value := get_constant_field(c, operand, sel, &success)
		if success {
			operand.mode = Addressing_Constant
			operand.expr = node
			operand.value = field_value
			operand.type = entity.type
			add_entity_use(c, selector, entity)
			add_type_and_value(
				c,
				operand.expr,
				operand.mode,
				operand.type,
				operand.value,
			)
			return entity
		}

		op_str := expr_to_string(op_expr)
		type_str := type_to_string_shorthand(operand.type)
		sel_str := expr_to_string(selector)
		error(
			op_expr,
			"Cannot access non-constant field '%s' from '%s'",
			strings.to_string(sel_str),
			strings.to_string(op_str),
		)
		gb_string_free(sel_str)
		gb_string_free(type_str)
		gb_string_free(op_str)
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	if operand.mode == Addressing_Constant && entity.kind != Entity_Constant {
		success := false
		field_value := get_constant_field(c, operand, sel, &success)
		if success {
			operand.mode = Addressing_Constant
			operand.expr = node
			operand.value = field_value
			operand.type = entity.type
			add_entity_use(c, selector, entity)
			add_type_and_value(
				c,
				operand.expr,
				operand.mode,
				operand.type,
				operand.value,
			)
			return entity
		}

		op_str := expr_to_string(op_expr)
		type_str := type_to_string_shorthand(operand.type)
		sel_str := expr_to_string(selector)
		error(
			op_expr,
			"Cannot access non-constant field '%s' from '%s'",
			strings.to_string(sel_str),
			strings.to_string(op_str),
		)
		gb_string_free(sel_str)
		gb_string_free(type_str)
		gb_string_free(op_str)
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	if expr_entity != nil && is_type_polymorphic(expr_entity.type) {
		op_str := expr_to_string(op_expr)
		type_str := type_to_string_shorthand(operand.type)
		sel_str := expr_to_string(selector)
		error(
			op_expr,
			"Cannot access field '%s' from non-specialized polymorphic type '%s'",
			strings.to_string(sel_str),
			strings.to_string(op_str),
		)
		gb_string_free(sel_str)
		gb_string_free(type_str)
		gb_string_free(op_str)
		operand.mode = Addressing_Invalid
		operand.expr = node
		return nil
	}

	add_entity_use(c, selector, entity)

	// NOTE(bill): an #soa element, whose `#soa_split` fields have no address
	soa_elem: ^Type
	if is_soa_element_operand(operand, op_expr) {
		soa_elem = type_deref(operand.type)
	}

	operand.type = entity.type
	operand.expr = node

	#partial switch entity.kind {
	case Entity_Constant:
		operand.value = entity.Constant.value
		operand.mode = Addressing_Constant
		if operand.value.kind == ExactValue_Procedure {
			proc_ := strip_entity_wrapping(operand.value.value_procedure)
			if proc_ != nil {
				operand.mode = Addressing_Value
				operand.type = proc_.type
			}
		}
	case Entity_Variable:
		if sel.is_bit_field {
			se.is_bit_field = true
		}
		if (sync.atomic_load(&entity.flags) & EntityFlag_SoaPtrField) != 0 {
			// NOTE(bill): A column of an #soa array other than `#soa[N]T` is a slice of its `len` elements.
			// The columns of `#soa[dynamic; N]T` are stored inline, so it must be addressable, as when it is sliced.
			column := base_type(entity.type)
			if column.kind == Type_Array &&
			   !sel.indirect &&
			   operand.mode != Addressing_Variable {
				error_soa_column_not_addressable(operand, node)
				break
			}
			se.is_soa_column = true
			operand.type = soa_column_slice_type(entity.type)
			operand.mode = Addressing_Value
			break
		}
		if sel.indirect {
			operand.mode = Addressing_Variable
		} else if operand.mode == Addressing_Context {
			// Do nothing
		} else if operand.mode == Addressing_MapIndex {
			operand.mode = Addressing_Value
		} else if operand.mode == Addressing_OptionalOk ||
		   operand.mode == Addressing_OptionalOkPtr {
			operand.mode = Addressing_Value
		} else if operand.mode == Addressing_SoaVariable {
			operand.mode = Addressing_Variable
		} else if operand.mode != Addressing_Value {
			operand.mode = Addressing_Variable
		} else {
			operand.mode = Addressing_Value
		}
		if operand.mode == Addressing_Variable &&
		   soa_elem != nil &&
		   is_soa_split_selection(soa_elem, sel) {
			operand.mode = Addressing_SoaVariable
		}
	case Entity_TypeName:
		operand.mode = Addressing_Type
	case Entity_Procedure:
		operand.mode = Addressing_Value
		operand.value = exact_value_procedure(node)
	case Entity_Builtin:
		operand.mode = Addressing_Builtin
		operand.builtin_id = BuiltinProcId(entity.Builtin.id)

	case Entity_ProcGroup:
		operand.mode = Addressing_ProcGroup
		operand.proc_group = entity

	// NOTE(bill): These cases should never be hit but are here for sanity reasons
	case Entity_Nil:
		operand.mode = Addressing_Value

	case Entity_AsmTemplate:
		if c.asm_template_hint != node {
			error(
				node,
				"'asm' templates must either be defined as a declaration or within a procedure call directly",
			)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return entity
		}
		operand.mode = Addressing_Value
	}

	add_type_and_value(
		c,
		operand.expr,
		operand.mode,
		operand.type,
		operand.value,
	)

	return entity
}

is_type_normal_pointer :: proc(ptr: ^Type, elem: ^^Type) -> bool {
	ptr := base_type(ptr)
	if is_type_pointer(ptr) {
		if is_type_rawptr(ptr) {return false}
		if elem != nil {elem^ = ptr.Pointer.elem}
		return true
	}
	return false
}

check_identifier_exists :: proc(
	s: ^Scope,
	node: ^Ast,
	nested: bool = false,
	out_scope: ^^Scope = nil,
) -> bool {
	#partial switch node.kind {
	case Ast_Ident:
		i := &node.Ident
		if nested {
			e := scope_lookup_current(s, i.interned, i.hash)
			if e != nil {if out_scope != nil {out_scope^ = e.scope}; return true}
		} else {
			e := scope_lookup(s, i.interned, i.hash)
			if e != nil {if out_scope != nil {out_scope^ = e.scope}; return true}
		}
	case Ast_SelectorExpr:
		se := &node.SelectorExpr
		lhs := se.expr
		rhs := se.selector
		lhs_scope: ^Scope
		if check_identifier_exists(s, lhs, nested, &lhs_scope) {
			return check_identifier_exists(lhs_scope, rhs, true)
		}
	}
	return false
}

// a union type assertion x.(T) uses type info for the msg if it panics,
// but when used as "v, ok" it can't panic and needs no TI added;
// check_promote_optional_ok only converts it into v, ok after the expression check
// (via check_type_assertion) has already decided whether to add that type info;
// the following forms use this function to mark the expr before the expression check (and skip adding TI):
// v, ok := x.(T); v, ok = x.(T); a two-value return x.(T);
// and x.(T) or_else / or_return / or_break / or_continue
mark_optional_ok_if_type_assertion :: proc(expr: ^Ast) {
	expr := unparen_expr(expr)
	if expr != nil &&
	   expr.kind == Ast_TypeAssertion {expr.TypeAssertion.optional_ok = true}
}

check_assignment_arguments :: proc(
	ctx: ^CheckerContext,
	lhs: ^[dynamic]Operand,
	operands: ^[dynamic]Operand,
	rhs: []^Ast,
) -> bool {
	optional_ok := false
	tuple_index := 0
	for rhs_expr in rhs {
		c_ := ctx^
		c := &c_
		o: Operand
		type_hint: ^Type
		if tuple_index < len(lhs) {type_hint = lhs[tuple_index].type}
		if len(lhs) == 2 &&
		   len(rhs) == 1 {mark_optional_ok_if_type_assertion(rhs_expr)}
		check_expr_base(c, &o, rhs_expr, type_hint)
		if o.mode ==
		   Addressing_NoValue {error_operand_no_value(&o); o.mode = Addressing_Invalid}
		if o.type == nil || o.type.kind != Type_Tuple {
			if len(lhs) == 2 &&
			   len(rhs) == 1 &&
			   (o.mode == Addressing_MapIndex ||
					   o.mode == Addressing_OptionalOk ||
					   o.mode == Addressing_OptionalOkPtr) {
				expr := unparen_expr(o.expr)
				val0 := o
				val1 := o
				val0.mode = Addressing_Value
				val1.mode = Addressing_Value
				val1.type = t_untyped_bool
				check_promote_optional_ok(c, &o, nil, &val1.type)
				if expr.kind == Ast_TypeAssertion &&
				   (o.mode == Addressing_OptionalOk ||
						   o.mode == Addressing_OptionalOkPtr) {
					// NOTE(bill): Used only for optimizations in the backend
					if is_blank_ident(lhs[0].expr) {expr.TypeAssertion.ignores[0] = true}
					if is_blank_ident(lhs[1].expr) {expr.TypeAssertion.ignores[1] = true}
				}
				append(operands, val0)
				append(operands, val1)
				optional_ok = true
				tuple_index += 2
			} else if o.mode == Addressing_OptionalOk && is_type_tuple(o.type) {
				tuple := o.type
				assert(len(tuple.Tuple.variables) == 2)
				expr := unparen_expr(o.expr)
				if expr.kind == Ast_CallExpr {expr.CallExpr.optional_ok_one = true}
				val := o
				val.type = tuple.Tuple.variables[0].type
				val.mode = Addressing_Value
				append(operands, val)
				tuple_index += len(tuple.Tuple.variables)
			} else {
				append(operands, o)
				tuple_index += 1
			}
		} else {
			tuple := &o.type.Tuple
			for e in tuple.variables {o.type = e.type; append(operands, o)}
			tuple_index += len(tuple.variables)
		}
	}
	return optional_ok
}

check_unpack_arguments :: proc(
	ctx: ^CheckerContext,
	lhs: ^^Entity,
	lhs_count: int,
	operands: ^[dynamic]Operand,
	rhs_arguments: []^Ast,
	flags: u32,
	variadic_index: int = -1,
) -> bool {

	add_dependencies_from_unpacking :: proc(
		c: ^CheckerContext,
		lhs: ^^Entity,
		lhs_count, tuple_index, tuple_count: int,
	) -> int {
		if lhs == nil || c.decl == nil {return tuple_count}
		lhs_ := cast([^]^Entity)lhs
		for j := 0; tuple_index + j < lhs_count && j < tuple_count; j += 1 {
			e := lhs_[tuple_index + j]
			if e == nil {continue}
			decl := decl_info_of_entity(e)
			if decl == nil {continue}
			rw_mutex_shared_lock(&decl.deps_mutex)
			rw_mutex_lock(&c.decl.deps_mutex)
			for dep in decl.deps.entries {ptr_set_add(&c.decl.deps, dep)}
			rw_mutex_unlock(&c.decl.deps_mutex)
			rw_mutex_shared_unlock(&decl.deps_mutex)
		}
		return tuple_count
	}
	allow_ok := (flags & UnpackFlag_AllowOk) != 0
	allow_undef := (flags & UnpackFlag_AllowUndef) != 0
	variadic_index := variadic_index
	is_variadic := variadic_index > -1
	if !is_variadic {variadic_index = lhs_count}
	optional_ok := false
	tuple_index := 0
	lhs_ := cast([^]^Entity)lhs
	for rhs_ in rhs_arguments {
		rhs := rhs_
		if rhs.kind ==
		   Ast_FieldValue {error(rhs, "Invalid use of 'field = value'"); rhs = rhs.FieldValue.value}
		c_ := ctx^
		c := &c_
		o: Operand
		type_hint: ^Type
		if lhs != nil {
			if tuple_index < variadic_index {
				// NOTE(bill): override DeclInfo for dependency
				e := lhs_[tuple_index]
				if e != nil {type_hint = e.type}
			} else if is_variadic {
				e := lhs_[variadic_index]
				if e != nil {
					assert((sync.atomic_load(&e.flags) & EntityFlag_Ellipsis) != 0)
					assert(is_type_slice(e.type))
					type_hint = e.type.Slice.elem
				}
			}
		}
		rhs_expr := unparen_expr(rhs)
		defer_untyped_arg :=
			(flags & UnpackFlag_DeferUntypedArg) != 0 &&
			arg_is_deferrable_untyped_expr(rhs) &&
			(type_hint == nil || is_type_polymorphic(type_hint))
		if defer_untyped_arg {
			// NOTE(bill): Leave the argument unchecked; its type comes from the resolved poly parameter later.
			// Kept as an "invalid" operand so polymorphic determination treats it as carrying no info.
			o.mode = Addressing_Invalid
			o.type = t_invalid
			o.expr = rhs
			o.deferred_untyped_arg = true
		} else if allow_undef && rhs_expr != nil && rhs_expr.kind == Ast_Uninit {
			// NOTE(bill): Just handle this very specific logic here
			o.type = t_untyped_uninit
			o.mode = Addressing_Value
			o.expr = rhs
			add_type_and_value(c, rhs, o.mode, o.type, o.value)
		} else {
			if allow_ok &&
			   lhs_count == 2 &&
			   len(rhs_arguments) == 1 {mark_optional_ok_if_type_assertion(rhs)}
			check_expr_base(c, &o, rhs, type_hint)
		}
		if o.mode ==
		   Addressing_NoValue {error_operand_no_value(&o); o.mode = Addressing_Invalid}
		if o.type == nil || o.type.kind != Type_Tuple {
			if allow_ok &&
			   lhs_count == 2 &&
			   len(rhs_arguments) == 1 &&
			   (o.mode == Addressing_MapIndex ||
					   o.mode == Addressing_OptionalOk ||
					   o.mode == Addressing_OptionalOkPtr) {
				expr := unparen_expr(o.expr)
				val0 := o
				val1 := o
				val0.mode = Addressing_Value
				val1.mode = Addressing_Value
				val1.type = t_untyped_bool
				check_promote_optional_ok(c, &o, nil, &val1.type)
				if expr.kind == Ast_TypeAssertion &&
				   (o.mode == Addressing_OptionalOk ||
						   o.mode == Addressing_OptionalOkPtr) {
					// NOTE(bill): Used only for optimizations in the backend
					if is_blank_ident(
						lhs_[0].token,
					) {expr.TypeAssertion.ignores[0] = true}
					if is_blank_ident(
						lhs_[1].token,
					) {expr.TypeAssertion.ignores[1] = true}
				}
				append(operands, val0)
				append(operands, val1)
				optional_ok = true
				tuple_index += add_dependencies_from_unpacking(
					c,
					lhs,
					lhs_count,
					tuple_index,
					2,
				)
			} else {
				append(operands, o)
				tuple_index += 1
			}
		} else {
			tuple := &o.type.Tuple
			for e in tuple.variables {o.type = e.type; append(operands, o)}
			count := len(tuple.variables)
			tuple_index += add_dependencies_from_unpacking(
				c,
				lhs,
				lhs_count,
				tuple_index,
				count,
			)
		}
	}
	return optional_ok
}

get_procedure_param_count_excluding_defaults :: proc(
	pt: ^Type,
	param_count_: ^int,
) -> int {
	assert(pt != nil)
	assert(pt.kind == Type_Proc)
	param_count := 0
	param_count_excluding_defaults := 0
	variadic := pt.Proc.variadic
	param_tuple: ^TypeTuple
	if pt.Proc.params != nil {
		param_tuple = &pt.Proc.params.Tuple
		param_count = len(param_tuple.variables)
		if variadic {
			for i := param_count - 1; i >= 0; i -= 1 {
				e := param_tuple.variables[i]
				if e.kind == Entity_TypeName {break}
				if e.kind == Entity_Variable {
					if e.Variable.param_value.kind !=
					   ParameterValue_Invalid {param_count -= 1; continue}
				}
				break
			}
			param_count -= 1
		}
	}
	param_count_excluding_defaults = param_count
	if param_tuple != nil {
		for i := param_count - 1; i >= 0; i -= 1 {
			e := param_tuple.variables[i]
			if e.kind == Entity_TypeName {break}
			if e.kind == Entity_Variable {
				if e.Variable.param_value.kind !=
				   ParameterValue_Invalid {param_count_excluding_defaults -= 1; continue}
			}
		}
	}
	if param_count_ != nil {param_count_^ = param_count}
	return param_count_excluding_defaults
}

lookup_procedure_parameter_TypeProc :: proc(
	pt: ^TypeProc,
	parameter_name: string,
) -> int {
	param_count := int(pt.param_count)
	for i := 0; i < param_count; i += 1 {
		e := pt.params.Tuple.variables[i]
		name := e.token.string
		if is_blank_ident(name) {continue}
		if name == parameter_name {return i}
	}
	return -1
}

lookup_procedure_parameter_Type :: proc(
	type_: ^Type,
	parameter_name: string,
) -> int {
	type_ := base_type(type_)
	assert(type_.kind == Type_Proc)
	return lookup_procedure_parameter(&type_.Proc, parameter_name)
}

// Resolve a deferred untyped argument (`{...}`, `.Member`) now that its parameter type is known.
// `param_type` is the concrete (post-substitution) parameter/element type for the slot. On success the
// operand is checked against it as if it had been written with that type; on failure it is marked
// invalid. When !show_error the check is muted (trial scoring of a procedure-group candidate) but its
// failure is still recorded, so the candidate can be rejected without printing anything.
materialize_deferred_untyped_arg :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	param_type: ^Type,
	show_error: bool,
) {
	assert(o.deferred_untyped_arg)
	o.deferred_untyped_arg = false
	expr := o.expr

	if param_type == nil ||
	   param_type == t_invalid ||
	   is_type_polymorphic(param_type) {
		// The slot's type could not be determined from the other arguments, so the argument is genuinely
		// untypable here (e.g. `proc(e: $E)` called with a bare `{...}`). Leave it invalid; polymorphic
		// determination has already reported why the type could not be resolved.
		o.mode = Addressing_Invalid
		o.type = t_invalid
		return
	}

	if show_error {
		// Commit (the chosen overload): check the real node so its type is recorded exactly once.
		check_expr_base(c, o, expr, param_type)
	} else {
		// Trial (procedure-group scoring): check a *clone* so the real node's cached type is never
		// polluted across candidates that may resolve the slot to different types. Errors are muted but
		// still counted, so a candidate that the argument does not fit is rejected without printing.
		trial := clone_ast(expr)
		muted_before := error_mute_count()
		begin_error_mute()
		check_expr_base(c, o, trial, param_type)
		end_error_mute()
		if error_mute_count() != muted_before {
			o.mode = Addressing_Invalid
			o.type = t_invalid
		}
	}
}

// NOTE(bill): The element type that the arguments of a polymorphic variadic parameter determine.
// The first typed argument decides it.
// With only untyped arguments, the default type of the first one does.
// An untyped `nil`, or an argument whose type comes from the parameter, cannot decide it.
polymorphic_variadic_element_hint :: proc(operands: []Operand) -> ^Type {
	untyped_default: ^Type
	for o in operands {
		if o.deferred_untyped_arg || o.type == nil || !is_operand_value(o) {
			continue
		}
		if is_type_typed(o.type) {
			return o.type
		}
		if untyped_default == nil {
			t := default_type(o.type)
			if is_type_typed(t) {
				untyped_default = t
			}
		}
	}
	return untyped_default
}

check_call_arguments_internal :: proc(
	c: ^CheckerContext,
	call: ^Ast,
	entity: ^Entity,
	proc_type: ^Type,
	positional_operands: [dynamic]Operand,
	named_operands: ^[dynamic]Operand,
	show_error_mode: CallArgumentErrorMode,
	data: ^CallArgumentData,
	checking_proc_group: bool,
) -> CallArgumentError {
	err := CallArgumentError_None

	if call.kind != Ast_CallExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}
	ce := &call.CallExpr
	assert(is_type_proc(proc_type))
	proc_type := base_type(proc_type)
	pt := &proc_type.Proc

	param_count: int
	param_count_excluding_defaults :=
		get_procedure_param_count_excluding_defaults(proc_type, &param_count)
	variadic := pt.variadic
	vari_expand := ce.ellipsis.pos.line != 0
	score: i64
	show_error := show_error_mode == CallArgumentErrorMode.ShowErrors

	final_proc_type := proc_type
	gen_entity: ^Entity
	bound_by_later_arg := false

	if vari_expand && !variadic {
		if show_error {
			error(
				ce.ellipsis,
				"Cannot use '..' in call to a non-variadic procedure: '%s'",
				ce.proc_.Ident.token.string,
			)
		}
		err = CallArgumentError_NonVariadicExpand
	} else if vari_expand && pt.c_vararg {
		if show_error {
			error(
				ce.ellipsis,
				"Cannot use '..' in call to a '#c_vararg' variadic procedure: '%s'",
				ce.proc_.Ident.token.string,
			)
		}
		err = CallArgumentError_NonVariadicExpand
	}

	assert(ce.split_args != nil)
	visited := temporary_slice_make(bool, int(pt.param_count))
	defer delete(visited, temporary_allocator())
	ordered_operands := make(
		[dynamic]Operand,
		int(pt.param_count),
		temporary_allocator(),
	)
	defer delete(ordered_operands)
	defer {
		for o in ordered_operands {
			if o.expr != nil {
				sync.atomic_or(
					&call.viral_state_flags,
					sync.atomic_load(&o.expr.viral_state_flags),
				)
			}
		}
	}

	positional_operand_count := len(positional_operands)
	if variadic {
		positional_operand_count = min(
			len(positional_operands),
			int(pt.variadic_index),
		)
	} else if positional_operand_count > int(pt.param_count) {
		err = CallArgumentError_TooManyArguments
		if show_error {
			proc_str := expr_to_string(ce.proc_)
			defer gb_string_free(proc_str)
			if param_count_excluding_defaults != int(pt.param_count) {
				err_fmt: cstring = "Too many arguments for '%s', expected %d..=%d arguments, got %d"
				error(
					call,
					err_fmt,
					strings.to_string(proc_str),
					param_count_excluding_defaults,
					int(pt.param_count),
					len(positional_operands),
				)
			} else {
				err_fmt: cstring = "Too many arguments for '%s', expected %d arguments, got %d"
				error(
					call,
					err_fmt,
					strings.to_string(proc_str),
					int(pt.param_count),
					len(positional_operands),
				)
			}
		}
		return err
	}
	positional_operand_count = min(positional_operand_count, int(pt.param_count))

	for i := 0; i < positional_operand_count; i += 1 {
		ordered_operands[i] = positional_operands[i]
		visited[i] = true
	}

	variadic_operands := positional_operands[positional_operand_count:len(
		positional_operands,
	)]

	named_variadic_param := false

	if len(named_operands^) != 0 {
		assert(len(ce.split_args.named) == len(named_operands^))
		for i in 0 ..< len(ce.split_args.named) {
			arg := ce.split_args.named[i]
			operand := named_operands^[i]

			if arg.kind != Ast_FieldValue {
				fmt.assertf(
					false,
					"expected '%s' got '%s'",
					ast_strings[Ast_FieldValue],
					ast_strings[arg.kind],
				)
			}
			fv := &arg.FieldValue
			if fv.field.kind != Ast_Ident {
				if show_error {
					expr_str := expr_to_string(fv.field)
					error(
						arg,
						"Invalid parameter name '%s' in procedure call",
						strings.to_string(expr_str),
					)
					gb_string_free(expr_str)
				}
				err = CallArgumentError_InvalidFieldValue
				continue
			}
			name := fv.field.Ident.token.string
			param_index := lookup_procedure_parameter(pt, name)
			if param_index < 0 {
				if show_error {
					error(arg, "No parameter named '%s' for this procedure type", name)
				}
				err = CallArgumentError_ParameterNotFound
				continue
			}
			if pt.variadic && param_index == int(pt.variadic_index) {
				named_variadic_param = true
			}
			if visited[param_index] {
				if show_error {
					error(arg, "Duplicate parameter '%s' in procedure call", name)
				}
				err = CallArgumentError_DuplicateParameter
				continue
			}

			visited[param_index] = true
			ordered_operands[param_index] = operand
			if show_error {
				add_semantic_ident(
					c.info,
					fv.field,
					pt.params.Tuple.variables[param_index],
					false,
				)
			}
		}
	}

	dummy_argument_count: int
	actually_variadic := false

	if variadic {
		if visited[pt.variadic_index] {
			if positional_operand_count < len(positional_operands) {
				if show_error {
					name := pt.params.Tuple.variables[pt.variadic_index].token.string
					error(
						call,
						"Variadic parameters already handled with a named argument '%s' in procedure call",
						name,
					)
				}
				err = CallArgumentError_DuplicateParameter
			}
		} else {
			visited[pt.variadic_index] = true

			variadic_operand := &ordered_operands[pt.variadic_index]

			if vari_expand {
				if len(variadic_operands) == 0 {
					error(call, "'..' in the wrong position")
				} else {
					assert(len(variadic_operands) != 0)
					variadic_operand^ = variadic_operands[0]
					variadic_operand.type = default_type(variadic_operand.type)
					actually_variadic = true
				}
			} else {
				f := Ast_file(call)

				// HACK(bill): this is an awful hack
				o: Operand
				o.mode = Addressing_Value
				o.expr = ast_ident(f, make_token_ident("nil"))
				o.expr.Ident.token.pos = ast_token(call).pos
				if len(variadic_operands) != 0 {
					actually_variadic = true
					o.expr.Ident.token.pos = ast_token(variadic_operands[0].expr).pos

					vt := pt.params.Tuple.variables[pt.variadic_index]
					o.type = vt.type
					if is_type_polymorphic(vt.type) {
						// NOTE(bill): The arguments determine a polymorphic element type, e.g. the `E` of `proc(args: ..$E)`.
						if elem := polymorphic_variadic_element_hint(variadic_operands);
						   elem != nil {
							o.type = alloc_type_slice(elem)
						}
					}
				} else {
					dummy_argument_count += 1
					o.type = t_untyped_nil
				}
				variadic_operand^ = o
			}
		}
	}

	for i := 0; i < int(pt.param_count); i += 1 {
		if visited[i] {
			continue
		}
		e := pt.params.Tuple.variables[i]
		context_allocator_error := false
		if e.kind == Entity_Variable {
			if e.Variable.param_value.kind != ParameterValue_Invalid {
				if ast_file_vet_explicit_allocators(c.file) && !checking_proc_group {
					// NOTE(lucas): check if we are trying to default to context.allocator or context.temp_allocator
					if e.Variable.param_value.original_ast_expr.kind ==
					   Ast_SelectorExpr {
						expr := &e.Variable.param_value.original_ast_expr.SelectorExpr.expr
						selector := &e.Variable.param_value.original_ast_expr.SelectorExpr.selector
						if expr^.kind == Ast_Implicit &&
						   expr^.Implicit.string == "context" &&
						   selector^.kind == Ast_Ident &&
						   (selector^.Ident.token.string == "allocator" ||
								   selector^.Ident.token.string == "temp_allocator") {
							context_allocator_error = true
						}
					}
				}

				if !context_allocator_error {
					if is_type_polymorphic(e.type) &&
					   e.Variable.param_value.kind == ParameterValue_Constant {
						// NOTE(bill): The parameter type is still polymorphic, so a constant default (e.g. `y: T = 0`) cannot be typed as '$T' here.
						// Defer it like an untyped argument: determination resolves the parameter from the other arguments, then the default
						// is taken from the instantiated procedure's parameter, which was checked in the callee's scope against the concrete type.
						ordered_operands[i].mode = Addressing_Invalid
						ordered_operands[i].type = t_invalid
						ordered_operands[i].expr = e.Variable.param_value.original_ast_expr
						ordered_operands[i].deferred_untyped_arg = true
					} else {
						ordered_operands[i].mode = Addressing_Value
						ordered_operands[i].type = e.type
						if e.Variable.param_value.kind == ParameterValue_Nil {
							ordered_operands[i].type = t_untyped_nil
						}
						if e.Variable.param_value.kind == ParameterValue_Constant {
							// so a `#const` parameter accepts its own default
							ordered_operands[i].mode = Addressing_Constant
							ordered_operands[i].value = e.Variable.param_value.value
						}
						ordered_operands[i].expr = e.Variable.param_value.original_ast_expr
					}

					dummy_argument_count += 1
					score += assign_score_function(1)
					continue
				}
			}
		}

		if show_error {
			if context_allocator_error {
				str := type_to_string(e.type)
				error(
					call,
					"Parameter '%s' of type '%s' must be explicitly provided in procedure call",
					e.token.string,
					strings.to_string(str),
				)
				gb_string_free(str)
			} else if e.kind == Entity_TypeName {
				error(
					call,
					"Type parameter '%s' is missing in procedure call",
					e.token.string,
				)
			} else if e.kind == Entity_Constant &&
			   e.Constant.value.kind != ExactValue_Invalid {
				// Ignore
			} else {
				str := type_to_string(e.type)
				error(
					call,
					"Parameter '%s' of type '%s' is missing in procedure call",
					e.token.string,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}
		err = CallArgumentError_ParameterMissing
	}

	eval_param_and_score :: proc(
		c: ^CheckerContext,
		o: ^Operand,
		param_type: ^Type,
		err: ^CallArgumentError,
		param_is_variadic: bool,
		e: ^Entity,
		show_error: bool,
	) -> i64 {
		allow_array_programming := !(e != nil &&
			(sync.atomic_load(&e.flags) & EntityFlag_NoBroadcast) != 0)
		// NOTE(bill): If the parameter type is still polymorphic here, the callee was not instantiated for this call (e.g. a disabled polymorphic proc, whose body is elided).
		// A polymorphic '$T' gives an untyped argument nothing concrete to convert to, so default it to its own type rather than reporting a nonsense "cannot convert untyped value to '$T'".
		if show_error &&
		   is_type_polymorphic(param_type) &&
		   o.mode != Addressing_Invalid &&
		   is_type_untyped(o.type) {
			dt := default_type(o.type)
			if dt != nil && is_type_typed(dt) {
				update_untyped_expr_type(c, o.expr, dt, true)
				o.type = dt
			}
		}
		s: i64
		if !check_is_assignable_to_with_score(
			c,
			o,
			param_type,
			&s,
			param_is_variadic,
			allow_array_programming,
		) {
			ok := false
			if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_AnyInt) != 0 {
				if o.mode != Addressing_Type &&
				   is_type_integer(param_type) &&
				   (is_type_integer(o.type) || is_type_enum(o.type)) {
					if o.mode == Addressing_Constant {
						// constants have to fit the parameter
						ok = check_representable_as_constant(
							c,
							o.value,
							param_type,
							&o.value,
						)
					} else {
						ok = check_is_castable_to(c, o, param_type)
					}
				}
			}
			if !allow_array_programming &&
			   check_is_assignable_to_with_score(
				   c,
				   o,
				   param_type,
				   nil,
				   param_is_variadic,
				   !allow_array_programming,
			   ) {
				if show_error {
					error(
						o.expr,
						"'#no_broadcast' disallows automatic broadcasting a value across all elements of an array-like type in a procedure argument",
					)
				}
			}
			if ok {
				s = assign_score_function(MAXIMUM_TYPE_DISTANCE)
			} else {
				if show_error {
					check_assignment(c, o, param_type, "procedure argument")
				}
				err^ = CallArgumentError_WrongTypes
			}
		} else if show_error {
			check_assignment(c, o, param_type, "procedure argument")
		}

		if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_ConstInput) != 0 {
			if o.mode != Addressing_Constant {
				if show_error {
					error(
						o.expr,
						"Expected a constant value for the argument '%s'",
						e.token.string,
					)
				}
				err^ = CallArgumentError_NoneConstantParameter
			}
		}

		// an `asm` template's `$` parameter is encoded as an immediate, so only a constant can reach it
		if e != nil &&
		   e.kind == Entity_Variable &&
		   (sync.atomic_load(&e.flags) & EntityFlag_PolyConst) != 0 {
			if o.mode != Addressing_Constant {
				if show_error {
					str := expr_to_string(o.expr)
					error(
						o.expr,
						"Expected a constant value for the '$' immediate '%s', got %s",
						e.token.string,
						strings.to_string(str),
					)
					gb_string_free(str)
				}
				err^ = CallArgumentError_NoneConstantParameter
			}
		}

		if e != nil && e.kind == Entity_Constant && is_type_proc(e.type) {
			ok := false
			if o.mode == Addressing_Constant {
				ok = true
			} else if o.value.kind == ExactValue_Procedure {
				ok = true
			}

			if !ok {
				if show_error {
					error(
						o.expr,
						"Expected a constant procedure value for the argument '%s'",
						e.token.string,
					)
				}
				err^ = CallArgumentError_NoneConstantParameter
			}
		}

		if err^ == CallArgumentError_None && is_type_any(param_type) {
			add_type_info_type(c, o.type)
		}
		if o.mode == Addressing_Type && is_type_typeid(param_type) {
			add_type_info_type(c, o.type)
			add_type_and_value(
				c,
				o.expr,
				Addressing_Value,
				param_type,
				exact_value_typeid(o.type),
			)
		} else if show_error && is_type_untyped(o.type) {
			update_untyped_expr_type(c, o.expr, param_type, true)
		}

		return s
	}

	if len(ordered_operands) == 0 && param_count_excluding_defaults == 0 {
		err = CallArgumentError_None

		if variadic {
			assert(pt.params != nil && len(pt.params.Tuple.variables) > 0)
			t := pt.params.Tuple.variables[0].type
			if is_type_polymorphic(t) {
				if show_error {
					error(
						call,
						"Ambiguous call to a polymorphic variadic procedure with no variadic input",
					)
				}
				err = CallArgumentError_AmbiguousPolymorphicVariadic
			}
		}
	} else {
		if pt.is_polymorphic &&
		   !pt.is_poly_specialized &&
		   err == CallArgumentError_None {
			poly_proc_data: PolyProcData
			if find_or_generate_polymorphic_procedure_from_parameters(
				c,
				entity,
				&ordered_operands,
				call,
				&poly_proc_data,
			) {
				gen_entity = poly_proc_data.gen_entity
				bound_by_later_arg = poly_proc_data.bound_by_later_arg
				gept := base_type(proc_entity_full_type(gen_entity))
				assert(is_type_proc(gept))
				final_proc_type = proc_entity_full_type(gen_entity)
				pt = &gept.Proc

			} else {
				err = CallArgumentError_WrongTypes
			}
		}

		for i := 0; i < int(pt.param_count); i += 1 {
			o := &ordered_operands[i]
			param := pt.params.Tuple.variables[i]
			if o.deferred_untyped_arg &&
			   !visited[i] &&
			   param.kind == Entity_Variable &&
			   !is_type_polymorphic(param.type) {
				o.deferred_untyped_arg = false
				o.mode = Addressing_Value
				o.type = param.type
				o.expr = param.Variable.param_value.original_ast_expr
				#partial switch param.Variable.param_value.kind {
				case ParameterValue_Nil:
					o.type = t_untyped_nil
				case ParameterValue_Constant:
					o.mode = Addressing_Constant
					o.value = param.Variable.param_value.value
				case ParameterValue_Invalid:
					o.mode = Addressing_Invalid
					err = CallArgumentError_WrongTypes
				}
			}
			if o.deferred_untyped_arg {
				materialize_deferred_untyped_arg(c, o, param.type, show_error)
				if o.mode == Addressing_Invalid {
					err = CallArgumentError_WrongTypes
				}
			}
			if o.mode == Addressing_Invalid {
				continue
			}

			e := pt.params.Tuple.variables[i]
			param_is_variadic := pt.variadic && int(pt.variadic_index) == i

			if e.kind == Entity_TypeName {
				assert(pt.is_polymorphic)
				if o.mode != Addressing_Type {
					if show_error {
						error(
							o.expr,
							"Expected a type for the argument '%s'",
							e.token.string,
						)
					}
					err = CallArgumentError_WrongTypes
				}
				if are_types_identical(e.type, o.type) {
					score += assign_score_function(1)
				} else {
					score += assign_score_function(MAXIMUM_TYPE_DISTANCE)
				}
				continue
			}

			if param_is_variadic {
				if !named_variadic_param {
					continue
				}
			}
			score += eval_param_and_score(c, o, e.type, &err, false, e, show_error)
		}
	}

	if variadic {
		var_entity := pt.params.Tuple.variables[pt.variadic_index]
		slice := var_entity.type
		assert(is_type_slice(slice))
		elem := base_type(slice).Slice.elem
		t := elem

		// NOTE(bill): The arguments are not checked against an element type that is still polymorphic.
		element_determined := !is_type_polymorphic(t)
		if !element_determined {
			if show_error {
				begin_error_block()
				defer end_error_block()
				elem_str := type_to_string(elem)
				name := var_entity.token.string
				if len(variadic_operands) == 0 {
					error(
						call,
						"Cannot infer the polymorphic type '%s' of the variadic parameter '%s' without an argument for it",
						strings.to_string(elem_str),
						name,
					)
					error_line(
						"\tSuggestion: Pass a typed argument, or a typed slice with '..', e.g. '..[]T{}'\n",
					)
				} else {
					first := &variadic_operands[0]
					passed_a_type := first.mode == Addressing_Type
					set_caret_label(
						passed_a_type ? "a type, not a value" : "untyped; its type cannot be determined here",
					)
					error(
						first.expr,
						"Cannot infer the polymorphic type '%s' of the variadic parameter '%s' from its arguments",
						strings.to_string(elem_str),
						name,
					)
					if passed_a_type {
						type_str := expr_to_string(first.expr)
						error_line(
							"\tSuggestion: Pass a value of the type, e.g. '%s{}'\n",
							strings.to_string(type_str),
						)
						gb_string_free(type_str)
					} else {
						error_line(
							"\tSuggestion: Give one of the arguments a type, e.g. 'T(x)' or 'T{...}'\n",
						)
					}
				}
				gb_string_free(elem_str)
			}
			err = CallArgumentError_AmbiguousPolymorphicVariadic
		}

		for operand_index := 0;
		    element_determined && operand_index < len(variadic_operands);
		    operand_index += 1 {
			o := &variadic_operands[operand_index]
			deferred_local: Operand
			if o.deferred_untyped_arg {
				// `variadic_operands` aliases the shared operand buffer reused across candidates, so
				// resolve into a local copy rather than mutating it in place.
				deferred_local = o^
				materialize_deferred_untyped_arg(
					c,
					&deferred_local,
					vari_expand ? slice : elem,
					show_error,
				)
				o = &deferred_local
				if o.mode == Addressing_Invalid {
					err = CallArgumentError_WrongTypes
				}
			}
			if vari_expand {
				t = slice
				if operand_index > 0 {
					if show_error {
						error(
							o.expr,
							"'..' in a variadic procedure can only have one variadic argument at the end",
						)
					}
					if data != nil {
						// A synthesised default argument is not evidence of a better match: it
						// contributes assign_score_function(1) as a dummy bonus and is then scored
						// again as a perfect-match argument. Discount both, plus 1 to break the
						// resulting tie, so an exact-arity overload wins.
						score -=
							i64(dummy_argument_count) *
							(assign_score_function(0) + assign_score_function(1) + 1)
						data.score = score
						data.result_type = final_proc_type.Proc.results
						data.gen_entity = gen_entity
					}
					return CallArgumentError_MultipleVariadicExpand
				}
			} else if o.mode != Addressing_Invalid && o.mode != Addressing_Type {
				embedded := check_using_subtype_value_cut(o.type, t)
				if embedded != nil {
					if show_error {
						elem_str := type_to_string(t)
						param_str := gb_string_make(heap_allocator(), "..")
						param_str = gb_string_append_length(
							param_str,
							raw_data(elem_str.buf),
							gb_string_length(elem_str),
						)
						where_str := gb_string_make(
							heap_allocator(),
							"variadic parameter '",
						)
						where_str = gb_string_append_length(
							where_str,
							raw_data(var_entity.token.string),
							len(var_entity.token.string),
						)
						where_str = gb_string_appendc(where_str, "'")
						where_ := strings.to_string(where_str)
						error_using_subtype_value_cut(
							o.expr,
							o.type,
							t,
							embedded,
							"argument",
							where_,
							cstring(raw_data(param_str.buf)),
						)
						gb_string_free(where_str)
						gb_string_free(param_str)
						gb_string_free(elem_str)
					}
					err = CallArgumentError_WrongTypes
					continue
				}
			}
			score += eval_param_and_score(
				c,
				o,
				t,
				&err,
				true,
				var_entity,
				show_error,
			)
		}

		if element_determined && !vari_expand && len(variadic_operands) != 0 {
			// NOTE(bill, 2024-07-14): minimize the stack usage for variadic parameters with the backing array
			if c.decl != nil && c.decl.proc_ != nil {
				poly_dep_capture_unreplayable(c)
				found := false
				for &vr in c.decl.proc_.variadic_reuses {
					if are_types_identical(slice, vr.slice_type) {
						vr.max_count = max(vr.max_count, i64(len(variadic_operands)))
						found = true
						break
					}
				}
				if !found {
					append(
						&c.decl.proc_.variadic_reuses,
						VariadicReuseData{slice, i64(len(variadic_operands))},
					)
				}
			}
		}
	}

	if data != nil {
		// A synthesised default argument is not evidence of a better match: it
		// contributes assign_score_function(1) as a dummy bonus and is then scored
		// again as a perfect-match argument. Discount both, plus 1 to break the
		// resulting tie, so an exact-arity overload wins.
		score -=
			i64(dummy_argument_count) *
			(assign_score_function(0) + assign_score_function(1) + 1)
		data.score = score
		data.result_type = final_proc_type.Proc.results
		data.gen_entity = gen_entity
		data.bound_by_later_arg = bound_by_later_arg

		proc_lit: ^Ast
		if AstTypeAndValue_value(&ce.proc_.tav)^.kind == ExactValue_Procedure {
			vp := unparen_expr(AstTypeAndValue_value(&ce.proc_.tav)^.value_procedure)
			if vp != nil && vp.kind == Ast_ProcLit {
				proc_lit = vp
			}
		}
		if proc_lit == nil {
			add_type_and_value(c, ce.proc_, Addressing_Value, final_proc_type, {})
		}
	}

	return err
}

is_call_expr_field_value :: proc(ce: ^AstCallExpr) -> bool {
	assert(ce != nil)
	if len(ce.args) == 0 {return false}
	return ce.args[0].kind == Ast_FieldValue
}

populate_proc_parameter_list :: proc(
	c: ^CheckerContext,
	proc_type: ^Type,
	lhs_count_: ^int,
) -> ^^Entity {
	lhs: [^]^Entity
	lhs_count := -1
	if proc_type == nil || proc_type == t_invalid {return nil}
	assert(is_type_proc(proc_type))
	pt := &base_type(proc_type).Proc
	if !pt.is_polymorphic || pt.is_poly_specialized {
		if pt.params != nil {
			lhs = raw_data(pt.params.Tuple.variables)
			lhs_count = len(pt.params.Tuple.variables)
		}
	} else {
		// NOTE(bill): Create 'lhs' list in order to ignore parameters which are polymorphic
		if pt.params == nil {
			lhs_count = 0
		} else {
			lhs_count = len(pt.params.Tuple.variables)
		}
		lhs = permanent_alloc_array(^Entity, lhs_count)
		for i in 0 ..< lhs_count {
			e := pt.params.Tuple.variables[i]
			if !is_type_polymorphic(e.type) {lhs[i] = e}
		}
	}
	if lhs_count_ != nil {lhs_count_^ = lhs_count}
	return cast(^^Entity)lhs
}

evaluate_where_clauses :: proc(
	ctx: ^CheckerContext,
	call_expr: ^Ast,
	scope: ^Scope,
	clauses: ^[]^Ast,
	print_err: bool,
) -> bool {
	if clauses != nil {
		for clause in clauses^ {
			o: Operand
			check_expr(ctx, &o, clause)
			if o.mode != Addressing_Constant {
				if print_err {error(clause, "'where' clauses expect a constant boolean evaluation")}
				if print_err &&
				   call_expr != nil {error(call_expr, "at caller location")}
				return false
			} else if o.value.kind != ExactValue_Bool {
				if print_err {error(clause, "'where' clauses expect a constant boolean evaluation")}
				if print_err &&
				   call_expr != nil {error(call_expr, "at caller location")}
				return false
			} else if !o.value.value_bool {
				if print_err {
					begin_error_block()
					defer end_error_block()
					str := expr_to_string(clause)
					error(
						clause,
						"'where' clause evaluated to false:\n\t%s",
						strings.to_string(str),
					)
					gb_string_free(str)
					if scope != nil {
						print_count := 0
						it := scope_map_begin(&scope.elements)
						end := scope_map_end(&scope.elements)
						for !ScopeMapIterator_operator_equal(&it, end) {
							entry := ScopeMapIterator_operator_cast(&it)
							e := entry[0].value
							#partial switch e.kind {
							case Entity_TypeName:
								// NOTE: the leading "  " is required; a genuinely empty line
								// terminates the error message when it is printed.
								if print_count ==
								   0 {error_line("  \n\tWith the following definitions:\n")}
								str := type_to_string(e.type)
								error_line(
									"\t\t%s :: %s;\n",
									e.token.string,
									strings.to_string(str),
								)
								gb_string_free(str)
								print_count += 1
							case Entity_Constant:
								if print_count ==
								   0 {error_line("  \n\tWith the following definitions:\n")}
								str := exact_value_to_string(e.Constant.value)
								if is_type_untyped(e.type) {
									error_line(
										"\t\t%s :: %s;\n",
										e.token.string,
										strings.to_string(str),
									)
								} else {
									t := type_to_string(e.type)
									error_line(
										"\t\t%s : %s : %s;\n",
										e.token.string,
										strings.to_string(t),
										strings.to_string(str),
									)
									gb_string_free(t)
								}
								gb_string_free(str)
								print_count += 1
							}
							ScopeMapIterator_operator_increment(&it)
						}
					}
					if call_expr != nil {
						pos := ast_token(call_expr).pos
						error_line("%s at caller location\n", token_pos_to_string(pos))
					}
				}
				return false
			}
			if ast_file_vet_style(ctx.file) {
				c := unparen_expr(clause)
				if c.kind == Ast_BinaryExpr && c.BinaryExpr.op.kind == Token_CmpAnd {
					begin_error_block()
					defer end_error_block()
					error(
						c,
						"Prefer to separate 'where' clauses with a comma rather than '&&'",
					)
					x := expr_to_string(c.BinaryExpr.left)
					y := expr_to_string(c.BinaryExpr.right)
					error_line(
						"\tSuggestion: '%s, %s'\n",
						strings.to_string(x),
						strings.to_string(y),
					)
					gb_string_free(y)
					gb_string_free(x)
				}
			}
		}
	}
	return true
}

check_named_arguments :: proc(
	c: ^CheckerContext,
	type_: ^Type,
	named_args: []^Ast,
	named_operands: ^[dynamic]Operand,
	show_error: bool,
) -> bool {
	success := true
	type_ := base_type(type_)
	if len(named_args) > 0 {
		pt: ^TypeProc
		if is_type_proc(type_) {pt = &type_.Proc}
		for arg in named_args {
			if arg.kind != Ast_FieldValue {
				if show_error {error(arg, "Expected a 'field = value'")}
				return false
			}
			fv := &arg.FieldValue
			if fv.field.kind != Ast_Ident {
				if show_error {
					expr_str := expr_to_string(fv.field)
					error(
						arg,
						"Invalid parameter name '%s' in procedure call",
						strings.to_string(expr_str),
					)
					gb_string_free(expr_str)
				}
				success = false
				continue
			}
			key := fv.field.Ident.token.string
			value := fv.value
			type_hint: ^Type
			if pt != nil {
				param_index := lookup_procedure_parameter(pt, key)
				if param_index < 0 {
					if show_error {error(value, "No parameter named '%s' for this procedure type", key)}
					success = false
					continue
				}
				e := pt.params.Tuple.variables[param_index]
				if !is_type_polymorphic(e.type) {type_hint = e.type}
			}
			o: Operand
			if pt != nil &&
			   pt.is_polymorphic &&
			   type_hint == nil &&
			   arg_is_deferrable_untyped_expr(value) {
				// Defer: resolved from the poly parameter's type later (see the positional path).
				o.mode = Addressing_Invalid
				o.type = t_invalid
				o.expr = value
				o.deferred_untyped_arg = true
				append(named_operands, o)
				continue
			}
			check_expr_with_type_hint(c, &o, value, type_hint)
			if o.mode == Addressing_Invalid {success = false}
			append(named_operands, o)
		}
	}
	return success
}

check_call_arguments_single :: proc(
	c: ^CheckerContext,
	call: ^Ast,
	operand: ^Operand,
	e: ^Entity,
	proc_type: ^Type,
	positional_operands: ^[dynamic]Operand,
	named_operands: ^[dynamic]Operand,
	show_error_mode: CallArgumentErrorMode,
	data: ^CallArgumentData,
	checking_proc_group: bool,
) -> bool {
	e := e
	proc_type := proc_type
	return_on_failure := show_error_mode == .NoErrors
	callee := unparen_expr(operand.expr)
	ident := callee
	for ident.kind == Ast_SelectorExpr {
		s := ident.SelectorExpr.selector
		ident = s
	}
	if e == nil {
		e = entity_of_node(ident)
		if e != nil {proc_type = e.type}
	}
	assert(proc_type != nil)
	checked_type := proc_type
	proc_type = base_type(proc_type)
	if proc_type == t_invalid {return false}
	assert(proc_type.kind == Type_Proc)
	err := check_call_arguments_internal(
		c,
		call,
		e,
		proc_type,
		positional_operands^,
		named_operands,
		show_error_mode,
		data,
		checking_proc_group,
	)
	if return_on_failure && err != CallArgumentError_None {return false}
	entity_to_use := data.gen_entity != nil ? data.gen_entity : e
	if !return_on_failure && entity_to_use != nil {
		// a specializing call's arguments include its constant parameters
		callee_type := entity_to_use.type
		if data.gen_entity != nil {
			callee_type = proc_entity_full_type(data.gen_entity)
		} else if proc_type.Proc.is_poly_specialized {
			callee_type = checked_type
		}
		add_entity_use(c, ident, entity_to_use)
		update_untyped_expr_type(c, operand.expr, callee_type, true)
		add_type_and_value(
			c,
			operand.expr,
			operand.mode,
			callee_type,
			operand.value,
		)
		if callee != operand.expr {
			// e.g. `(foo)(x)`, as the backend calls through the unparenthesized callee
			add_type_and_value(c, callee, operand.mode, callee_type, operand.value)
		}
	}
	if data.gen_entity != nil {
		e := data.gen_entity
		decl := data.gen_entity.decl_info
		ctx := c^
		ctx.scope = decl.scope
		ctx.decl = decl
		ctx.proc_name = e.token.string
		ctx.curr_proc_decl = decl
		ctx.curr_proc_sig = e.type
		assert(decl.proc_lit.kind == Ast_ProcLit)
		ok := evaluate_where_clauses(
			&ctx,
			call,
			decl.scope,
			&decl.proc_lit.ProcLit.where_clauses,
			!return_on_failure,
		)
		if return_on_failure {
			if !ok {return false}
		} else {
			sync.atomic_store(&decl.where_clauses_evaluated, true)
			if is_type_proc(data.gen_entity.type) {
				t := base_type(entity_to_use.type)
				data.result_type = t.Proc.results
			}
		}
	}
	return true
}

check_call_arguments_proc_group :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
) -> CallArgumentData {
	ce := &call.CallExpr
	if call.kind != Ast_CallExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}
	assert(ce.split_args != nil)

	positional_args := &ce.split_args.positional
	named_args := &ce.split_args.named

	data: CallArgumentData
	data.result_type = t_invalid

	assert(operand.mode == Addressing_ProcGroup)
	procs := proc_group_entities_cloned(c, operand^)

	if len(procs) > 1 {
		max_arg_count := len(positional_args^) + len(named_args^)
		for arg in positional_args^ {
			// NOTE(bill): The only thing that may have multiple values
			// will be a call expression (assuming `or_return` and `()` will be stripped)
			arg := strip_or_return_expr(arg)
			if arg != nil && arg.kind == Ast_CallExpr {
				max_arg_count = max(int)
				break
			}
		}
		if max_arg_count != max(int) {
			for arg in named_args^ {
				// NOTE(bill): The only thing that may have multiple values
				// will be a call expression (assuming `or_return` and `()` will be stripped)
				if arg.kind == Ast_FieldValue {
					arg := strip_or_return_expr(arg.FieldValue.value)
					if arg != nil && arg.kind == Ast_CallExpr {
						max_arg_count = max(int)
						break
					}
				}
			}
		}

		// ignore named arguments first
		for arg in named_args^ {
			if arg.kind != Ast_FieldValue {
				continue
			}
			fv := &arg.FieldValue
			if arg.kind != Ast_FieldValue {
				fmt.assertf(
					false,
					"expected '%s' got '%s'",
					ast_strings[Ast_FieldValue],
					ast_strings[arg.kind],
				)
			}
			if fv.field.kind != Ast_Ident {
				continue
			}
			key := fv.field.Ident.token.string
			for proc_index := len(procs) - 1; proc_index >= 0; proc_index -= 1 {
				t := procs[proc_index].type
				if is_type_proc(t) {
					param_index := lookup_procedure_parameter(t, key)
					if param_index < 0 {
						unordered_remove(&procs, proc_index)
					}
				}
			}
		}

		if len(procs) == 0 {
			// if any of the named arguments are wrong, the `procs` will be empty
			// just start from scratch
			delete(procs)
			procs = proc_group_entities_cloned(c, operand^)
		}

		// filter by positional argument length
		for proc_index := 0; proc_index < len(procs); {
			proc_ := procs[proc_index]
			pt := base_type(proc_.type)
			if !(pt != nil && is_type_proc(pt)) {
				proc_index += 1
				continue
			}

			param_count := 0
			param_count_excluding_defaults :=
				get_procedure_param_count_excluding_defaults(pt, &param_count)

			if param_count_excluding_defaults > max_arg_count {
				unordered_remove(&procs, proc_index)
				continue
			}
			if !pt.Proc.variadic &&
			   max_arg_count != max(int) &&
			   param_count < max_arg_count {
				unordered_remove(&procs, proc_index)
				continue
			}
			proc_index += 1
		}
	}

	lhs: ^^Entity
	lhs_count := -1
	variadic_index: i32 = -1

	// Nothing allocated here outlives the call. Passing the outer temporary
	// allocator makes a nested group take the other scratch arena, so growing
	// a container of the enclosing group never lands in memory this scope frees.
	context.temp_allocator, _ = host.scratch_begin(context.temp_allocator)

	positional_operands := make([dynamic]Operand, 0, 0, temporary_allocator())
	named_operands := make([dynamic]Operand, 0, 0, temporary_allocator())

	if len(procs) == 1 {
		e := procs[0]
		pt := base_type(e.type)
		if pt != nil && is_type_proc(pt) {
			lhs = populate_proc_parameter_list(c, pt, &lhs_count)
			if pt.Proc.variadic {
				variadic_index = pt.Proc.variadic_index
			}
		}
		check_unpack_arguments(
			c,
			lhs,
			lhs_count,
			&positional_operands,
			positional_args^,
			UnpackFlag_DeferUntypedArg,
			int(variadic_index),
		)

		if check_named_arguments(c, e.type, named_args^, &named_operands, true) {
			check_call_arguments_single(
				c,
				call,
				operand,
				e,
				e.type,
				&positional_operands,
				&named_operands,
				CallArgumentErrorMode.ShowErrors,
				&data,
				false,
			)
		}
		return data
	}

	{
		// NOTE(bill, 2019-07-13): This code is used to improve the type inference for procedure groups
		// where the same positional parameter has the same type value (and ellipsis)
		proc_arg_count := -1
		for p in procs {
			pt := base_type(p.type)
			if pt != nil && is_type_proc(pt) {
				if proc_arg_count < 0 {
					proc_arg_count = int(pt.Proc.param_count)
				} else {
					proc_arg_count = min(proc_arg_count, int(pt.Proc.param_count))
				}
			}
		}

		if proc_arg_count >= 0 {
			lhs_count = proc_arg_count
			if lhs_count > 0 {
				lhs = cast(^^Entity)temporary_alloc_array(^Entity, lhs_count)
				for param_index in 0 ..< lhs_count {
					e: ^Entity
					for p in procs {
						pt := base_type(p.type)
						if !(pt != nil && is_type_proc(pt)) {
							continue
						}

						if e == nil {
							e = pt.Proc.params.Tuple.variables[param_index]
						} else {
							f := pt.Proc.params.Tuple.variables[param_index]
							if e == f {
								continue
							}
							if are_types_identical(e.type, f.type) {
								ee := (sync.atomic_load(&e.flags) & EntityFlag_Ellipsis) != 0
								fe := (sync.atomic_load(&f.flags) & EntityFlag_Ellipsis) != 0
								if ee == fe {
									continue
								}
							}
							// NOTE(bill): Entities are not close enough to be used
							e = nil
							break
						}
					}
					([^]^Entity)(lhs)[param_index] = e
				}

				for p in procs {
					pt := base_type(p.type)
					if !(pt != nil && is_type_proc(pt)) {
						continue
					}

					if pt.Proc.is_polymorphic {
						if variadic_index == -1 {
							variadic_index = pt.Proc.variadic_index
						} else if variadic_index != pt.Proc.variadic_index {
							variadic_index = -1
							break
						}
					} else {
						variadic_index = -1
						break
					}
				}
			}
		}
	}

	check_unpack_arguments(
		c,
		lhs,
		lhs_count,
		&positional_operands,
		positional_args^,
		UnpackFlag_DeferUntypedArg,
		int(variadic_index),
	)

	for i in 0 ..< len(named_args^) {
		arg := named_args^[i]
		if arg.kind != Ast_FieldValue {
			error(arg, "Expected a 'field = value'")
			return data
		}
		fv := &arg.FieldValue
		if arg.kind != Ast_FieldValue {
			fmt.assertf(
				false,
				"expected '%s' got '%s'",
				ast_strings[Ast_FieldValue],
				ast_strings[arg.kind],
			)
		}
		if fv.field.kind != Ast_Ident {
			expr_str := expr_to_string(fv.field)
			error(
				arg,
				"Invalid parameter name '%s' in procedure call",
				strings.to_string(expr_str),
			)
			gb_string_free(expr_str)
			return data
		}
		key := fv.field.Ident.token.string
		value := fv.value

		type_hint: ^Type

		for lhs_idx in 0 ..< lhs_count {
			e := ([^]^Entity)(lhs)[lhs_idx]
			if e != nil && e.token.string == key && !is_type_polymorphic(e.type) {
				type_hint = e.type
				break
			}
		}
		o: Operand
		if arg_is_deferrable_untyped_expr(value) &&
		   (type_hint == nil || is_type_polymorphic(type_hint)) {
			// Defer: resolved per candidate from each overload's parameter type (see the positional path).
			o.mode = Addressing_Invalid
			o.type = t_invalid
			o.expr = value
			o.deferred_untyped_arg = true
			append(&named_operands, o)
			continue
		}
		check_expr_with_type_hint(c, &o, value, type_hint)
		append(&named_operands, o)
	}

	valids := make(
		[dynamic]ValidIndexAndScore,
		0,
		len(procs),
		temporary_allocator(),
	)

	proc_entities := make(
		[dynamic]^Entity,
		0,
		len(procs) * 2 + 1,
		temporary_allocator(),
	)
	for proc_ in procs {
		append(&proc_entities, proc_)
	}

	max_matched_features: i32 = 0

	expr_name := expr_to_string(operand.expr)
	defer gb_string_free(expr_name)

	c.in_proc_group = true
	for i in 0 ..< len(procs) {
		p := procs[i]
		if (sync.atomic_load(&p.flags) & EntityFlag_Disabled) != 0 {
			continue
		}

		pt := base_type(p.type)
		if pt != nil && is_type_proc(pt) {
			data: CallArgumentData
			ctx := c^

			ctx.no_polymorphic_errors = true
			ctx.allow_polymorphic_types = is_type_polymorphic_or_specialized_proc(pt)
			ctx.hide_polymorphic_errors = true

			is_a_candidate := check_call_arguments_single(
				&ctx,
				call,
				operand,
				p,
				pt,
				&positional_operands,
				&named_operands,
				CallArgumentErrorMode.NoErrors,
				&data,
				true,
			)
			if !is_a_candidate {
				continue
			}
			index := i

			item: ValidIndexAndScore
			item.score = data.score
			item.bound_by_later_arg = data.bound_by_later_arg

			if data.gen_entity != nil {
				append(&proc_entities, data.gen_entity)
				index = len(proc_entities) - 1

				// Order candidates:
				//   value-polymorphic > concrete > specialized generic > unconstrained generic
				//
				// `proc($S: string)` specialises on a compile-time *value*
				// `proc(x: $T)` specialises on a *type* and is a fallback, so it should lose
				//  to an exact concrete overload
				// `proc(x: $T/[]$E)` constrains that type, so it is the closer of the two
				//
				// These are small tie-breaks on purpose: assign_score_function(1) is
				// ~a full perfect-match unit and would swamp argument match quality.
				has_polymorphic_constant := false
				has_specialized_generic := false
				if pt.Proc.params != nil {
					for param in pt.Proc.params.Tuple.variables {
						if param == nil {
							continue
						}
						if param.kind == Entity_Constant {
							has_polymorphic_constant = true
						}
						bt := base_type(param.type)
						if bt != nil &&
						   bt.kind == Type_Generic &&
						   bt.Generic.specialized != nil {
							has_specialized_generic = true
						}
					}
				}
				if has_polymorphic_constant {
					item.score += 2
				} else {
					item.score += has_specialized_generic ? -1 : -2
				}
			}

			max_matched_features = max(
				max_matched_features,
				matched_target_features(&pt.Proc),
			)

			item.index = index
			append(&valids, item)
		}
	}
	c.in_proc_group = false

	direct_count := 0
	for v in valids {
		if !v.bound_by_later_arg {
			index := direct_count
			direct_count += 1
			valids[index] = v
		}
	}
	if direct_count > 0 {
		resize(&valids, direct_count)
	}

	if max_matched_features > 0 {
		for i in 0 ..< len(valids) {
			// NOTE: A polymorphic candidate appends its instantiated entity to proc_entities above,
			// so valids[i].index can be >= procs.count.
			p := proc_entities[valids[i].index]
			t := base_type(p.type)
			assert(t.kind == Type_Proc)

			matched := matched_target_features(&t.Proc)
			valids[i].score += assign_score_function(
				i64(max_matched_features - matched),
			)
		}
	}

	if len(valids) > 1 {
		gb_sort(
			raw_data(valids),
			len(valids),
			size_of(ValidIndexAndScore),
			valid_index_and_score_cmp,
		)
		best_score := valids[0].score
		best_entity := proc_entities[valids[0].index]
		assert(best_entity != nil)
		for i := 1; i < len(valids); i += 1 {
			if best_score > valids[i].score {
				resize(&valids, i)
				break
			}
			if best_entity == proc_entities[valids[i].index] {
				resize(&valids, i)
				break
			}
		}
	}

	// auto print_argument_types = [&]() {
	// 	error_line("\tGiven argument types: (");
	// 	isize i = 0;
	// 	for (Operand const &o : positional_operands) {
	// 		if (i++ > 0) error_line(", ");
	// 		gbString type = type_to_string(o.type);
	// 		defer (gb_string_free(type));
	// 		error_line("%s", type);
	// 	}
	// 	for (Operand const &o : named_operands) {
	// 		if (i++ > 0) error_line(", ");

	// 		gbString type = type_to_string(o.type);
	// 		defer (gb_string_free(type));

	// 		if (i < ce->split_args->named.count) {
	// 			Ast *named_field = ce->split_args->named[i];
	// 			ast_node(fv, FieldValue, named_field);

	// 			gbString field = expr_to_string(fv->field);
	// 			defer (gb_string_free(field));

	// 			error_line("%s = %s", field, type);
	// 		} else {
	// 			error_line("%s", type);
	// 		}
	// 	}
	// 	error_line(")\n");
	// };

	// A deferred untyped argument has no type of its own yet; show the expression instead of 'invalid type'.
	operand_type_string :: proc(o: ^Operand) -> gbString {
		if o.deferred_untyped_arg {
			e := expr_to_string(o.expr)
			s := gb_string_append_fmt(
				gb_string_make(heap_allocator(), ""),
				"%s (untyped)",
				strings.to_string(e),
			)
			gb_string_free(e)
			return s
		}
		return type_to_string(o.type)
	}
	print_argument_types :: proc(
		ce: ^AstCallExpr,
		positional_operands, named_operands: []Operand,
	) {
		error_line("\tGiven argument types:\n")
		for &o in positional_operands {
			type := operand_type_string(&o)
			defer gb_string_free(type)
			error_line("\t • %s\n", strings.to_string(type))
		}
		for i in 0 ..< len(named_operands) {
			o := &named_operands[i]
			type := operand_type_string(o)
			defer gb_string_free(type)

			if i < len(ce.split_args.named) {
				named_field := ce.split_args.named[i]
				fv := &named_field.FieldValue
				if named_field.kind != Ast_FieldValue {
					fmt.assertf(
						false,
						"expected '%s' got '%s'",
						ast_strings[Ast_FieldValue],
						ast_strings[named_field.kind],
					)
				}

				field := expr_to_string(fv.field)
				defer gb_string_free(field)

				error_line(
					"\t • %s = %s\n",
					strings.to_string(field),
					strings.to_string(type),
				)
			} else {
				error_line("\t • %s\n", strings.to_string(type))
			}
		}
	}

	if len(valids) == 0 {
		begin_error_block()
		defer end_error_block()

		// element type of a container type, if any (dynamic array / slice / fixed(-capacity) array)
		container_elem :: proc(t: ^Type) -> ^Type {
			if t == nil {
				return nil
			}
			#partial switch t.kind {
			case Type_DynamicArray:
				return t.DynamicArray.elem
			case Type_FixedCapacityDynamicArray:
				return t.FixedCapacityDynamicArray.elem
			case Type_Slice:
				return t.Slice.elem
			case Type_Array:
				return t.Array.elem
			}
			return nil
		}
		// NOTE)(bill): resolved container base of a candidate's first parameter, through a pointer and a `$T/...`
		// constraint, e.g. `^$T/[dynamic]$E` -> the `[dynamic]$E` base type
		first_param_container_base :: proc(proc_: ^Entity) -> ^Type {
			if proc_ == nil {
				return nil
			}
			t := base_type(proc_.type)
			if t == nil || t.kind != Type_Proc || t.Proc.param_count == 0 {
				return nil
			}
			p0 := base_type(t.Proc.params.Tuple.variables[0].type)
			if p0.kind == Type_Pointer {
				p0 = base_type(p0.Pointer.elem)
			} else if p0.kind == Type_MultiPointer {
				p0 = base_type(p0.MultiPointer.elem)
			}
			for p0.kind == Type_Generic && p0.Generic.specialized != nil {
				p0 = base_type(p0.Generic.specialized)
			}
			return p0
		}

		if len(procs) == 0 {
			procs = proc_group_entities_cloned(c, operand^)
		}

		// NOTE(bill): Confident diagnosis:
		// A container-first call (e.g. `append`) where the container matches some overload but a later argument does not match the container's element type.
		// Only fire when an overload actually accepts this container kind, so an unrelated group (nothing close) still gets the generic message.
		// The relevant overloads are still listed below.
		diag_expr: ^Ast
		diag_index := -1
		diag_elem: ^Type
		diag_cont: ^Type
		diag_arg_type: gbString
		if len(positional_operands) >= 2 && positional_operands[0].type != nil {
			cont := base_type(type_deref(positional_operands[0].type))
			elem := container_elem(cont)
			container_matched := false
			if elem != nil && !is_type_polymorphic(elem) {
				for proc_ in procs {
					p0 := first_param_container_base(proc_)
					if p0 != nil && p0.kind == cont.kind {
						container_matched = true
						break
					}
				}
			}
			if container_matched {
				for i := 1; i < len(positional_operands); i += 1 {
					src := positional_operands[i]
					if src.deferred_untyped_arg ||
					   src.mode == Addressing_Invalid ||
					   src.type == nil {
						continue
					}
					// strict: no scalar broadcast, matching the `#no_broadcast` element parameter
					if check_is_assignable_to(c, &src, elem, false) {
						continue
					}
					diag_expr = src.expr
					diag_index = i
					diag_elem = elem
					diag_cont = cont
					diag_arg_type = type_to_string(src.type)
					break
				}
			}
		}

		// NOTE(bill): Missing `&`: a container argument passed by value where an overload wants a pointer
		// to it. Detected only when the element-mismatch diagnosis did not fire. The `&x` suggestion is
		// still printed below by the existing try-address block.
		addr_expr: ^Ast
		addr_index := -1
		if diag_expr == nil {
			for proc_ in procs {
				t := base_type(proc_.type)
				if t == nil || t.kind != Type_Proc || t.Proc.params == nil {
					continue
				}
				n := min(int(t.Proc.param_count), len(positional_operands))
				for i in 0 ..< n {
					src := positional_operands[i]
					if src.deferred_untyped_arg ||
					   src.mode == Addressing_Invalid ||
					   src.type == nil {
						continue
					}
					dst := t.Proc.params.Tuple.variables[i].type
					if check_is_assignable_to(c, &src, dst) {
						continue
					}
					if check_is_assignable_to(c, &src, type_deref(dst)) {
						addr_expr = src.expr
						addr_index = i
						break
					}
				}
				if addr_expr != nil {
					break
				}
			}
		}

		if diag_expr != nil {
			es := type_to_string(diag_elem)
			cs := type_to_string(diag_cont)
			label := gb_string_make(heap_allocator(), "")
			label = gb_string_append_fmt(
				label,
				"expected '%s', found '%s'",
				strings.to_string(es),
				strings.to_string(diag_arg_type),
			)
			set_caret_label(cstring(raw_data(label.buf)))
			// secondary span under the container argument, explaining where the element type comes from
			cont_expr := positional_operands[0].expr
			sec := gb_string_make(heap_allocator(), "")
			sec = gb_string_append_fmt(
				sec,
				"'%s', elements are '%s'",
				strings.to_string(cs),
				strings.to_string(es),
			)
			if cont_expr != nil {
				set_caret_secondary(
					ast_token(cont_expr).pos,
					ast_end_pos(cont_expr),
					cstring(raw_data(sec.buf)),
				)
			}
			error(
				diag_expr,
				"mismatched argument #%d in call to '%s'",
				diag_index + 1,
				strings.to_string(expr_name),
			)
			gb_string_free(sec)
			gb_string_free(label)
			gb_string_free(cs)
			gb_string_free(es)
			gb_string_free(diag_arg_type)
		} else if addr_expr != nil {
			src := positional_operands[addr_index]
			ft := type_to_string(src.type)
			ex := expr_to_string(src.expr)
			label := gb_string_make(heap_allocator(), "")
			label = gb_string_append_fmt(
				label,
				"expected '^%s', found '%s', pass '&%s'",
				strings.to_string(ft),
				strings.to_string(ft),
				strings.to_string(ex),
			)
			set_caret_label_vertical(cstring(raw_data(label.buf)))
			error(
				src.expr,
				"mismatched argument #%d in call to '%s'",
				addr_index + 1,
				strings.to_string(expr_name),
			)
			gb_string_free(label)
			gb_string_free(ex)
			gb_string_free(ft)
		} else {
			error(
				operand.expr,
				"No procedures or ambiguous call for procedure group '%s' that match with the given arguments",
				strings.to_string(expr_name),
			)
			if len(positional_operands) == 0 && len(named_operands) == 0 {
				error_line("\tNo given arguments\n")
			} else {
				print_argument_types(ce, positional_operands[:], named_operands[:])
			}
		}

		// Try to reduce the list further for `$T: typeid` like parameters
		possibly_ignore := temporary_alloc_array(bool, len(procs))
		possibly_ignore_set := 0

		if true {
			// NOTE(bill): This currently only checks for #soa types
			for i in 0 ..< len(procs) {
				proc_ := procs[i]
				t := base_type(proc_.type)
				if t == nil || t.kind != Type_Proc {
					continue
				}

				pt := &t.Proc
				if pt.param_count == 0 {
					continue
				}

				for j in 0 ..< len(pt.params.Tuple.variables) {
					v := pt.params.Tuple.variables[j]
					if v.kind != Entity_TypeName {
						continue
					}

					dst_t := base_type(v.type)
					for dst_t.kind == Type_Generic && dst_t.Generic.specialized != nil {
						dst_t = dst_t.Generic.specialized
					}

					if j >= len(positional_operands) {
						continue
					}
					o := &positional_operands[j]
					if o.mode != Addressing_Type {
						continue
					}
					t := base_type(o.type)
					if t.kind == dst_t.kind {
						continue
					}
					st := base_type(type_deref(o.type))
					dt := base_type(type_deref(dst_t))
					if st.kind == dt.kind {
						continue
					}
					if is_type_soa_struct(st) {
						possibly_ignore[i] = true
						possibly_ignore_set += 1
						continue
					}
				}
			}
		}

		// NOTE(bill): De-emphasise overloads whose first parameter cannot accept the first argument's container, so
		// the "Did you mean" list stays focused. E.g. appending a value to a plain `[dynamic]T` hides the
		// `#soa`, fixed-capacity, and `[]u8`-element `append` overloads. Only affects what is displayed.
		if len(positional_operands) >= 1 && positional_operands[0].type != nil {
			arg0 := base_type(type_deref(positional_operands[0].type))
			if arg0 != nil &&
			   arg0.kind != Type_Generic &&
			   !is_type_polymorphic(arg0) {
				arg0_elem := container_elem(arg0)
				for i in 0 ..< len(procs) {
					if possibly_ignore[i] {
						continue
					}
					p0 := first_param_container_base(procs[i])
					if p0 == nil || p0.kind == Type_Generic {
						continue // unconstrained `$T` or no first parameter: cannot tell, keep it
					}
					incompatible := false
					if p0.kind != arg0.kind {
						incompatible = true
					} else if arg0_elem != nil {
						// container kinds match; reject an overload that constrains the element type to
						// something the argument's element cannot satisfy (e.g. `$E/u8`)
						p0_elem := container_elem(p0)
						if p0_elem != nil {
							pe := base_type(p0_elem)
							if pe.kind == Type_Generic && pe.Generic.specialized != nil {
								src := Operand {
									mode = Addressing_Value,
								}
								src.type = arg0_elem
								if !check_is_assignable_to(
									c,
									&src,
									base_type(pe.Generic.specialized),
									false,
								) {
									incompatible = true
								}
							}
						}
					}
					if incompatible {
						possibly_ignore[i] = true
						possibly_ignore_set += 1
					}
				}
			}
		}

		if possibly_ignore_set == len(procs) {
			possibly_ignore_set = 0
		}

		max_name_length := 0
		max_type_length := 0
		for i in 0 ..< len(procs) {
			if possibly_ignore_set != 0 && possibly_ignore[i] {
				continue
			}
			proc_ := procs[i]
			t := base_type(proc_.type)
			if t == t_invalid {continue}
			prefix: string
			prefix_sep: string
			if proc_.pkg != nil {
				prefix = proc_.pkg.name
				prefix_sep = "."
			}
			name := proc_.token.string
			max_name_length = max(
				max_name_length,
				len(prefix) + len(prefix_sep) + len(name),
			)

			pt: gbString
			if t.Proc.node != nil {
				pt = expr_to_string(t.Proc.node)
			} else {
				pt = type_to_string(t)
			}

			max_type_length = max(max_type_length, gb_string_length(pt))
			gb_string_free(pt)
		}

		max_spaces := max(max_name_length, max_type_length)
		spaces := temporary_alloc_array(byte, max_spaces + 1)
		for i in 0 ..< max_spaces {
			spaces[i] = ' '
		}
		spaces[max_spaces] = 0

		{
			// TODO(bill): This is absolutely awful code, that needs improving a lot

			try_addr := false
			try_addr_idx := -1

			for i in 0 ..< len(procs) {
				if possibly_ignore_set != 0 && possibly_ignore[i] {
					continue
				}
				proc_ := procs[i]
				pos := proc_.token.pos
				t := base_type(proc_.type)
				if t == t_invalid {continue}
				assert(t.kind == Type_Proc)
				if t.Proc.params != nil && len(t.Proc.params.Tuple.variables) > 0 {
					n := min(
						len(t.Proc.params.Tuple.variables),
						len(positional_operands),
					)
					for i in 0 ..< n {
						dst := t.Proc.params.Tuple.variables[i].type
						src := positional_operands[i]
						if check_is_assignable_to(c, &src, dst) {
							// okay
						} else if check_is_assignable_to(c, &src, type_deref(dst)) {
							try_addr = true
							if try_addr_idx < 0 {
								try_addr_idx = i
							}
						}
					}
				}
			}

			if try_addr {
				error_line("  \n")
				error_line("\tSuggestion:\n")
				error_line("\t\t%s(", strings.to_string(expr_name))
				i := 0
				for &o in positional_operands {
					index := i
					i += 1
					if index > 0 {error_line(", ")}
					expr := expr_to_string(o.expr)
					defer gb_string_free(expr)

					if i - 1 == try_addr_idx {
						error_line("&")
					}
					error_line("%s", strings.to_string(expr))
				}
				for named_idx in 0 ..< len(named_operands) {
					o := &named_operands[named_idx]
					index := i
					i += 1
					if index > 0 {error_line(", ")}

					expr := expr_to_string(o.expr)
					defer gb_string_free(expr)

					if named_idx < len(ce.split_args.named) {
						named_field := ce.split_args.named[named_idx]
						fv := &named_field.FieldValue
						if named_field.kind != Ast_FieldValue {
							fmt.assertf(
								false,
								"expected '%s' got '%s'",
								ast_strings[Ast_FieldValue],
								ast_strings[named_field.kind],
							)
						}

						field := expr_to_string(fv.field)
						defer gb_string_free(field)

						error_line(
							"%s = %s",
							strings.to_string(field),
							strings.to_string(expr),
						)
					} else {
						error_line("%s", strings.to_string(expr))
					}
				}
				error_line(")\n")

				error_line("  \n") // extra spaces to prevent newlines being consumed by the error handling syste,
			}
		}

		if len(procs) > 0 {
			error_line("Did you mean one of the following overloads?\n")
		}

		for i in 0 ..< len(procs) {
			if possibly_ignore_set != 0 && possibly_ignore[i] {
				continue
			}
			proc_ := procs[i]
			pos := proc_.token.pos
			t := base_type(proc_.type)
			if t == t_invalid {continue}
			assert(t.kind == Type_Proc)
			pt: gbString
			defer gb_string_free(pt)
			if t.Proc.node != nil {
				pt = expr_to_string(t.Proc.node)
			} else {
				pt = type_to_string(t)
			}
			prefix: string
			prefix_sep: string
			if proc_.pkg != nil {
				prefix = proc_.pkg.name
				prefix_sep = "."
			}
			name := proc_.token.string
			len_ := len(prefix) + len(prefix_sep) + len(name)

			name_padding := i32(max(max_name_length - len_, 0))
			type_padding := i32(max(max_type_length - gb_string_length(pt), 0))

			sep := "::"
			if proc_.kind == Entity_Variable {
				sep = ":="
			}
			error_line(
				"\t%s%s%s %s%s %s %sat %s\n",
				prefix,
				prefix_sep,
				name,
				string(spaces[:name_padding]),
				sep,
				strings.to_string(pt),
				string(spaces[:type_padding]),
				token_pos_to_string(pos),
			)
		}
		if len(procs) > 0 {
			error_line("\n")
		}

		data.result_type = t_invalid
		if len(procs) > 0 {
			first_type := base_type(procs[0].type)
			assert(first_type.kind == Type_Proc)
			first_results := first_type.Proc.results
			all_the_same := true
			for i := 1; i < len(procs); i += 1 {
				type := base_type(procs[i].type)
				if type.kind != Type_Proc {
					all_the_same = false
					break
				}
				results := type.Proc.results
				if !are_types_identical(first_results, results) {
					all_the_same = false
					break
				}
			}
			if all_the_same && first_results != nil {
				if !is_type_tuple(first_results) {
					fmt.assertf(
						false,
						"%s",
						strings.to_string(type_to_string(first_results)),
					)
				}
				data.result_type = first_results
			}
		}

	} else if len(valids) > 1 {
		begin_error_block()
		defer end_error_block()

		error(
			operand.expr,
			"Ambiguous procedure group call '%s' that match with the given arguments",
			strings.to_string(expr_name),
		)
		if len(positional_operands) == 0 && len(named_operands) == 0 {
			error_line("\tNo given arguments\n")
		} else {
			print_argument_types(ce, positional_operands[:], named_operands[:])
		}

		for valid in valids {
			proc_ := proc_entities[valid.index]
			assert(proc_ != nil)
			pos := proc_.token.pos
			t := base_type(proc_.type)
			assert(t.kind == Type_Proc)
			pt: gbString
			defer gb_string_free(pt)
			if t.Proc.node != nil {
				pt = expr_to_string(t.Proc.node)
			} else {
				pt = type_to_string(t)
			}
			name := proc_.token.string
			sep := "::"
			if proc_.kind == Entity_Variable {
				sep = ":="
			}
			error_line("\t%s %s %s ", name, sep, strings.to_string(pt))
			if proc_.decl_info.proc_lit != nil {
				assert(proc_.decl_info.proc_lit.kind == Ast_ProcLit)
				pl := &proc_.decl_info.proc_lit.ProcLit
				if pl.where_token.kind != Token_Invalid {
					error_line("\n\t\twhere ")
					for j in 0 ..< len(pl.where_clauses) {
						clause := pl.where_clauses[j]
						if j != 0 {
							error_line("\t\t      ")
						}
						str := expr_to_string(clause)
						error_line("%s", strings.to_string(str))
						gb_string_free(str)

						if j != len(pl.where_clauses) - 1 {
							error_line(",")
						}
					}
					error_line("\n\t")
				}
			}
			error_line("at %s\n", token_pos_to_string(pos))
		}
		data.result_type = t_invalid
	} else {
		assert(len(valids) == 1)
		ident := operand.expr
		for ident.kind == Ast_SelectorExpr {
			s := ident.SelectorExpr.selector
			ident = s
		}

		e := proc_entities[valids[0].index]
		assert(e != nil)
		// an entity generated by this call takes the arguments of its full signature
		e_type := valids[0].index >= len(procs) ? proc_entity_full_type(e) : e.type

		check_call_arguments_single(
			c,
			call,
			operand,
			e,
			e_type,
			&positional_operands,
			&named_operands,
			CallArgumentErrorMode.ShowErrors,
			&data,
			false,
		)
		return data
	}

	return data
}

check_call_arguments :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
) -> CallArgumentData {
	proc_type: ^Type = nil
	data: CallArgumentData
	data.result_type = t_invalid
	proc_type = base_type(operand.type)
	pt: ^TypeProc = nil
	if proc_type != nil {
		pt = &proc_type.Proc
	}
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	any_failure := false
	// Split positional and named args into separate arrays/slices
	positional_args: []^Ast
	named_args: []^Ast
	if ce.split_args == nil {
		positional_args = ce.args[:]
		for i in 0 ..< len(ce.args) {
			arg := ce.args[i]
			if arg.kind == Ast_FieldValue {
				positional_args = positional_args[:i]
				break
			}
		}
		named_args = ce.args[len(positional_args):]
		split_args := permanent_alloc_item(AstSplitArgs)
		split_args.positional = positional_args
		split_args.named = named_args
		ce.split_args = split_args
	} else {
		positional_args = ce.split_args.positional
		named_args = ce.split_args.named
	}
	if operand.mode == Addressing_ProcGroup {
		return check_call_arguments_proc_group(c, operand, call)
	}
	positional_operands := make(
		[dynamic]Operand,
		0,
		len(positional_args),
		temporary_allocator(),
	)
	defer delete(positional_operands)
	named_operands := make([dynamic]Operand, 0, 0, temporary_allocator())
	defer delete(named_operands)
	if len(positional_args) > 0 {
		lhs: ^^Entity = nil
		lhs_count: int = -1
		variadic_index: i32 = -1
		unpack_flags: u32 = UnpackFlag_None
		if pt != nil {
			lhs = populate_proc_parameter_list(c, proc_type, &lhs_count)
			if pt.variadic {
				variadic_index = pt.variadic_index
			}
			if pt.is_polymorphic {
				unpack_flags |= UnpackFlag_DeferUntypedArg
			}
		}
		check_unpack_arguments(
			c,
			lhs,
			lhs_count,
			&positional_operands,
			positional_args,
			unpack_flags,
			int(variadic_index),
		)
	}
	if len(named_args) > 0 {
		for arg in named_args {
			if arg.kind != Ast_FieldValue {
				error(arg, "Expected a 'field = value'")
				return data
			}
			fv := &arg.FieldValue
			if fv.field.kind != Ast_Ident {
				expr_str := expr_to_string(fv.field)
				error(
					arg,
					"Invalid parameter name '%s' in procedure call",
					strings.to_string(expr_str),
				)
				any_failure = true
				gb_string_free(expr_str)
				continue
			}
			key := fv.field.Ident.token.string
			value := fv.value
			param_index := lookup_procedure_parameter(pt, key)
			type_hint: ^Type = nil
			if param_index >= 0 {
				e := pt.params.Tuple.variables[param_index]
				type_hint = e.type
			}
			o: Operand
			defer_untyped_arg :=
				pt != nil &&
				pt.is_polymorphic &&
				arg_is_deferrable_untyped_expr(value) &&
				(type_hint == nil || is_type_polymorphic(type_hint))
			if defer_untyped_arg {
				// Mirror the positional path: resolve the argument from the poly parameter's type later.
				o.mode = Addressing_Invalid
				o.type = t_invalid
				o.expr = value
				o.deferred_untyped_arg = true
			} else {
				check_expr_with_type_hint(c, &o, value, type_hint)
				if o.mode == Addressing_Invalid {
					any_failure = true
				}
			}
			append(&named_operands, o)
		}
	}
	if !any_failure {
		check_call_arguments_single(
			c,
			call,
			operand,
			nil,
			proc_type,
			&positional_operands,
			&named_operands,
			CallArgumentErrorMode.ShowErrors,
			&data,
			false,
		)
	} else if pt != nil {
		data.result_type = pt.results
	}
	return data
}

lookup_polymorphic_record_parameter :: proc(
	t: ^Type,
	parameter_name: string,
) -> int {
	if !is_type_polymorphic_record(t) {
		return -1
	}
	params := get_record_polymorphic_params(t)
	if params == nil {
		return -1
	}
	for e, i in params.variables {
		name := e.token.string
		if is_blank_ident(name) {
			continue
		}
		if name == parameter_name {
			return i
		}
	}
	return -1
}

polymorphic_record_has_errors :: proc(named_type: ^Type) -> bool {
	// NOTE(bill): whilst this thread is still checking it, its errors so far count for the check referring to it
	for r := global_error_context.instantiations.records; r != nil; r = r.prev {
		if r.named_type == named_type {
			if error_thread_count() != r.errors_before {
				error_count_again()
			}
			return false
		}
	}
	bt := base_type(named_type)
	#partial switch bt.kind {
	case Type_Struct:
		wait_for_struct_fields(bt)
		return sync.atomic_load(&bt.Struct.has_errors)
	case Type_Union:
		wait_for_union_variants(bt)
		return sync.atomic_load(&bt.Union.has_errors)
	}
	return false
}

instantiate_polymorphic_record :: proc(
	c: ^CheckerContext,
	original_type: ^Type,
	ordered_operands: [dynamic]Operand,
	call: ^Ast,
) -> ^Type {
	ordered_operands := ordered_operands
	param_count := len(get_record_polymorphic_params(original_type).variables)
	found_gen_types := ensure_polymorphic_record_entity_has_gen_types(
		c,
		original_type,
	)
	mutex_lock(&found_gen_types.mutex)
	// NOTE(bill, 2026-10-10):
	// check_struct_type/check_union_type release this mutex early (after publishing, before checking members)
	// to avoid a cross-record ABBA, clearing gen_types_locked. The cache-hit path releases it before waiting
	// for the instantiation to be checked.
	gen_types_locked := true
	defer if gen_types_locked {mutex_unlock(&found_gen_types.mutex)}
	failed_type: ^Type
	found_entity := find_polymorphic_record_entity(
		found_gen_types,
		param_count,
		ordered_operands,
	)
	if found_entity != nil {
		add_declaration_dependency(c, found_entity)
		mutex_unlock(&found_gen_types.mutex)
		gen_types_locked = false
		if !polymorphic_record_has_errors(found_entity.type) {
			return found_entity.type
		}
		// NOTE: an instantiation with errors is checked again (unpublished) at every use, so that each use
		// reports or mutes them just as the first use did
		failed_type = found_entity.type
	}
	instantiation_depth := 1
	for r := global_error_context.instantiations.records; r != nil; r = r.prev {
		instantiation_depth += 1
	}
	instantiation_token :=
		call != nil ? ast_token(call) : original_type.Named.type_name.token
	check_polymorphic_instantiation_depth(
		instantiation_depth,
		&instantiation_token,
		original_type.Named.name,
	)
	ctx := c^
	// NOTE(bill): We need to make sure the lookup scope for the record is the same as where it was created
	ctx.scope = polymorphic_record_parent_scope(original_type)
	// NOTE(bill): the instance's members are only checked by its first use because their dependencies are the instance's own and each use depends on the instance instead
	ctx.decl = make_decl_info(ctx.scope, nil)
	if original_type.Named.type_name != nil &&
	   original_type.Named.type_name.file != nil {
		ctx.file = original_type.Named.type_name.file
		ctx.pkg = ctx.file.pkg
	}
	assert(ctx.scope != nil)
	bt := base_type(original_type)
	generated_name :=
		failed_type != nil ? failed_type.Named.name : make_string_c(expr_to_string_exact(call))
	named_type := alloc_type_named(generated_name, nil, nil)
	instantiation := ErrorRecordInstantiation {
		global_error_context.instantiations.records,
		call,
		failed_type != nil ? failed_type : named_type,
		error_thread_count(),
	}
	global_error_context.instantiations.records = &instantiation
	original_type_for_poly := failed_type == nil ? original_type : nil
	gen_types_to_unlock := failed_type == nil ? found_gen_types : nil
	if bt.kind == Type_Struct {
		node := clone_ast(bt.Struct.node)
		struct_type := alloc_type_struct()
		struct_type.Struct.node = node
		struct_type.Struct.polymorphic_parent = original_type
		set_base_type(named_type, struct_type)
		check_open_scope(&ctx, node)
		check_struct_type(
			&ctx,
			struct_type,
			node,
			&ordered_operands,
			named_type,
			original_type_for_poly,
			gen_types_to_unlock,
		)
		// check_struct_type released found_gen_types->mutex after publishing the instantiation.
		gen_types_locked = false
		check_close_scope(&ctx)
	} else if bt.kind == Type_Union {
		node := clone_ast(bt.Union.node)
		union_type := alloc_type_union()
		union_type.Union.node = node
		union_type.Union.polymorphic_parent = original_type
		set_base_type(named_type, union_type)
		check_open_scope(&ctx, node)
		check_union_type(
			&ctx,
			union_type,
			node,
			&ordered_operands,
			named_type,
			original_type_for_poly,
			gen_types_to_unlock,
		)
		// check_union_type released found_gen_types->mutex after publishing the instantiation.
		gen_types_locked = false
		check_close_scope(&ctx)
	} else {
		panic("Unsupported parametric polymorphic record type")
	}
	global_error_context.instantiations.records = instantiation.prev
	if failed_type != nil {
		return failed_type
	}
	add_declaration_dependency(c, named_type.Named.type_name)
	return named_type
}

check_polymorphic_record_type :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
) -> CallArgumentError {
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	original_type := operand.type
	assert(is_type_polymorphic_record(original_type))
	show_error := true
	operands: [dynamic]Operand
	err := CallArgumentError_None
	named_fields := false
	{
		if ce.ellipsis.pos.line != 0 {
			error(ce.ellipsis, "Invalid use of '..' in a polymorphic type call")
		}
		// NOTE(bill, 2019-10-26): Allow a cycle in the parameters but not in the fields themselves
		prev_type_path := c.type_path
		prev_allow_in_progress := c.allow_in_progress_type_operand
		c.type_path = new_checker_type_path()
		c.allow_in_progress_type_operand = true
		defer {
			destroy_checker_type_path(c.type_path)
			c.type_path = prev_type_path
			c.allow_in_progress_type_operand = prev_allow_in_progress
		}
		if is_call_expr_field_value(ce) {
			named_fields = true
			operands = make([dynamic]Operand, len(ce.args), temporary_allocator())
			for i in 0 ..< len(ce.args) {
				arg := ce.args[i]
				assert(arg.kind == Ast_FieldValue)
				fv := &arg.FieldValue
				if fv.value == nil {
					error(fv.eq, "Expected a value")
					err = CallArgumentError_InvalidFieldValue
					continue
				}
				if fv.field.kind == Ast_Ident {
					name := fv.field.Ident.token.string
					index := lookup_polymorphic_record_parameter(original_type, name)
					if index >= 0 {
						params := get_record_polymorphic_params(original_type)
						e := params.variables[index]
						if e.kind == Entity_Constant {
							check_expr_with_type_hint(c, &operands[i], fv.value, e.type)
							continue
						}
					}
				}
				check_expr_or_type(c, &operands[i], fv.value, nil)
			}
		} else {
			operands = make(
				[dynamic]Operand,
				0,
				2 * len(ce.args),
				temporary_allocator(),
			)
			lhs: [^]^Entity
			lhs_count := -1
			params := get_record_polymorphic_params(original_type)
			if params != nil {
				lhs = raw_data(params.variables)
				lhs_count = len(params.variables)
			}
			check_unpack_arguments(
				c,
				lhs,
				lhs_count,
				&operands,
				ce.args[:],
				UnpackFlag_None,
			)
		}
	}
	if err != CallArgumentError_None {
		operand.mode = Addressing_Invalid
		return err
	}
	tuple := get_record_polymorphic_params(original_type)
	param_count := len(tuple.variables)
	minimum_param_count := param_count
	for minimum_param_count > 0 {
		e := tuple.variables[minimum_param_count - 1]
		if e.kind != Entity_Constant {
			break
		}
		if e.Constant.param_value.kind == ParameterValue_Invalid {
			break
		}
		minimum_param_count -= 1
	}
	ordered_operands := operands
	if !named_fields {
		ordered_operands = make(
			[dynamic]Operand,
			len(operands),
			permanent_allocator(),
		)
		copy(ordered_operands[:], operands[:])
	} else {
		visited := make([]bool, param_count, temporary_allocator())
		defer delete(visited)
		// LEAK(bill)
		ordered_operands = make(
			[dynamic]Operand,
			param_count,
			permanent_allocator(),
		)
		for i in 0 ..< len(ce.args) {
			arg := ce.args[i]
			assert(arg.kind == Ast_FieldValue)
			fv := &arg.FieldValue
			if fv.field.kind != Ast_Ident {
				if show_error {
					expr_str := expr_to_string(fv.field)
					error(
						arg,
						"Invalid parameter name '%s' in polymorphic type call",
						strings.to_string(expr_str),
					)
					gb_string_free(expr_str)
				}
				err = CallArgumentError_InvalidFieldValue
				continue
			}
			name := fv.field.Ident.token.string
			index := lookup_polymorphic_record_parameter(original_type, name)
			if index < 0 {
				if show_error {
					error(arg, "No parameter named '%s' for this polymorphic type", name)
				}
				err = CallArgumentError_ParameterNotFound
				continue
			}
			if visited[index] {
				if show_error {
					error(arg, "Duplicate parameter '%s' in polymorphic type", name)
				}
				err = CallArgumentError_DuplicateParameter
				continue
			}
			visited[index] = true
			ordered_operands[index] = operands[i]
		}
		for i in 0 ..< param_count {
			if visited[i] {
				continue
			}
			e := tuple.variables[i]
			if is_blank_ident(e.token) {
				continue
			}
			if show_error {
				if e.kind == Entity_TypeName {
					error(
						call,
						"Type parameter '%s' is missing in polymorphic type call",
						e.token.string,
					)
				} else {
					str := type_to_string(e.type)
					error(
						call,
						"Parameter '%s' of type '%s' is missing in polymorphic type call",
						e.token.string,
						strings.to_string(str),
					)
					gb_string_free(str)
				}
			}
			err = CallArgumentError_ParameterMissing
		}
	}
	if err != CallArgumentError_None {
		operand.mode = Addressing_Invalid
		return err
	}
	for len(ordered_operands) > 0 {
		if ordered_operands[len(ordered_operands) - 1].expr != nil {
			break
		}
		pop(&ordered_operands)
	}
	if minimum_param_count != param_count {
		if param_count < len(ordered_operands) {
			error(
				call,
				"Too many polymorphic type arguments, expected a maximum of %d, got %d",
				param_count,
				len(ordered_operands),
			)
			err = CallArgumentError_TooManyArguments
		} else if minimum_param_count > len(ordered_operands) {
			error(
				call,
				"Too few polymorphic type arguments, expected a minimum of %d, got %d",
				minimum_param_count,
				len(ordered_operands),
			)
			err = CallArgumentError_TooFewArguments
		}
	} else {
		if param_count < len(ordered_operands) {
			error(
				call,
				"Too many polymorphic type arguments, expected %d, got %d",
				param_count,
				len(ordered_operands),
			)
			err = CallArgumentError_TooManyArguments
		} else if param_count > len(ordered_operands) {
			error(
				call,
				"Too few polymorphic type arguments, expected %d, got %d",
				param_count,
				len(ordered_operands),
			)
			err = CallArgumentError_TooFewArguments
		}
	}
	if err != CallArgumentError_None {
		return err
	}
	if minimum_param_count != param_count {
		resize(&ordered_operands, param_count)
		missing_count := 0
		// NOTE(bill): Replace missing operands with the default values (if possible)
		for i in 0 ..< len(ordered_operands) {
			o := &ordered_operands[i]
			if o.expr == nil {
				e := tuple.variables[i]
				if e.kind == Entity_Constant {
					missing_count += 1
					o.mode = Addressing_Constant
					o.type = default_type(e.type)
					o.expr = unparen_expr(e.Constant.param_value.original_ast_expr)
					if e.Constant.param_value.kind == ParameterValue_Constant {
						o.value = e.Constant.param_value.value
					}
				} else if e.kind == Entity_TypeName {
					missing_count += 1
					o.mode = Addressing_Type
					o.type = e.type
					o.expr = sync.atomic_load(&e.identifier)
				}
			}
		}
	}
	oo_count := min(param_count, len(ordered_operands))
	score: i64 = 0
	for i in 0 ..< oo_count {
		e := tuple.variables[i]
		o := &ordered_operands[i]
		if o.mode == Addressing_Invalid {
			continue
		}
		if e.kind == Entity_TypeName {
			if o.mode != Addressing_Type {
				if show_error {
					expr := expr_to_string(o.expr)
					error(
						o.expr,
						"Expected a type for the argument '%s', got %s",
						e.token.string,
						strings.to_string(expr),
					)
					gb_string_free(expr)
				}
				err = CallArgumentError_WrongTypes
			}
			if are_types_identical(e.type, o.type) {
				score += assign_score_function(1)
			} else {
				score += assign_score_function(MAXIMUM_TYPE_DISTANCE)
			}
		} else {
			s: i64 = 0
			if o.type.kind == Type_Generic {
				// Polymorphic name!
				score += assign_score_function(1)
				continue
			} else if !check_is_assignable_to_with_score(c, o, e.type, &s) {
				if show_error {
					check_assignment(c, o, e.type, "polymorphic type argument")
				}
				err = CallArgumentError_WrongTypes
			}
			o.type = e.type
			if o.mode != Addressing_Constant {
				valid := false
				if is_type_proc(o.type) {
					proc_entity := entity_from_expr(o.expr)
					valid = proc_entity != nil
				}
				if !valid {
					if show_error {
						error(
							o.expr,
							"Expected a constant value for this polymorphic type argument",
						)
					}
					err = CallArgumentError_NoneConstantParameter
				}
			}
			score += s
		}
		// NOTE(bill): Add type info the parameters
		// TODO(bill, 2022-01-23): why was this line added in the first place? I'm commenting it out for the time being
		// add_type_info_type(c, o->type);
	}
	if show_error && err != CallArgumentError_None {
		return err
	}
	operand.mode = Addressing_Type
	operand.type = instantiate_polymorphic_record(
		c,
		original_type,
		ordered_operands,
		call,
	)
	return err
}

// returns true on success
// returns true on success
check_call_parameter_mixture :: proc(
	args: []^Ast,
	context_: cstring,
	allow_mixed: bool = false,
) -> bool {
	success := true
	if len(args) > 0 {
		if allow_mixed {
			was_named := false
			for arg in args {
				if was_named && arg.kind != Ast_FieldValue {
					error(
						arg,
						"Non-named parameter is not allowed to follow named parameter i.e. 'field = value' in a %s",
						context_,
					)
					success = false
					break
				}
				was_named = was_named || arg.kind == Ast_FieldValue
			}
		} else {
			first_is_field_value := args[0].kind == Ast_FieldValue
			for arg in args {
				mix := false
				if first_is_field_value {
					mix = arg.kind != Ast_FieldValue
				} else {
					mix = arg.kind == Ast_FieldValue
				}
				if mix {
					error(
						arg,
						"Mixture of 'field = value' and value elements in a %s is not allowed",
						context_,
					)
					success = false
				}
			}
		}
	}
	return success
}

check_call_expr_as_type_cast :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	args: []^Ast,
	type_hint: ^Type,
) -> ExprKind {
	assert(operand.mode == Addressing_Type)
	t := operand.type
	if is_type_polymorphic_record(t) {
		if !check_call_parameter_mixture(args, "polymorphic type construction") {
			operand.mode = Addressing_Invalid
			operand.expr = call
			return Expr_Stmt
		}

		if !is_type_named(t) {
			s := expr_to_string(operand.expr)
			error(
				call,
				"Illegal use of an unnamed polymorphic record, %s",
				strings.to_string(s),
			)
			gb_string_free(s)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return Expr_Expr
		}
		err := check_polymorphic_record_type(c, operand, call)
		if err == CallArgumentError_None {
			ident := operand.expr
			for ident.kind == Ast_SelectorExpr {
				s := ident.SelectorExpr.selector
				ident = s
			}
			ot := operand.type
			assert(ot.kind == Type_Named)
			e := ot.Named.type_name
			add_entity_use(c, ident, e)
			add_type_and_value(c, call, Addressing_Type, ot, empty_exact_value)
			operand.expr = call
		} else {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
		}
	} else {
		if !check_call_parameter_mixture(args, "type conversion") {
			operand.mode = Addressing_Invalid
			operand.expr = call
			return Expr_Stmt
		}

		operand.mode = Addressing_Invalid
		arg_count := len(args)
		switch arg_count {
		case 0:
			str := type_to_string(t)
			error(
				call,
				"Missing argument in conversion to '%s'",
				strings.to_string(str),
			)
			gb_string_free(str)
		case 1:
			arg := args[0]
			if arg.kind == Ast_FieldValue {
				error(call, "'field = value' cannot be used in a type conversion")
				arg = arg.FieldValue.value
				// NOTE(bill): Carry on the cast regardless
			}
			check_expr_with_type_hint(c, operand, arg, t)
			if operand.mode != Addressing_Invalid {
				// NOTE: with a polymorphic type, `no_polymorphic_errors` stops the cast from
				// determining that type from the value being converted, see #713
				prev_no_polymorphic_errors := c.no_polymorphic_errors
				c.no_polymorphic_errors =
					prev_no_polymorphic_errors || is_type_polymorphic(t)
				check_cast(c, operand, t)
				c.no_polymorphic_errors = prev_no_polymorphic_errors
			}
			operand.type = t
			operand.expr = call

			if operand.mode != Addressing_Invalid {
				update_untyped_expr_type(c, arg, t, false)
				check_representable_as_constant(c, operand.value, t, &operand.value)
			}
		case:
			str := type_to_string(t)
			if t.kind == Type_Basic {
				begin_error_block()
				defer end_error_block()
				#partial switch t.Basic.kind {
				case Basic_complex32, Basic_complex64, Basic_complex128:
					error(
						call,
						"Too many arguments in conversion to '%s'",
						strings.to_string(str),
					)
					error_line(
						"\tSuggestion: %s(1+2i) or construct with 'complex'\n",
						strings.to_string(str),
					)
				case Basic_quaternion64, Basic_quaternion128, Basic_quaternion256:
					error(
						call,
						"Too many arguments in conversion to '%s'",
						strings.to_string(str),
					)
					error_line(
						"\tSuggestion: %s(1+2i+3j+4k) or construct with 'quaternion'\n",
						strings.to_string(str),
					)
				case:
					error(
						call,
						"Too many arguments in conversion to '%s'",
						strings.to_string(str),
					)
				}
			} else {
				error(
					call,
					"Too many arguments in conversion to '%s'",
					strings.to_string(str),
				)
			}
			gb_string_free(str)
		}
	}
	return Expr_Expr
}

check_objc_call_expr :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	proc_entity: ^Entity,
	proc_type: ^Type,
) {
	proc_ := &proc_type.Proc
	params: []^Entity
	if proc_.params != nil {
		params = proc_.params.Tuple.variables[:]
	}

	self_type: ^Type
	params_start := 1

	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr

	return_type: ^Type
	if proc_.result_count != 0 {
		return_type = proc_.results.Tuple.variables[0].type
	}
	is_return_instancetype :=
		return_type != nil && return_type == t_objc_instancetype

	if proc_entity.Procedure.is_objc_class_method {
		if is_return_instancetype {
			proc_expr := unparen_expr(ce.proc_)
			if proc_expr.kind == Ast_SelectorExpr &&
			   proc_expr.SelectorExpr.expr.tav.mode == Addressing_Type {
				// NOTE(bill): `Type.method()`
				type_ := proc_expr.SelectorExpr.expr.tav.type
				assert(type_.kind == Type_Named)
				return_type = alloc_type_pointer(type_)
			} else {
				// `Type_method()` or `pkg.Type_method()`
				return_type = alloc_type_pointer(proc_entity.Procedure.objc_class.type)
			}
		}

		self_type = t_objc_Class
		params_start = 0
	} else {
		if len(ce.args) == 0 {
			// Argument checking already reports the missing receiver.
			return
		}
		assert(is_type_objc_ptr_to_object(params[0].type))

		if ce.args[0].kind == Ast_CallExpr &&
		   ce.args[0].CallExpr.objc_super_target != nil {
			self_type = t_objc_super_ptr
		} else {
			self_type = ce.args[0].tav.type
		}

		if is_return_instancetype {
			// NOTE(harold): These should have already been checked, right?
			assert(
				ce.args[0].tav.type != nil &&
				ce.args[0].tav.type.kind == Type_Pointer &&
				ce.args[0].tav.type.Pointer.elem.kind == Type_Named,
			)

			return_type = ce.args[0].tav.type
		}
	}

	param_types := make(
		[]^Type,
		int(proc_.param_count) + 2 - params_start,
		permanent_allocator(),
	)
	param_types[0] = self_type
	param_types[1] = t_objc_SEL

	for i := params_start; i < len(params); i += 1 {
		param_types[i + 2 - params_start] = params[i].type
	}

	if is_return_instancetype {
		operand.type = return_type
	}

	add_objc_proc_type(c, call, return_type, param_types)
}

check_call_expr :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	proc_: ^Ast,
	args: []^Ast,
	inlining: ProcInlining,
	tailing: ProcTailing,
	type_hint: ^Type,
) -> ExprKind {
	// NOTE(bill): only the direct arguments of a polymorphic record call may name a type still being checked
	prev_allow_in_progress := c.allow_in_progress_type_operand
	c.allow_in_progress_type_operand = false
	defer c.allow_in_progress_type_operand = prev_allow_in_progress

	prev_call_proc_hint := c.call_proc_hint
	c.call_proc_hint = unparen_expr(proc_ != nil ? proc_ : operand.expr)
	defer c.call_proc_hint = prev_call_proc_hint

	if proc_ != nil && proc_.kind == Ast_BasicDirective {
		bd := &proc_.BasicDirective
		name := bd.name.string
		if name == "location" ||
		   name == "exists" ||
		   name == "assert" ||
		   name == "panic" ||
		   name == "defined" ||
		   name == "config" ||
		   name == "load" ||
		   name == "load_directory" ||
		   name == "load_hash" ||
		   name == "hash" ||
		   name == "caller_expression" {
			operand.mode = Addressing_Builtin
			operand.builtin_id = BuiltinProc_DIRECTIVE
			operand.expr = proc_
			operand.type = t_invalid
			add_type_and_value(c, proc_, operand.mode, operand.type, operand.value)
		} else {
			error(proc_, "Unknown directive: #%s", name)
			operand.expr = proc_
			operand.type = t_invalid
			operand.mode = Addressing_Invalid
			return Expr_Expr
		}
		if inlining != ProcInlining_none {
			error(call, "Inlining directives are not allowed on built-in procedures")
		}
		if tailing != ProcTailing_none {
			error(call, "Tailing directives are not allowed on built-in procedures")
		}
	} else {
		if proc_ != nil {
			unnested_proc := unparen_expr(proc_)
			if unnested_proc.kind == Ast_AsmTemplate {
				// NOTE(bill): asm templates can only be used within as a declaration OR within a procedure call directly
				at := &unnested_proc.AsmTemplate
				token := at.token
				poly_dep_capture_unreplayable(c)
				d := make_decl_info(c.scope, c.decl)
				e := alloc_entity_asm_template(d.scope, token, nil, unnested_proc)
				d.init_expr = unnested_proc
				e.decl_info = d
				e.file = c.file
				at.anonymous_entity = e

				check_asm_template_from_entity(c, e, d)

				operand.mode = Addressing_Value
				operand.type = e.type
				operand.value = {}
				operand.expr = proc_
				add_type_and_value(c, proc_, operand.mode, operand.type, operand.value)
			} else {
				// the callee is the one position where an asm template is allowed to produce a value
				prev_hint := c.asm_template_hint
				c.asm_template_hint = unnested_proc
				check_expr_or_type(c, operand, proc_, nil)
				c.asm_template_hint = prev_hint
			}
		} else {
			assert(operand.expr != nil)
		}
	}

	if operand.mode == Addressing_Invalid {
		if !check_call_parameter_mixture(args, "procedure call") {
			operand.mode = Addressing_Invalid
			operand.expr = call
			return Expr_Stmt
		}
		for arg in args {
			arg := arg
			if arg.kind == Ast_FieldValue {
				arg = arg.FieldValue.value
			}
			check_expr_base(c, operand, arg, nil)
		}
		operand.mode = Addressing_Invalid
		operand.expr = call
		return Expr_Stmt
	}
	if operand.mode == Addressing_Type {
		return check_call_expr_as_type_cast(c, operand, call, args, type_hint)
	}
	if operand.mode == Addressing_Builtin {
		if !check_call_parameter_mixture(args, "builtin call") {
			operand.mode = Addressing_Invalid
			operand.expr = call
			return Expr_Stmt
		}
		id := i32(operand.builtin_id)
		e := entity_of_node(operand.expr)
		if e != nil && e.token.string == "expand_to_tuple" {
			error(
				operand.expr,
				"'expand_to_tuple' has been replaced with 'expand_values'",
			)
		}
		if !check_builtin_procedure(c, operand, call, id, type_hint) {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
		}
		operand.expr = call
		return builtin_procs[id].kind
	}
	if !check_call_parameter_mixture(
		args,
		operand.mode == Addressing_ProcGroup ? "procedure group call" : "procedure call",
		true,
	) {
		operand.mode = Addressing_Invalid
		operand.expr = call
		return Expr_Stmt
	}
	initial_entity := entity_of_node(operand.expr)
	if initial_entity != nil && initial_entity.kind == Entity_Procedure {
		if initial_entity.Procedure.deferred_procedure.entity != nil {
			sync.atomic_or(
				&call.viral_state_flags,
				ViralStateFlag_ContainsDeferredProcedure,
			)
			if c.decl != nil && c.decl.proc_ != nil {
				poly_dep_capture_unreplayable(c)
				c.decl.proc_.defer_used += 1
			}
		}
		add_entity_use(c, operand.expr, initial_entity)
		if initial_entity.Procedure.entry_point_only {
			if c.curr_proc_decl != nil &&
			   sync.atomic_load(&c.curr_proc_decl.entity) == c.info.entry_point {
				// Okay
			} else {
				error(
					operand.expr,
					"Procedures with the attribute '@(entry_point_only)' can only be called directly from the user-level entry point procedure",
				)
			}
		}
	}
	if operand.mode != Addressing_ProcGroup {
		proc_type := base_type(operand.type)
		valid_type := proc_type != nil && is_type_proc(proc_type)
		valid_mode := is_operand_value(operand^)
		if !valid_type || !valid_mode {
			e := operand.expr
			str := expr_to_string(e)
			type_str := type_to_string(operand.type)
			error(
				e,
				"Cannot call a non-procedure: '%s' of type '%s'",
				strings.to_string(str),
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			gb_string_free(str)
			operand.mode = Addressing_Invalid
			operand.expr = call
			return Expr_Stmt
		}
	}
	data := check_call_arguments(c, operand, call)
	result_type := data.result_type
	operand^ = {}
	operand.expr = call

	// NOTE: which procedure of a group is called is only known once its arguments are checked
	callee := entity_of_node(call.CallExpr.proc_)
	if callee != nil && callee.kind == Entity_Procedure {
		if (sync.atomic_load(&call.viral_state_flags) &
				   ViralStateFlag_ContainsDeferredProcedure) ==
			   0 &&
		   callee.Procedure.deferred_procedure.entity != nil {
			sync.atomic_or(
				&call.viral_state_flags,
				ViralStateFlag_ContainsDeferredProcedure,
			)
			if c.decl != nil && c.decl.proc_ != nil {
				poly_dep_capture_unreplayable(c)
				c.decl.proc_.defer_used += 1
			}
		}
	}
	if result_type == t_invalid {
		operand.mode = Addressing_Invalid
		operand.type = t_invalid
		return Expr_Stmt
	}
	pt := base_type(operand.type)
	if pt == nil {
		pt = t_invalid
	}
	if pt == t_invalid {
		if operand.expr != nil && operand.expr.kind == Ast_CallExpr {
			pt = type_of_expr(operand.expr.CallExpr.proc_)
		}
		if pt == t_invalid && data.gen_entity != nil {
			pt = data.gen_entity.type
		}
	}
	pt = base_type(pt)
	if pt.kind == Type_Proc &&
	   pt.Proc.calling_convention == ProcCC_Odin &&
	   !c.in_procedure_of {
		if (sync.atomic_load(&c.scope.flags) & ScopeFlag_ContextDefined) == 0 {
			begin_error_block()
			defer end_error_block()
			if (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) != 0 {
				error(
					call,
					"Procedures requiring a 'context' cannot be called at the global scope",
				)
			} else {
				error(
					call,
					"'context' has not been defined within this scope, but is required for this procedure call",
				)
				error_line("\tSuggestion: 'context = runtime.default_context()'")
			}
		}
	}
	if result_type == nil {
		operand.mode = Addressing_NoValue
	} else {
		assert(is_type_tuple(result_type))
		count := len(result_type.Tuple.variables)
		switch count {
		case 0:
			operand.mode = Addressing_NoValue
		case 1:
			operand.mode = Addressing_Value
			operand.type = result_type.Tuple.variables[0].type
		case:
			operand.mode = Addressing_Value
			operand.type = result_type
		}
	}
	is_call_inlined := false
	is_call_tailed := true
	#partial switch inlining {
	case ProcInlining_inline:
		is_call_inlined = true
		if proc_ != nil {
			e := entity_from_expr(proc_)
			if e != nil && e.kind == Entity_Procedure {
				decl := e.decl_info
				if decl.proc_lit != nil {
					assert(decl.proc_lit.kind == Ast_ProcLit)
					pl := &decl.proc_lit.ProcLit
					if pl.inlining == ProcInlining_no_inline {
						error(
							call,
							"'#force_inline' cannot be applied to a procedure that has been marked as '#force_no_inline'",
						)
					}
				}
			}
		}
	case ProcInlining_no_inline:
	case ProcInlining_none:
		if proc_ != nil {
			e := entity_from_expr(proc_)
			if e != nil && e.kind == Entity_Procedure {
				decl := e.decl_info
				if decl.proc_lit != nil {
					assert(decl.proc_lit.kind == Ast_ProcLit)
					pl := &decl.proc_lit.ProcLit
					if pl.inlining == ProcInlining_inline {
						is_call_inlined = true
					}
				}
			}
		}
	}
	#partial switch tailing {
	case ProcTailing_none:
	case ProcTailing_must_tail:
		is_call_tailed = true
		if pt.kind == Type_Proc &&
		   !is_calling_convention_must_tail_allowed(pt.Proc.calling_convention) {
			begin_error_block()
			defer end_error_block()
			error(
				call,
				"'#must_tail' cannot be applied to a call of a procedure with the \"%s\" calling convention",
				proc_calling_convention_strings[pt.Proc.calling_convention],
			)
			error_line(
				"\tSuggestion: Use the \"preserve/none\" calling convention\n",
			)
		} else if c.curr_proc_sig == nil ||
		   !are_types_identical(c.curr_proc_sig, pt) {
			begin_error_block()
			defer end_error_block()
			a := type_to_string(pt)
			b := type_to_string(c.curr_proc_sig)
			error(
				call,
				"Use of '#must_tail' of a procedure must have the same type as the procedure it was called within",
			)
			error_line(
				"\tCall type: %s, parent type: %s",
				strings.to_string(a),
				strings.to_string(b),
			)
			gb_string_free(b)
			gb_string_free(a)
		}
		if is_arch_wasm() && !check_target_feature_is_enabled("tail-call", nil) {
			error(
				call,
				"'#must_tail' on a WebAssembly target requires the 'tail-call' target feature, e.g. '-target-features:tail-call'",
			)
		}
	}
	_ = is_call_tailed
	if pt.kind == Type_Proc {
		kind: cstring = "procedure"
		if pt.Proc.calling_convention == ProcCC_InlineAsm {
			kind = "inline 'asm' template"
		}
		invalid: string
		if len(pt.Proc.require_target_feature) != 0 {
			if !check_target_feature_is_valid_for_target_arch(
				pt.Proc.require_target_feature,
				&invalid,
			) {
				error(
					call,
					"Called %s requires target feature '%s' which is invalid for the build target",
					kind,
					invalid,
				)
			} else if !check_target_feature_is_enabled(
				pt.Proc.require_target_feature,
				&invalid,
			) {
				error(
					call,
					"Calling this %s requires target feature '%s' to be enabled",
					kind,
					invalid,
				)
			}
		}
		if len(pt.Proc.enable_target_feature) != 0 {
			if !check_target_feature_is_valid_for_target_arch(
				pt.Proc.enable_target_feature,
				&invalid,
			) {
				error(
					call,
					"Called %s enables target feature '%s' which is invalid for the build target",
					kind,
					invalid,
				)
			}
			if pt.Proc.calling_convention == ProcCC_InlineAsm {
				// NOTE(bill): an asm template is always inlined, so its instructions are assembled with the features
				// of the procedure calling it, which must then have every feature the template enables
				scope_enable: string
				scope_require: string
				if c.curr_proc_sig != nil && c.curr_proc_sig.kind == Type_Proc {
					scope_enable = c.curr_proc_sig.Proc.enable_target_feature
					scope_require = c.curr_proc_sig.Proc.require_target_feature
				}
				features := pt.Proc.enable_target_feature
				pos := 0
				for pos < len(features) {
					start := pos
					for pos < len(features) && features[pos] != ',' {
						pos += 1
					}
					feature := features[start:pos]
					if pos < len(features) {
						pos += 1
					}
					if len(feature) == 0 {
						continue
					}
					if check_target_feature_is_enabled(feature, nil) ||
					   check_target_feature_is_superset_of(scope_enable, feature, nil) ||
					   check_target_feature_is_superset_of(scope_require, feature, nil) {
						continue
					}
					begin_error_block()
					defer end_error_block()
					if c.curr_proc_sig == nil {
						error(
							call,
							"Called %s enables target feature '%s', which must be enabled globally to call it at file scope",
							kind,
							feature,
						)
						error_line(
							"\tSuggested Example: -target-features:\"%s\"\n",
							feature,
						)
					} else {
						error(
							call,
							"Called %s enables target feature '%s', this requires the calling procedure to at least enable the same feature, as the template is inlined into it",
							kind,
							feature,
						)
						error_line(
							"\tSuggested Example: @(enable_target_feature=\"%s\")\n",
							feature,
						)
					}
					break
				}
			} else if is_call_inlined {
				// NOTE: Due to restrictions in LLVM you can not inline calls with a superset of features.
				if c.curr_proc_decl == nil {
					error(
						call,
						"Calling a '#force_inline' %s that enables target features is not allowed at file scope",
						kind,
					)
				} else {
					e := sync.atomic_load(&c.curr_proc_decl.entity)
					assert(e != nil)
					assert(e.type.kind == Type_Proc)
					scope_features := e.type.Proc.enable_target_feature
					if !check_target_feature_is_superset_of(
						scope_features,
						pt.Proc.enable_target_feature,
						&invalid,
					) {
						begin_error_block()
						defer end_error_block()
						error(
							call,
							"Inlined %s enables target feature '%s', this requires the calling %s to at least enable the same feature",
							kind,
							invalid,
							kind,
						)
						error_line(
							"\tSuggested Example: @(enable_target_feature=\"%s\")\n",
							invalid,
						)
					}
				}
			}
		}
	}
	operand.expr = call
	{
		type_: ^Type
		if operand.expr != nil && operand.expr.kind == Ast_CallExpr {
			type_ = type_of_expr(operand.expr.CallExpr.proc_)
		}
		if type_ == nil {
			type_ = pt
		}
		type_ = base_type(type_)
		if type_.kind == Type_Proc &&
		   type_.Proc.optional_ok &&
		   type_.Proc.result_count > 0 {
			operand.mode = Addressing_OptionalOk
			operand.type = type_.Proc.results.Tuple.variables[0].type
			if operand.expr != nil && operand.expr.kind == Ast_CallExpr {
				operand.expr.CallExpr.optional_ok_one = true
			}
		}
	}
	proc_entity := entity_from_expr(call.CallExpr.proc_)
	is_objc_call :=
		proc_entity != nil &&
		proc_entity.kind == Entity_Procedure &&
		proc_entity.Procedure.is_objc_impl_or_import
	if is_objc_call {
		check_objc_call_expr(c, operand, call, proc_entity, pt)
	}
	return Expr_Expr
}

check_expr_with_type_hint :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	e: ^Ast,
	t: ^Type,
) {
	check_expr_base(c, o, e, t)
	check_not_tuple(c, o)
	err_str: string
	#partial switch o.mode {
	case Addressing_NoValue:
		err_str = "used as a value"
	case Addressing_Type:
		if t == nil || !is_type_typeid(t) {
			err_str = "is not an expression but a type, in this context it is ambiguous"
		}
	case Addressing_Builtin:
		err_str = "must be called"
	}
	if raw_data(err_str) != nil {
		str := expr_to_string(e)
		error(e, "'%s' %s", strings.to_string(str), err_str)
		gb_string_free(str)
		o.mode = Addressing_Invalid
	}
}

check_set_index_data :: proc(
	o: ^Operand,
	t: ^Type,
	indirection: bool,
	max_count: ^i64,
) -> bool {
	indirection := indirection
	#partial switch t.kind {
	case Type_Basic:
		if t.Basic.kind == Basic_string {
			if o.mode == Addressing_Constant {
				assert(o.value.kind == ExactValue_String)
				max_count^ = i64(len(o.value.value_string))
			}
			if o.mode != Addressing_Constant {
				o.mode = Addressing_Value
			}
			o.type = t_u8
			return true
		} else if t.Basic.kind == Basic_string16 {
			if o.mode == Addressing_Constant {
				assert(o.value.kind == ExactValue_String16)
				max_count^ = i64(o.value.value_string16.len)
			}
			if o.mode != Addressing_Constant {
				o.mode = Addressing_Value
			}
			o.type = t_u16
			return true
		} else if t.Basic.kind == Basic_UntypedString {
			if o.mode == Addressing_Constant {
				max_count^ = i64(len(o.value.value_string))
				o.type = t_u8
				return true
			}
			return false
		}
	case Type_MultiPointer:
		o.type = t.MultiPointer.elem
		if o.mode != Addressing_Constant {
			o.mode = Addressing_Variable
		}
		return true
	case Type_Array:
		max_count^ = t.Array.count
		if indirection {
			o.mode = Addressing_Variable
		} else if o.mode != Addressing_Variable &&
		   o.mode != Addressing_SoaVariable &&
		   o.mode != Addressing_Constant {
			// NOTE: an #soa element of array type keeps SoaVariable, so soa[i][j] stays an
			// lvalue. Its components are one per lane rather than contiguous, but a single
			// component still has a real address, the same one soa[i].y denotes.
			o.mode = Addressing_Value
		}
		o.type = t.Array.elem
		return true
	case Type_EnumeratedArray:
		max_count^ = i64(t.EnumeratedArray.count)
		if indirection {
			o.mode = Addressing_Variable
		} else if o.mode != Addressing_Variable && o.mode != Addressing_Constant {
			o.mode = Addressing_Value
		}
		o.type = t.EnumeratedArray.elem
		return true
	case Type_Matrix:
		if indirection {
			o.mode = Addressing_Variable
		} else if o.mode != Addressing_Variable {
			o.mode = Addressing_Value
		}
		if t.Matrix.is_row_major {
			max_count^ = t.Matrix.row_count
			o.type = alloc_type_array(t.Matrix.elem, t.Matrix.column_count)
		} else {
			max_count^ = t.Matrix.column_count
			o.type = alloc_type_array(t.Matrix.elem, t.Matrix.row_count)
		}
		return true
	case Type_Slice:
		o.type = t.Slice.elem
		if o.mode != Addressing_Constant {
			o.mode = Addressing_Variable
		}
		return true
	case Type_DynamicArray:
		o.type = t.DynamicArray.elem
		if o.mode != Addressing_Constant {
			o.mode = Addressing_Variable
		}
		return true
	case Type_FixedCapacityDynamicArray:
		o.type = t.FixedCapacityDynamicArray.elem
		if indirection {
			o.mode = Addressing_Variable
		} else if o.mode != Addressing_Variable && o.mode != Addressing_Constant {
			o.mode = Addressing_Value
		}
		return true
	case Type_Struct:
		if t.Struct.soa_kind != StructSoa_None {
			#partial switch t.Struct.soa_kind {
			case StructSoa_Fixed:
				max_count^ = i64(t.Struct.soa_count)
			case StructSoa_Slice, StructSoa_Dynamic:
				indirection = o.mode != Addressing_Constant
			case StructSoa_FixedCapacityDynamic:
			}
			o.type = t.Struct.soa_elem
			if o.mode == Addressing_SoaVariable ||
			   o.mode == Addressing_Variable ||
			   indirection {
				o.mode = Addressing_SoaVariable
			} else {
				o.mode = Addressing_Value
			}
			return true
		}
		return false
	}
	return false
}

ternary_compare_types :: proc(x: ^Type, y: ^Type) -> bool {
	if is_type_untyped_uninit(x) {
		return true
	} else if is_type_untyped_nil(x) && type_has_nil(y) {
		return true
	} else if is_type_untyped_uninit(y) {
		return true
	} else if is_type_untyped_nil(y) && type_has_nil(x) {
		return true
	}
	return are_types_identical(x, y)
}

check_range :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	is_for_loop: bool,
	x: ^Operand,
	y: ^Operand,
	inline_for_depth_: ^ExactValue,
	type_hint: ^Type = nil,
) -> bool {
	if !is_ast_range(node) {
		return false
	}
	assert(node.kind == Ast_BinaryExpr)
	ie := &node.BinaryExpr
	a := x
	b := y
	a_expr := ie.left
	b_expr := ie.right
	if type_hint == nil &&
	   arg_is_deferrable_untyped_expr(ie.left) &&
	   !arg_is_deferrable_untyped_expr(ie.right) {
		a = y
		b = x
		a_expr = ie.right
		b_expr = ie.left
	}
	check_expr_with_type_hint(c, a, a_expr, type_hint)
	if a.mode == Addressing_Invalid {
		return false
	}
	b_hint := type_hint
	if b_hint == nil && arg_is_deferrable_untyped_expr(b_expr) {
		b_hint = a.type
	}
	check_expr_with_type_hint(c, b, b_expr, b_hint)
	if b.mode == Addressing_Invalid {
		return false
	}
	convert_to_typed(c, x, y.type)
	if x.mode == Addressing_Invalid {
		return false
	}
	convert_to_typed(c, y, x.type)
	if y.mode == Addressing_Invalid {
		return false
	}
	convert_to_typed(c, x, default_type(y.type))
	if x.mode == Addressing_Invalid {
		return false
	}
	convert_to_typed(c, y, default_type(x.type))
	if y.mode == Addressing_Invalid {
		return false
	}
	if !are_types_identical(x.type, y.type) {
		if x.type != t_invalid && y.type != t_invalid {
			xt := type_to_string(x.type)
			yt := type_to_string(y.type)
			expr_str := expr_to_string(x.expr)
			error(
				ie.op,
				"Mismatched types in interval expression '%s' : '%s' vs '%s'",
				strings.to_string(expr_str),
				strings.to_string(xt),
				strings.to_string(yt),
			)
			gb_string_free(expr_str)
			gb_string_free(yt)
			gb_string_free(xt)
		}
		return false
	}
	type_ := x.type
	if is_for_loop {
		if !is_type_integer(type_) &&
		   !is_type_float(type_) &&
		   !is_type_enum(type_) {
			error(
				ie.op,
				"Only numerical types are allowed within interval expressions",
			)
			return false
		}
	} else {
		if !is_type_integer(type_) &&
		   !is_type_float(type_) &&
		   !is_type_pointer(type_) &&
		   !is_type_enum(type_) {
			error(
				ie.op,
				"Only numerical and pointer types are allowed within interval expressions",
			)
			return false
		}
	}
	if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
		a := x.value
		b := y.value
		assert(are_types_identical(x.type, y.type))
		op := Token_Lt
		#partial switch ie.op.kind {
		case Token_Ellipsis:
			op = Token_LtEq // ..
		case Token_RangeFull:
			op = Token_LtEq // ..=
		case Token_RangeHalf:
			op = Token_Lt // ..<
		case:
			error(ie.op, "Invalid range operator")
		}
		ok := compare_exact_values(op, a, b)
		if !ok {
			// TODO(bill): Better error message
			error(ie.op, "Invalid interval range")
			return false
		}
		inline_for_depth := exact_value_sub(b, a)
		if ie.op.kind != Token_RangeHalf {
			inline_for_depth = exact_value_increment_one(inline_for_depth)
		}
		if inline_for_depth_ != nil {
			inline_for_depth_^ = inline_for_depth
		}
	} else if inline_for_depth_ != nil {
		error(ie.op, "Interval expressions must be constant")
		return false
	}
	add_type_and_value(c, ie.left, x.mode, x.type, x.value)
	add_type_and_value(c, ie.right, y.mode, y.type, y.value)
	return true
}

check_is_operand_compound_lit_constant :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	field_type: ^Type,
) -> bool {
	if is_operand_nil(o^) {
		return true
	}
	if is_type_any(field_type) {
		return false
	}
	if field_type != nil && is_type_typeid(field_type) {
		if o.mode == Addressing_Type {
			add_type_info_type(c, o.type)
			return true
		}
	}
	if field_type != nil &&
	   o.type != nil &&
	   !are_types_identical(o.type, field_type) &&
	   check_is_assignable_to_using_subtype(o.type, field_type) > 0 {
		return false
	}
	expr := unparen_expr(o.expr)
	if expr != nil {
		e := strip_entity_wrapping(entity_from_expr(expr))
		if e != nil && e.kind == Entity_Procedure {
			return true
		}
		if expr.kind == Ast_ProcLit {
			value := exact_value_procedure(expr)
			value.variant_type = o.value.variant_type
			add_type_and_value(
				c,
				expr,
				Addressing_Constant,
				type_of_expr(expr),
				value,
			)
			return true
		}
		if e != nil && e.kind == Entity_Variable && e.Variable.is_rodata {
			// DeclInfo *d = e->decl_info;
			// TODO(bill): rodata inlining for non-indirect values
			// e.g. **NOT** []T{...}
		}
	}
	return o.mode == Addressing_Constant
}

attempt_implicit_selector_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	ise: ^AstImplicitSelectorExpr,
	th: ^Type,
) -> bool {
	if is_type_enum(th) {
		enum_type := base_type(th)
		assert(enum_type.kind == Type_Enum)
		name := ise.selector.Ident.interned
		e := scope_lookup_current(enum_type.Enum.scope, name)
		if e == nil {
			return false
		}
		assert(are_types_identical(base_type(e.type), enum_type))
		assert(e.kind == Entity_Constant)
		o.value = e.Constant.value
		o.mode = Addressing_Constant
		o.type = e.type
		return true
	}
	if is_type_union(th) {
		union_type := base_type(th)
		wait_for_record_signal(
			&union_type.Union.variants_wait_signal,
			&union_type.Union.checking_thread,
		)
		operands := make(
			[dynamic]Operand,
			0,
			len(union_type.Union.variants),
			temporary_allocator(),
		)
		defer delete(operands)
		for vt in union_type.Union.variants {
			x: Operand
			if attempt_implicit_selector_expr(c, &x, ise, vt) {
				append(&operands, x)
			}
		}
		if len(operands) == 1 {
			o^ = operands[0]
			return true
		}
	}
	return false
}

check_implicit_selector_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	assert(node.kind == Ast_ImplicitSelectorExpr)
	ise := &node.ImplicitSelectorExpr
	o.type = t_invalid
	o.expr = node
	o.mode = Addressing_Invalid
	if type_hint == nil {
		str := expr_to_string(node)
		error(
			node,
			"Cannot determine type for implicit selector expression '%s'",
			strings.to_string(str),
		)
		gb_string_free(str)
		return Expr_Expr
	}
	th := core_broadcastable_elem_type(type_hint)
	o.type = th
	ok := attempt_implicit_selector_expr(c, o, ise, th)
	if ok {
		bt := base_type(o.type)
		if bt.kind == Type_Enum {
			add_entity_use(
				c,
				ise.selector,
				scope_lookup_current(bt.Enum.scope, ise.selector.Ident.interned),
			)
		}
	} else {
		name := ise.selector.Ident.token.string
		if is_type_enum(th) {
			begin_error_block()
			defer end_error_block()
			bt := base_type(th)
			assert(bt.kind == Type_Enum)
			typ := type_to_string(th)
			defer gb_string_free(typ)
			error(
				node,
				"Undeclared name '%s' for type '%s'",
				name,
				strings.to_string(typ),
			)
			check_did_you_mean_type(name, &bt.Enum.fields)
		} else if is_type_bit_set(type_hint) &&
		   is_type_enum(type_hint.BitSet.elem) {
			begin_error_block()
			defer end_error_block()
			typ := type_to_string(type_hint)
			str := expr_to_string(node)
			error(node, "Cannot convert enum value to '%s'", strings.to_string(typ))
			error_line(
				"\tSuggestion: Did you mean '{ %s }'?\n",
				strings.to_string(str),
			)
			gb_string_free(typ)
			gb_string_free(str)
		} else {
			typ := type_to_string(type_hint)
			str := expr_to_string(node)
			error(
				node,
				"Invalid type '%s' for implicit selector expression '%s'",
				strings.to_string(typ),
				strings.to_string(str),
			)
			gb_string_free(str)
			gb_string_free(typ)
		}
	}
	o.expr = node
	return Expr_Expr
}

check_promote_optional_ok :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	val_type_: ^^Type,
	ok_type_: ^^Type,
	change_operand: bool = true,
) {
	#partial switch x.mode {
	case Addressing_MapIndex, Addressing_OptionalOk, Addressing_OptionalOkPtr:
		if val_type_ != nil {val_type_^ = x.type}
	case:
		if ok_type_ != nil {ok_type_^ = x.type}
		return
	}
	expr := unparen_expr(x.expr)
	if expr.kind == Ast_CallExpr {
		pt := base_type(type_of_expr(expr.CallExpr.proc_))
		if is_type_proc(pt) {
			tuple := pt.Proc.results
			if pt.Proc.result_count >= 2 {
				if ok_type_ != nil {ok_type_^ = tuple.Tuple.variables[1].type}
			}
			if change_operand {
				expr.CallExpr.optional_ok_one = false
				x.type = tuple
				add_type_and_value(c, x.expr, x.mode, tuple, x.value)
			}
			return
		}
	}
	tuple := make_optional_ok_type(x.type, true)
	if ok_type_ != nil {ok_type_^ = tuple.Tuple.variables[1].type}
	if change_operand {
		add_type_and_value(c, x.expr, x.mode, tuple, x.value)
		x.type = tuple
		assert(is_type_tuple(type_of_expr(x.expr)))
	}
}

check_matrix_index_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) {
	assert(node.kind == Ast_MatrixIndexExpr)
	ie := &node.MatrixIndexExpr
	check_expr(c, o, ie.expr)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&ie.expr.viral_state_flags),
	)
	if o.mode == Addressing_Invalid {
		o.expr = node
		return
	}
	t := base_type(type_deref(o.type))
	is_ptr := is_type_pointer(o.type)
	is_const := o.mode == Addressing_Constant
	if t.kind != Type_Matrix {
		str := expr_to_string(o.expr)
		type_str := type_to_string(o.type)
		defer gb_string_free(str)
		defer gb_string_free(type_str)
		if is_const {
			error(
				o.expr,
				"Cannot use matrix indexing on constant '%s' of type '%s'",
				strings.to_string(str),
				strings.to_string(type_str),
			)
		} else {
			error(
				o.expr,
				"Cannot use matrix indexing on '%s' of type '%s'",
				strings.to_string(str),
				strings.to_string(type_str),
			)
		}
		o.mode = Addressing_Invalid
		o.expr = node
		return
	}
	o.type = t.Matrix.elem
	if is_ptr {
		o.mode = Addressing_Variable
	} else if o.mode != Addressing_Variable {
		o.mode = Addressing_Value
	}
	if ie.row_index == nil {
		str := expr_to_string(o.expr)
		error(o.expr, "Missing row index for '%s'", strings.to_string(str))
		gb_string_free(str)
		o.mode = Addressing_Invalid
		o.expr = node
		return
	}
	if ie.column_index == nil {
		str := expr_to_string(o.expr)
		error(o.expr, "Missing column index for '%s'", strings.to_string(str))
		gb_string_free(str)
		o.mode = Addressing_Invalid
		o.expr = node
		return
	}
	row_count := t.Matrix.row_count
	column_count := t.Matrix.column_count
	row_index: i64
	column_index: i64
	row_ok := check_index_value(
		c,
		o,
		t,
		false,
		ie.row_index,
		row_count,
		&row_index,
		nil,
	)
	column_ok := check_index_value(
		c,
		o,
		t,
		false,
		ie.column_index,
		column_count,
		&column_index,
		nil,
	)
	if is_const &&
	   (ie.row_index.tav.mode != Addressing_Constant ||
			   ie.column_index.tav.mode != Addressing_Constant) {
		error(
			o.expr,
			"Cannot index constant matrix with non-constant indices '%s'",
			strings.to_string(expr_to_string(node)),
		)
	}
	_ = row_ok
	_ = column_ok
}

add_constant_switch_case :: proc(
	ctx: ^CheckerContext,
	seen: ^SeenMap,
	operand: Operand,
	use_expr: bool = true,
) {
	if operand.mode != Addressing_Constant {return}
	if operand.value.kind == ExactValue_Invalid {return}
	key := hash_exact_value(operand.value)
	assert(key != 0)
	count := multi_map_count(seen, key)
	if count != 0 {
		taps := make([]TypeAndToken, count, temporary_allocator())
		defer delete(taps)
		multi_map_get_all(seen, key, raw_data(taps))
		for i in 0 ..< count {
			tap := taps[i]
			to: Operand
			to.mode = Addressing_Value
			to.type = tap.type
			if !check_is_assignable_to_with_score(
				ctx,
				&to,
				operand.type,
				nil,
			) {continue}
			pos := tap.token.pos
			if use_expr {
				expr_str := expr_to_string(operand.expr)
				error(
					operand.expr,
					"Duplicate case '%s'\n\tprevious case at %s",
					strings.to_string(expr_str),
					token_pos_to_string(pos),
				)
				gb_string_free(expr_str)
			} else {
				error(
					operand.expr,
					"Duplicate case found with previous case at %s",
					token_pos_to_string(pos),
				)
			}
			return
		}
	}
	tap := TypeAndToken{operand.type, ast_token(operand.expr)}
	multi_map_insert(seen, key, tap)
}

add_to_seen_map_range :: proc(
	ctx: ^CheckerContext,
	seen: ^SeenMap,
	upper_op: TokenKind,
	x: ^Operand,
	lhs: ^Operand,
	rhs: ^Operand,
) {
	if is_type_enum(x.type) {
		// TODO(bill): Fix this logic so it's fast!!!
		v0 := exact_value_to_i64(lhs.value)
		v1 := exact_value_to_i64(rhs.value)
		v: Operand
		v.mode = Addressing_Constant
		v.type = x.type
		v.expr = x.expr
		bt := base_type(x.type)
		assert(bt.kind == Type_Enum)
		for vi := v0; vi <= v1; vi += 1 {
			if upper_op != Token_LtEq && vi == v1 {break}
			v.value = exact_value_i64(vi)
			add_constant_switch_case(ctx, seen, v)
		}
	} else {
		add_constant_switch_case(ctx, seen, lhs^)
		if upper_op == Token_LtEq {
			add_constant_switch_case(ctx, seen, rhs^)
		}
	}
}

add_to_seen_map_operand :: proc(
	ctx: ^CheckerContext,
	seen: ^SeenMap,
	x: ^Operand,
) {
	add_constant_switch_case(ctx, seen, x^)
}

add_type_switch_case :: proc(
	ctx: ^CheckerContext,
	seen: ^SeenMap,
	operand: Operand,
) {
	if operand.mode != Addressing_Type {return}
	key := uintptr(type_hash_canonical_type(operand.type))
	assert(key != 0)
	count := multi_map_count(seen, key)
	if count != 0 {
		taps := make([]TypeAndToken, count, temporary_allocator())
		defer delete(taps)
		multi_map_get_all(seen, key, raw_data(taps))
		for i in 0 ..< count {
			tap := taps[i]
			if !are_types_identical(tap.type, operand.type) {continue}
			pos := tap.token.pos
			expr_str := expr_to_string(operand.expr)
			error(
				operand.expr,
				"Duplicate case '%s'\n\tprevious case at %s",
				strings.to_string(expr_str),
				token_pos_to_string(pos),
			)
			gb_string_free(expr_str)
		}
	}
	tap := TypeAndToken{operand.type, ast_token(operand.expr)}
	multi_map_insert(seen, key, tap)
}

add_type_to_seen_map :: proc(
	ctx: ^CheckerContext,
	seen: ^SeenMap,
	x: ^Operand,
) {
	add_type_switch_case(ctx, seen, x^)
}

check_basic_directive_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	assert(node.kind == Ast_BasicDirective)
	bd := &node.BasicDirective
	kind := Expr_Expr
	o.mode = Addressing_Constant
	name := bd.name.string
	if name == "file" {
		file := get_file_path_string(bd.token.pos.file_id)
		switch build_context.source_code_location_info {
		case SourceCodeLocationInfo_Normal:
			file = path_prefix_map_apply(file)
		case SourceCodeLocationInfo_Obfuscated:
			file = obfuscate_string(file, "F")
		case SourceCodeLocationInfo_Filename:
			file = last_path_element(file)
		case SourceCodeLocationInfo_None:
			file = ""
		}
		o.type = t_untyped_string
		o.value = exact_value_string(file)
	} else if name == "directory" {
		file := get_file_path_string(bd.token.pos.file_id)
		path := dir_from_path(file)
		switch build_context.source_code_location_info {
		case SourceCodeLocationInfo_Normal:
			path = path_prefix_map_apply(path)
		case SourceCodeLocationInfo_Obfuscated:
			path = obfuscate_string(path, "D")
		case SourceCodeLocationInfo_Filename:
			path = last_path_element(path)
		case SourceCodeLocationInfo_None:
			path = ""
		}
		o.type = t_untyped_string
		o.value = exact_value_string(path)
	} else if name == "line" {
		line := bd.token.pos.line
		switch build_context.source_code_location_info {
		case SourceCodeLocationInfo_Normal:
		case SourceCodeLocationInfo_Obfuscated:
			line = obfuscate_i32(line)
		case SourceCodeLocationInfo_Filename:
		case SourceCodeLocationInfo_None:
			line = 0
		}
		o.type = t_untyped_integer
		o.value = exact_value_i64(i64(line))
	} else if name == "procedure" {
		if c.curr_proc_decl == nil {
			error(node, "#procedure may only be used within procedures")
			o.type = t_untyped_string
			o.value = exact_value_string("")
		} else {
			p := c.proc_name
			switch build_context.source_code_location_info {
			case SourceCodeLocationInfo_Normal:
			case SourceCodeLocationInfo_Obfuscated:
				p = obfuscate_string(p, "P")
			case SourceCodeLocationInfo_Filename:
			case SourceCodeLocationInfo_None:
				p = ""
			}
			o.type = t_untyped_string
			o.value = exact_value_string(p)
		}
	} else if name == "caller_location" {
		init_core_source_code_location(c.checker)
		error(
			node,
			"#caller_location may only be used as a default argument parameter",
		)
		o.type = t_source_code_location
		o.mode = Addressing_Value
	} else if name == "caller_expression" {
		error(
			node,
			"#caller_expression may only be used as a default argument parameter",
		)
		o.type = t_string
		o.mode = Addressing_Value
	} else if name == "branch_location" {
		if !c.in_defer {
			error(
				node,
				"#branch_location may only be used within a 'defer' statement",
			)
		} else if c.curr_proc_decl != nil {
			e := sync.atomic_load(&c.curr_proc_decl.entity)
			if e != nil {
				assert(e.kind == Entity_Procedure)
				e.Procedure.uses_branch_location = true
			}
		}
		o.type = t_source_code_location
		o.mode = Addressing_Value
	} else {
		if name == "location" {
			init_core_source_code_location(c.checker)
			error(
				node,
				"'#location' must be used as a call, i.e. #location(proc), where #location() defaults to the procedure in which it was used.",
			)
			o.type = t_source_code_location
			o.mode = Addressing_Value
		} else if name == "assert" ||
		   name == "defined" ||
		   name == "config" ||
		   name == "exists" ||
		   name == "load" ||
		   name == "load_hash" ||
		   name == "load_directory" ||
		   name == "load_or" {
			error(node, "'#%s' must be used as a call", name)
			o.type = t_invalid
			o.mode = Addressing_Invalid
		} else {
			error(node, "Unknown directive: #%s", name)
			o.type = t_invalid
			o.mode = Addressing_Invalid
		}
	}
	return kind
}

check_expr_as_value_for_ternary :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	e: ^Ast,
	type_hint: ^Type,
) {
	check_expr_base(c, o, e, type_hint)
	check_not_tuple(c, o)
	error_operand_no_value(o)
	#partial switch o.mode {
	case Addressing_Type:
		begin_error_block()
		defer end_error_block()
		expr_str := expr_to_string(o.expr)
		defer gb_string_free(expr_str)
		error(
			o.expr,
			"A type '%s' cannot be used as a runtime value",
			strings.to_string(expr_str),
		)
		error_line(
			"\tSuggestion: If a runtime 'typeid' is wanted, use 'typeid_of' to convert a type\n",
		)
		o.mode = Addressing_Invalid
	case Addressing_Builtin:
		begin_error_block()
		defer end_error_block()
		expr_str := expr_to_string(o.expr)
		defer gb_string_free(expr_str)
		error(
			o.expr,
			"A built-in procedure '%s' cannot be used as a runtime value",
			strings.to_string(expr_str),
		)
		error_line(
			"\tNote: Built-in procedures are implemented by the compiler and might not be actually instantiated procedures\n",
		)
		o.mode = Addressing_Invalid
	case Addressing_ProcGroup:
		begin_error_block()
		defer end_error_block()
		expr_str := expr_to_string(o.expr)
		defer gb_string_free(expr_str)
		error(
			o.expr,
			"Cannot use overloaded procedure '%s' as a runtime value",
			strings.to_string(expr_str),
		)
		error_line(
			"\tNote: Please specify which procedure in the procedure group to use, via cast or type inference\n",
		)
		o.mode = Addressing_Invalid
	}
}

check_ternary_if_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := Expr_Expr
	cond := Operand {
		mode = Addressing_Invalid,
	}
	assert(node.kind == Ast_TernaryIfExpr)
	te := &node.TernaryIfExpr
	check_expr(c, &cond, te.cond)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&te.cond.viral_state_flags),
	)
	if cond.mode != Addressing_Invalid && !is_type_boolean(cond.type) {
		begin_error_block()
		defer end_error_block()
		error(te.cond, "Non-boolean condition in ternary if expression")
		if is_type_simd_vector(cond.type) {
			error_line(
				"\tSuggestion: Use 'simd.select' a ternary-like operation is required\n",
			)
		}
	}
	x := Operand {
		mode = Addressing_Invalid,
	}
	y := Operand {
		mode = Addressing_Invalid,
	}
	if te.y == nil {
		check_expr_as_value_for_ternary(c, &x, te.x, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.x.viral_state_flags),
		)
		error(node, "A ternary expression must have an else clause")
		return kind
	}
	if type_hint == nil && arg_is_deferrable_untyped_expr(te.x) {
		check_expr_as_value_for_ternary(c, &y, te.y, nil)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.y.viral_state_flags),
		)
		th := is_type_typed(y.type) ? y.type : nil
		check_expr_as_value_for_ternary(c, &x, te.x, th)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.x.viral_state_flags),
		)
	} else {
		check_expr_as_value_for_ternary(c, &x, te.x, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.x.viral_state_flags),
		)
		th := type_hint
		if type_hint == nil && is_type_typed(x.type) {th = x.type}
		check_expr_as_value_for_ternary(c, &y, te.y, th)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.y.viral_state_flags),
		)
	}
	if (sync.atomic_load(&te.x.viral_state_flags) &
		   ViralStateFlag_ContainsDeferredProcedure) !=
	   0 {
		error(
			te.x,
			"Procedure calls that have an associated deferred procedure are not allowed within ternary expressions",
		)
	}
	if (sync.atomic_load(&te.y.viral_state_flags) &
		   ViralStateFlag_ContainsDeferredProcedure) !=
	   0 {
		error(
			te.y,
			"Procedure calls that have an associated deferred procedure are not allowed within ternary expressions",
		)
	}
	if x.mode == Addressing_Type || y.mode == Addressing_Type {
		type_expr := x.mode == Addressing_Type ? x.expr : y.expr
		type_string := expr_to_string(type_expr)
		error(
			node,
			"Type %s is invalid operand for ternary if expression",
			strings.to_string(type_string),
		)
		gb_string_free(type_string)
		return kind
	}
	use_type_hint := type_hint != nil && (is_operand_nil(x) || is_operand_nil(y))
	convert_to_typed(c, &x, use_type_hint ? type_hint : y.type)
	if x.mode == Addressing_Invalid {return kind}
	convert_to_typed(c, &y, use_type_hint ? type_hint : x.type)
	if y.mode == Addressing_Invalid {
		x.mode = Addressing_Invalid
		return kind
	}
	if x.mode == Addressing_Builtin && y.mode == Addressing_Builtin {
		if type_hint == nil {
			error(
				node,
				"Built-in procedures cannot be used within a ternary expression since they have no well-defined signature",
			)
			return kind
		}
	}
	if x.mode == Addressing_ProcGroup && y.mode == Addressing_ProcGroup {
		if type_hint == nil {
			error(
				node,
				"Procedure groups cannot be used within a ternary expression since they have no well-defined signature that can be inferred without a context",
			)
			return kind
		}
	}
	// NOTE(bill, 2023-01-30): Allow for expression like this:
	//     x: union{f32} = f32(123) if cond else nil
	if type_hint != nil && !is_type_any(type_hint) {
		if check_is_assignable_to(c, &x, type_hint) &&
		   check_is_assignable_to(c, &y, type_hint) {
			check_cast(c, &x, type_hint)
			check_cast(c, &y, type_hint)
		}
	}
	if !ternary_compare_types(x.type, y.type) {
		its := type_to_string(x.type)
		ets := type_to_string(y.type)
		error(
			node,
			"Mismatched types in ternary if expression, %s vs %s",
			strings.to_string(its),
			strings.to_string(ets),
		)
		gb_string_free(ets)
		gb_string_free(its)
		return kind
	}
	o.type = x.type
	if is_type_untyped_nil(o.type) ||
	   is_type_untyped_uninit(o.type) {o.type = y.type}
	o.mode = Addressing_Value
	o.expr = node
	if type_hint != nil && is_type_untyped(o.type) && !is_type_any(type_hint) {
		if check_cast_internal(c, &x, type_hint) &&
		   check_cast_internal(c, &y, type_hint) {
			convert_to_typed(c, o, type_hint)
			update_untyped_expr_type(c, node, type_hint, !is_type_untyped(type_hint))
			o.type = type_hint
		}
	}
	return kind
}

check_ternary_when_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := Expr_Expr
	cond: Operand
	assert(node.kind == Ast_TernaryWhenExpr)
	te := &node.TernaryWhenExpr
	check_expr(c, &cond, te.cond)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&te.cond.viral_state_flags),
	)
	if cond.mode != Addressing_Constant || !is_type_boolean(cond.type) {
		error(
			te.cond,
			"Expected a constant boolean condition in ternary when expression",
		)
		return kind
	}
	if cond.value.value_bool {
		check_expr_or_type(c, o, te.x, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&te.x.viral_state_flags),
		)
	} else {
		if te.y != nil {
			check_expr_or_type(c, o, te.y, type_hint)
			sync.atomic_or(
				&node.viral_state_flags,
				sync.atomic_load(&te.y.viral_state_flags),
			)
		} else {
			error(node, "A ternary when expression must have an else clause")
			return kind
		}
	}
	return kind
}

check_or_else_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	if node.kind != Ast_OrElseExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_OrElseExpr],
			ast_strings[node.kind],
		)
	}
	oe := &node.OrElseExpr
	name := oe.token.string
	arg := oe.x
	default_value := oe.y
	x, y: Operand
	mark_optional_ok_if_type_assertion(arg)

	// NOTE(bill, 2022-08-11): edge case to handle #load(path) or_else default
	if is_load_directive_call(arg) {
		res := check_load_directive(c, &x, arg, type_hint, false)
		// Allow for chaining of '#load(path) or_else #load(path)'
		if !(is_load_directive_call(default_value) &&
			   res == LoadDirective_Success) {
			y_is_diverging := false
			check_expr_base(c, &y, default_value, x.type)
			#partial switch y.mode {
			case Addressing_NoValue:
				if is_diverging_expr(y.expr) {
					// Allow
					y.mode = Addressing_Value
					y.type = x.type
					y_is_diverging = true
				} else {
					error_operand_no_value(&y)
					y.mode = Addressing_Invalid
				}
			case Addressing_Type:
				error_operand_not_expression(&y)
				y.mode = Addressing_Invalid
			}
			if y.mode == Addressing_Invalid {
				o.mode = Addressing_Value
				o.type = t_invalid
				o.expr = node
				return Expr_Expr
			}
			if !y_is_diverging {
				check_assignment(c, &y, x.type, name)
				if y.mode != Addressing_Constant {
					error(
						y.expr,
						"expected a constant expression on the right-hand side of 'or_else' in conjuction with '#load'",
					)
				}
			}
		}
		if res == LoadDirective_Success {
			o^ = x
		} else {
			o^ = y
		}
		o.expr = node
		return Expr_Expr
	}
	check_multi_expr_with_type_hint(c, &x, arg, type_hint)
	if x.mode == Addressing_Invalid {
		o.mode = Addressing_Value
		o.type = t_invalid
		o.expr = node
		return Expr_Expr
	}
	left_type, right_type: ^Type
	check_or_else_split_types(c, &x, name, &left_type, &right_type)
	add_type_and_value(c, arg, x.mode, x.type, x.value)
	y_is_diverging := false
	check_expr_base(c, &y, default_value, left_type)
	if sync.atomic_load(&default_value.viral_state_flags) &
		   ViralStateFlag_ContainsDeferredProcedure !=
	   0 {
		error(
			default_value,
			"Procedure calls that have an associated deferred procedure are not allowed on the right-hand side of 'or_else'",
		)
	}
	#partial switch y.mode {
	case Addressing_NoValue:
		if is_diverging_expr(y.expr) {
			// Allow
			y.mode = Addressing_Value
			y_is_diverging = true
		} else {
			error_operand_no_value(&y)
			y.mode = Addressing_Invalid
		}
	case Addressing_Type:
		error_operand_not_expression(&y)
		y.mode = Addressing_Invalid
	}
	if y.mode == Addressing_Invalid {
		o.mode = Addressing_Value
		o.type = t_invalid
		o.expr = node
		return Expr_Expr
	}
	if left_type != nil {
		if !y_is_diverging {
			if is_type_tuple(left_type) {
				if !is_type_tuple(y.type) {
					error(
						y.expr,
						"Found a single value where a %d-valued expression was expected",
						len(left_type.Tuple.variables),
					)
				} else if !are_types_identical(left_type, y.type) {
					xt := type_to_string(left_type)
					yt := type_to_string(y.type)
					error(
						y.expr,
						"Mismatched types, expected (%s), got (%s)",
						strings.to_string(xt),
						strings.to_string(yt),
					)
					gb_string_free(yt)
					gb_string_free(xt)
				}
			} else {
				check_assignment(c, &y, left_type, name)
			}
		}
	} else {
		if right_type == nil || !y_is_diverging {
			check_or_else_expr_no_value_error(c, name, x, type_hint)
		}
	}
	o.expr = node
	o.type = left_type
	if left_type != nil {
		o.mode = Addressing_Value
	} else if y_is_diverging {
		o.mode = Addressing_NoValue
	} else {
		o.mode = Addressing_Value
		o.type = t_invalid
	}
	return Expr_Expr
}

check_or_return_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	if node.kind != Ast_OrReturnExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_OrReturnExpr],
			ast_strings[node.kind],
		)
	}
	re := &node.OrReturnExpr
	name := re.token.string
	x: Operand
	mark_optional_ok_if_type_assertion(re.expr)
	check_multi_expr_with_type_hint(c, &x, re.expr, type_hint)
	if x.mode == Addressing_Invalid {
		o.mode = Addressing_Value
		o.type = t_invalid
		o.expr = node
		return Expr_Expr
	}
	left_type, right_type: ^Type
	check_or_return_split_types(c, &x, name, &left_type, &right_type)
	add_type_and_value(c, re.expr, x.mode, x.type, x.value)
	if right_type == nil {
		check_or_else_expr_no_value_error(c, name, x, type_hint)
	} else {
		proc_type := base_type(c.curr_proc_sig)
		assert(proc_type.kind == Type_Proc)
		result_type := proc_type.Proc.results
		if result_type == nil {
			error(
				node,
				"'%s' requires the current procedure to have at least one return value",
				name,
			)
		} else {
			assert(result_type.kind == Type_Tuple)
			vars := result_type.Tuple.variables
			end_type := vars[len(vars) - 1].type
			if len(vars) > 1 {
				if !proc_type.Proc.has_named_results {
					error(
						node,
						"'%s' within a procedure with more than 1 return value requires that the return values are named, allowing for early return",
						name,
					)
				}
			}
			rhs: Operand
			rhs.type = right_type
			rhs.mode = Addressing_Value
			if is_type_boolean(right_type) && is_type_boolean(end_type) {
				// NOTE(bill): allow implicit conversion between boolean types
				// within 'or_return' to improve the experience using third-party code
			} else if !check_is_assignable_to(c, &rhs, end_type) {
				begin_error_block()
				defer end_error_block()
				// TODO(bill): better error message
				a := type_to_string(right_type)
				b := type_to_string(end_type)
				ret_type := type_to_string(result_type)
				error(
					node,
					"Cannot assign end value of type '%s' to '%s' in '%s'",
					strings.to_string(a),
					strings.to_string(b),
					name,
				)
				if len(vars) == 1 {
					error_line(
						"\tProcedure return value type: %s\n",
						strings.to_string(ret_type),
					)
				} else {
					error_line(
						"\tProcedure return value types: (%s)\n",
						strings.to_string(ret_type),
					)
				}
				gb_string_free(ret_type)
				gb_string_free(b)
				gb_string_free(a)
			}
		}
	}
	o.expr = node
	o.type = left_type
	if left_type != nil {
		o.mode = Addressing_Value
	} else {
		o.mode = Addressing_NoValue
	}
	if c.curr_proc_sig == nil {
		error(node, "'%s' can only be used within a procedure", name)
	}
	if c.in_defer {
		error(node, "'or_return' cannot be used within a defer statement")
	}
	return Expr_Expr
}

check_or_branch_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	if node.kind != Ast_OrBranchExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_OrBranchExpr],
			ast_strings[node.kind],
		)
	}
	be := &node.OrBranchExpr
	name := be.token.string
	x: Operand
	mark_optional_ok_if_type_assertion(be.expr)
	check_multi_expr_with_type_hint(c, &x, be.expr, type_hint)
	if x.mode == Addressing_Invalid {
		o.mode = Addressing_Value
		o.type = t_invalid
		o.expr = node
		return Expr_Expr
	}
	left_type, right_type: ^Type
	check_or_return_split_types(c, &x, name, &left_type, &right_type)
	add_type_and_value(c, be.expr, x.mode, x.type, x.value)
	if right_type == nil {
		check_or_else_expr_no_value_error(c, name, x, type_hint)
	} else {
		if is_type_boolean(right_type) || type_has_nil(right_type) {
			// okay
		} else {
			s := type_to_string(right_type)
			error(
				node,
				"'%s' requires a boolean or nil-able type, got %s",
				name,
				strings.to_string(s),
			)
			gb_string_free(s)
		}
	}
	o.expr = node
	o.type = left_type
	if left_type != nil {
		o.mode = Addressing_Value
	} else {
		o.mode = Addressing_NoValue
	}
	if c.curr_proc_sig == nil {
		error(node, "'%s' can only be used within a procedure", name)
	}
	label := be.label
	#partial switch be.token.kind {
	case Token_or_break:
		sync.atomic_or(&node.viral_state_flags, ViralStateFlag_ContainsOrBreak)
		if (c.stmt_flags & Stmt_BreakAllowed) == 0 && label == nil {
			error(
				be.token,
				"'%s' only allowed in non-inline loops or 'switch' statements",
				name,
			)
		}
	case Token_or_continue:
		if (c.stmt_flags & Stmt_ContinueAllowed) == 0 && label == nil {
			error(be.token, "'%s' only allowed in non-inline loops", name)
		}
	}
	if label != nil {
		if c.in_defer {
			error(label, "A labelled '%s' cannot be used within a 'defer'", name)
			return Expr_Expr
		}
		if label.kind != Ast_Ident {
			error(label, "A branch statement's label name must be an identifier")
			return Expr_Expr
		}
		ident := label
		name := ident.Ident.token.string
		o: Operand
		e := check_ident(c, &o, ident, nil, nil, false)
		if e == nil {
			error(ident, "Undeclared label name: %s", name)
			return Expr_Expr
		}
		add_entity_use(c, ident, e)
		if e.kind != Entity_Label {
			error(ident, "'%s' is not a label", name)
			return Expr_Expr
		}
		parent := e.Label.parent
		assert(parent != nil)
		#partial switch parent.kind {
		case Ast_BlockStmt, Ast_IfStmt, Ast_SwitchStmt:
			if be.token.kind != Token_or_break {
				error(
					label,
					"Label '%s' can only be used with 'or_break'",
					e.token.string,
				)
			}
		case Ast_RangeStmt, Ast_ForStmt:
			if be.token.kind != Token_or_break &&
			   be.token.kind != Token_or_continue {
				error(
					label,
					"Label '%s' can only be used with 'or_break' and 'or_continue'",
					e.token.string,
				)
			}
		}
	}
	if c.in_defer {
		error(node, "'%s' cannot be used within a 'defer'", name)
	}
	return Expr_Expr
}

check_compound_literal_field_values :: proc(
	c: ^CheckerContext,
	elems: []^Ast,
	o: ^Operand,
	type_: ^Type,
	is_constant: ^bool,
) {
	bt := base_type(type_)
	fields_visited: StringSet
	defer string_set_destroy(&fields_visited)
	fields_visited_through_raw_union: StringMap(string)
	defer string_map_destroy(&fields_visited_through_raw_union)

	assignment_str := "structure literal"
	if bt.kind == Type_BitField {
		assignment_str = "'bit_field' literal"
	}

	for elem in elems {
		if elem.kind != Ast_FieldValue {
			error(
				elem,
				"Mixture of 'field = value' and value elements in a literal is not allowed",
			)
			continue
		}
		fv := &elem.FieldValue
		ident := fv.field
		if ident.kind == Ast_ImplicitSelectorExpr {
			expr_str := expr_to_string(ident)
			error(
				ident,
				"Field names do not start with a '.', remove the '.' from '%s' in %s",
				strings.to_string(expr_str),
				assignment_str,
			)
			gb_string_free(expr_str)
			ident = ident.ImplicitSelectorExpr.selector
		}
		if ident.kind != Ast_Ident {
			expr_str := expr_to_string(ident)
			error(
				elem,
				"Invalid field name '%s' in %s",
				strings.to_string(expr_str),
				assignment_str,
			)
			gb_string_free(expr_str)
			continue
		}
		name := ident.Ident.token.string
		interned := ident.Ident.interned
		sel := lookup_field(type_, interned, o.mode == Addressing_Type)
		is_unknown := sel.entity == nil
		if is_unknown {
			s := type_to_string(type_)
			error(ident, "Unknown field '%s' in %s", name, assignment_str)
			gb_string_free(s)
			continue
		}

		field: ^Entity
		if bt.kind == Type_Struct {
			field = bt.Struct.fields[sel.index[0]]
		} else if bt.kind == Type_BitField {
			field = bt.BitField.fields[sel.index[0]]
		} else {
			panic("Unknown type")
		}

		add_entity_use(c, ident, field)
		if string_set_update(&fields_visited, name) {
			if len(sel.index) > 1 {
				if found := string_map_get(
					&fields_visited_through_raw_union,
					sel.entity.token.string,
				); found != nil {
					error(
						ident,
						"Field '%s' is already initialized due to a previously assigned struct #raw_union field '%s'",
						sel.entity.token.string,
						found^,
					)
				} else {
					error(
						ident,
						"Duplicate or reused field '%s' in %s",
						sel.entity.token.string,
						assignment_str,
					)
				}
			} else {
				error(
					ident,
					"Duplicate field '%s' in %s",
					field.token.string,
					assignment_str,
				)
			}
			continue
		} else if found := string_map_get(
			&fields_visited_through_raw_union,
			sel.entity.token.string,
		); found != nil {
			error(
				ident,
				"Field '%s' is already initialized due to a previously assigned struct #raw_union field '%s'",
				sel.entity.token.string,
				found^,
			)
			continue
		}
		if sel.indirect {
			error(
				ident,
				"Cannot assign to the %d-nested anonymous indirect field '%s' in a %s",
				i32(len(sel.index)) - 1,
				name,
				assignment_str,
			)
			continue
		}

		if len(sel.index) > 1 {
			assert(bt.kind == Type_Struct)
			if is_constant^ {
				ft := type_
				for index in sel.index {
					bt := base_type(ft)
					#partial switch bt.kind {
					case Type_Struct:
						if bt.Struct.is_raw_union {
							is_constant^ = false
							break
						}
						ft = bt.Struct.fields[index].type
					case Type_Array:
						ft = bt.Array.elem
					case Type_BitField:
						// is_constant = false;
						ft = bt.BitField.fields[index].type
					case:
						fmt.panicf(
							"invalid type: %s",
							strings.to_string(type_to_string(ft)),
						)
					}
				}
				if is_constant^ && elem_cannot_be_constant(ft) {
					is_constant^ = false
				}
			}

			nested_ft := bt
			for index in sel.index {
				bt := base_type(nested_ft)
				#partial switch bt.kind {
				case Type_Struct:
					if bt.Struct.is_raw_union {
						for re in bt.Struct.fields {
							string_map_set(
								&fields_visited_through_raw_union,
								re.token.string,
								sel.entity.token.string,
							)
						}
					}
					nested_ft = bt.Struct.fields[index].type
				case Type_Array:
					nested_ft = bt.Array.elem
				case Type_BitField:
					nested_ft = bt.BitField.fields[index].type
				case:
					fmt.panicf(
						"invalid type %s",
						strings.to_string(type_to_string(nested_ft)),
					)
				}
			}
			field = sel.entity
		}

		o: Operand
		check_expr_or_type(c, &o, fv.value, field.type)
		if elem_cannot_be_constant(field.type) {
			is_constant^ = false
		}
		if is_constant^ {
			is_constant^ = check_is_operand_compound_lit_constant(c, &o, field.type)
		}
		if bt.kind == Type_BitField {
			if is_type_different_to_arch_endianness(field.type) {
				is_constant^ = false
			}
		}
		prev_bit_field_bit_size := c.bit_field_bit_size
		if field.kind == Entity_Variable &&
		   field.Variable.bit_field_bit_size != 0 {
			// HACK NOTE(bill): This is a bit of a hack, but it will work fine for this use case
			c.bit_field_bit_size = field.Variable.bit_field_bit_size
		}
		check_compound_literal_elem_fits(
			c,
			&o,
			field.type,
			type_,
			"field",
			assignment_str,
		)
		check_assignment(c, &o, field.type, assignment_str)
		c.bit_field_bit_size = prev_bit_field_bit_size
	}

	if bt.kind == Type_Struct &&
	   bt.Struct.is_all_or_none &&
	   len(elems) > 0 &&
	   len(bt.Struct.fields) > 0 {
		missing_fields: PtrSet(^Entity)
		defer ptr_set_destroy(&missing_fields)
		for field in bt.Struct.fields {
			name := field.token.string
			if is_blank_ident(name) || name == "" {
				continue
			}
			found := string_set_exists(&fields_visited, name)
			raw_union := string_map_get(&fields_visited_through_raw_union, name)
			if !found && raw_union == nil {
				ptr_set_add(&missing_fields, field)
			}
		}
		if len(missing_fields.entries) > 0 {
			expr := o.expr
			if expr == nil {
				assert(len(elems) > 0)
				expr = elems[len(elems) - 1]
			}
			begin_error_block()
			defer end_error_block()
			if build_context.terse_errors {
				fields_string := gb_string_make(heap_allocator(), "")
				defer gb_string_free(fields_string)
				i := 0
				for field in missing_fields.entries {
					if i > 0 {
						fields_string = gb_string_appendc(fields_string, ", ")
					}
					name := field.token.string
					fields_string = gb_string_append_length(
						fields_string,
						raw_data(name),
						len(name),
					)
					i += 1
				}
				error(
					expr,
					"All or none of the fields must be assigned to a struct with '#all_or_none' applied, missing fields: %s",
					strings.to_string(fields_string),
				)
			} else {
				error(
					expr,
					"All or none of the fields must be assigned to a struct with '#all_or_none' applied, missing fields:",
				)
				for field in missing_fields.entries {
					s := type_to_string(field.type)
					error_line("\t%s: %s\n", field.token.string, strings.to_string(s))
					gb_string_free(s)
				}
			}
		}
	}
}

is_expr_inferred_fixed_array :: proc(type_expr: ^Ast) -> bool {
	type_expr := unparen_expr(type_expr)
	if type_expr == nil {
		return false
	}
	// [?]Type
	if type_expr.kind == Ast_ArrayType && type_expr.ArrayType.count != nil {
		count := type_expr.ArrayType.count
		if count.kind == Ast_UnaryExpr &&
		   count.UnaryExpr.op.kind == Token_Question {
			return true
		}
	}
	return false
}

check_for_dynamic_literals :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	cl: ^AstCompoundLit,
) -> bool {
	if len(cl.elems) == 0 {
		return false
	}
	if (check_feature_flags(c, node) & OptInFeatureFlag_DynamicLiterals) == 0 &&
	   !build_context.dynamic_literals {
		begin_error_block()
		defer end_error_block()
		error(node, "Compound literals of dynamic types are disabled by default")
		error_line(
			"\tSuggestion: If you want to enable them for this specific file, add '#+feature dynamic-literals' at the top of the file\n",
		)
		error_line(
			"\tWarning: Please understand that dynamic literals will implicitly allocate using the current 'context.allocator' in that scope\n",
		)
		if build_context.ODIN_DEFAULT_TO_NIL_ALLOCATOR {
			error_line(
				"\tWarning: As '-default-to-panic-allocator' has been set, the dynamic compound literal may not be initialized as expected\n",
			)
		} else if build_context.ODIN_DEFAULT_TO_PANIC_ALLOCATOR {
			error_line(
				"\tWarning: As '-default-to-panic-allocator' has been set, the dynamic compound literal may not be initialized as expected\n",
			)
		}
		return false
	} else if c.curr_proc_decl != nil &&
	   c.curr_proc_calling_convention != ProcCC_Odin {
		if c.scope != nil && (sync.atomic_load(&c.scope.flags) & ScopeFlag_ContextDefined) == 0 {
			error(
				node,
				"Compound literals of dynamic types require a 'context' to defined",
			)
		}
	}
	return true
}

check_for_integer_division_by_zero :: proc(
	c: ^CheckerContext,
	node: ^Ast,
) -> IntegerDivisionByZeroKind {
	// TODO(bill): per file `#+feature` flags
	flags := check_feature_flags(c, node)
	if (flags & OptInFeatureFlag_IntegerDivisionByZero_Trap) != 0 {
		return IntegerDivisionByZero_Trap
	}
	if (flags & OptInFeatureFlag_IntegerDivisionByZero_Zero) != 0 {
		return IntegerDivisionByZero_Zero
	}
	if (flags & OptInFeatureFlag_IntegerDivisionByZero_Self) != 0 {
		return IntegerDivisionByZero_Self
	}
	if (flags & OptInFeatureFlag_IntegerDivisionByZero_AllBits) != 0 {
		return IntegerDivisionByZero_AllBits
	}
	return build_context.integer_division_by_zero_behaviour
}

check_compound_literal :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind: ExprKind = Expr_Expr
	cl := &node.CompoundLit
	if node.kind != Ast_CompoundLit {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_CompoundLit],
			ast_strings[node.kind],
		)
	}

	type := type_hint
	if type != nil && is_type_untyped(type) {
		type = nil
	}
	is_to_be_determined_array_count := false
	is_constant := true
	is_soa := false

	type_expr := cl.type

	used_type_hint_expr := false
	if type_expr == nil && c.type_hint_expr != nil {
		if is_expr_inferred_fixed_array(c.type_hint_expr) {
			type_expr = clone_ast(c.type_hint_expr)
			used_type_hint_expr = true
		}
	}

	if type_expr != nil {
		type = nil

		// [?]Type
		if type_expr.kind == Ast_ArrayType {
			count := type_expr.ArrayType.count
			if count != nil {
				if count.kind == Ast_UnaryExpr &&
				   count.UnaryExpr.op.kind == Token_Question {
					elem := check_type(c, type_expr.ArrayType.elem)

					is_simd_tag := false
					if type_expr.ArrayType.tag != nil {
						assert(type_expr.ArrayType.tag.kind == Ast_BasicDirective)
						is_simd_tag =
							type_expr.ArrayType.tag.BasicDirective.name.string == "simd"
					}
					if is_simd_tag {
						if !is_type_valid_vector_elem(elem) && !is_type_polymorphic(elem) {
							str := type_to_string(elem)
							error(
								type_expr.ArrayType.elem,
								"Invalid element type for #simd, expected an integer, float, boolean, or 'rawptr' with no specific endianness, got '%s'",
								strings.to_string(str),
							)
							gb_string_free(str)
							type = alloc_type_array(elem, -1)
						} else {
							type = alloc_type_simd_vector(-1, elem)
						}
					} else {
						type = alloc_type_array(elem, -1)
					}
					is_to_be_determined_array_count = true
				}
			} else if type_expr.ArrayType.tag == nil {
				type = alloc_type_slice(check_type(c, type_expr.ArrayType.elem))
			}
			if len(cl.elems) > 0 {
				if type_expr.ArrayType.tag != nil {
					tag := type_expr.ArrayType.tag
					assert(tag.kind == Ast_BasicDirective)
					name := tag.BasicDirective.name.string
					if name == "soa" {
						is_soa = true
						if count != nil &&
						   count.kind == Ast_UnaryExpr &&
						   count.UnaryExpr.op.kind == Token_Question {
							error(
								node,
								"#soa fixed length arrays must specify their length and cannot use ?",
							)
						}
					}
				}
			}
		}

		if type == nil {
			type = check_type(c, type_expr)
		}
	}

	if type == nil {
		error(node, "Missing type in compound literal")
		return kind
	}

	t := base_type(type)
	if is_type_polymorphic(t) {
		str := type_to_string(type)
		error(
			node,
			"Cannot use a polymorphic type for a compound literal, got '%s'",
			strings.to_string(str),
		)
		o.expr = node
		o.type = type
		gb_string_free(str)
		return kind
	}

	// An untyped `{...}` against a union: infer which variant it is by trial-checking the literal against each variant (muted, on a clone).
	// If exactly one matches, retarget to that variant and let the normal path build it (the surrounding assignment then wraps it into the union).
	// Otherwise report a clear error.
	if t.kind == Type_Union && cl.type == nil && len(cl.elems) > 0 {
		wait_for_record_signal(
			&t.Union.variants_wait_signal,
			&t.Union.checking_thread,
		)
		matches := make(
			[dynamic]^Type,
			0,
			len(t.Union.variants),
			temporary_allocator(),
		)
		for variant in t.Union.variants {
			trial: Operand
			muted_before: i64 = error_mute_count()
			begin_error_mute()
			check_expr_base(c, &trial, clone_ast(node), variant)
			end_error_mute()
			if trial.mode != Addressing_Invalid &&
			   error_mute_count() == muted_before {
				append(&matches, variant)
			}
		}
		if len(matches) == 1 {
			type = matches[0]
			t = base_type(type)
		} else {
			us := type_to_string(type)
			if len(matches) == 0 {
				error(
					node,
					"No variant of the union '%s' matches this compound literal",
					strings.to_string(us),
				)
			} else {
				begin_error_block()
				defer end_error_block()
				error(
					node,
					"Ambiguous compound literal for the union '%s'; it matches %d variants:",
					strings.to_string(us),
					len(matches),
				)
				for m in matches {
					ms := type_to_string(m)
					error_line("\t%s\n", strings.to_string(ms))
					gb_string_free(ms)
				}
				first := type_to_string(matches[0])
				error_line(
					"\tSuggestion: name the intended variant, e.g. '%s{...}'\n",
					strings.to_string(first),
				)
				gb_string_free(first)
			}
			gb_string_free(us)
			o.expr = node
			o.type = type
			return kind
		}
	}

	#partial switch t.kind {
	case Type_Struct:
		if len(cl.elems) == 0 {
			break // NOTE(bill): No need to init
		}

		if t.Struct.soa_kind == StructSoa_None {
			if t.Struct.is_raw_union {
				if len(cl.elems) > 0 {
					// NOTE: unions cannot be constant
					is_constant = elem_type_can_be_constant(t)

					if cl.elems[0].kind != Ast_FieldValue {
						type_str := type_to_string(type)
						error(
							node,
							"%s ('struct #raw_union') compound literals are only allowed to contain 'field = value' elements",
							strings.to_string(type_str),
						)
						gb_string_free(type_str)
					} else {
						if len(cl.elems) != 1 {
							type_str := type_to_string(type)
							error(
								node,
								"%s ('struct #raw_union') compound literals are only allowed to contain up to 1 'field = value' element, got %d",
								strings.to_string(type_str),
								len(cl.elems),
							)
							gb_string_free(type_str)
						} else {
							check_compound_literal_field_values(
								c,
								cl.elems,
								o,
								type,
								&is_constant,
							)
						}
					}
				}
				break
			}

			wait_for_record_signal(
				&t.Struct.fields_wait_signal,
				&t.Struct.checking_thread,
			)
			field_count: int = len(t.Struct.fields)
			min_field_count: int = len(t.Struct.fields)
			for i := min_field_count - 1; i >= 0; i -= 1 {
				e := t.Struct.fields[i]
				assert(e.kind == Entity_Variable)
				if e.Variable.param_value.kind != ParameterValue_Invalid {
					min_field_count -= 1
				} else {
					break
				}
			}

			if cl.elems[0].kind == Ast_FieldValue {
				check_compound_literal_field_values(c, cl.elems, o, type, &is_constant)
			} else {
				seen_field_value := false

				handled_elem_count: int = 0
				index: int = 0
				for elem in cl.elems {
					defer index += 1

					field: ^Entity = nil
					if elem.kind == Ast_FieldValue {
						seen_field_value = true
						error(
							elem,
							"Mixture of 'field = value' and value elements in a literal is not allowed",
						)
						continue
					} else if seen_field_value {
						error(
							elem,
							"Value elements cannot be used after a 'field = value'",
						)
						continue
					}
					if index >= field_count {
						error(
							elem,
							"Too many values in structure literal, expected %d, got %d",
							field_count,
							index + 1,
						)
						break
					}

					if field == nil {
						field = t.Struct.fields[index]
					}

					o: Operand
					check_multi_expr_with_type_hint(c, &o, elem, field.type)
					if is_type_tuple(o.type) {
						is_constant = false

						tt := &o.type.Tuple
						tuple_fits := true
						jj: int = 0
						for src_field in tt.variables {
							src_o := o
							src_o.type = src_field.type

							if index + jj >= field_count {
								continue
							}
							field = t.Struct.fields[index + jj]
							jj += 1

							if tuple_fits {
								tuple_fits = check_compound_literal_elem_fits(
									c,
									&src_o,
									field.type,
									type,
									"field",
									"structure literal",
								)
							}
							check_assignment(c, &src_o, field.type, "structure literal")
						}

						index += len(tt.variables) - 1

						handled_elem_count += len(tt.variables)
					} else {
						check_not_tuple(c, &o)

						if elem_cannot_be_constant(field.type) {
							is_constant = false
						}
						if is_constant {
							is_constant = check_is_operand_compound_lit_constant(
								c,
								&o,
								field.type,
							)
						}

						check_compound_literal_elem_fits(
							c,
							&o,
							field.type,
							type,
							"field",
							"structure literal",
						)
						check_assignment(c, &o, field.type, "structure literal")

						handled_elem_count += 1
					}
					if handled_elem_count > field_count {
						error(
							o.expr,
							"Expansion overflows structure literal, expected %d, got %d",
							field_count,
							handled_elem_count,
						)
						break
					}
				}
				if handled_elem_count < field_count {
					if min_field_count < field_count {
						if handled_elem_count < min_field_count {
							error(
								cl.close,
								"Too few values in structure literal, expected at least %d, got %d",
								min_field_count,
								handled_elem_count,
							)
						}
					} else if handled_elem_count != field_count {
						error(
							cl.close,
							"Too few values in structure literal, expected %d, got %d",
							field_count,
							handled_elem_count,
						)
					}
				}
			}

			break
		} else if t.Struct.soa_kind == StructSoa_Dynamic {
			// NOTE(bill): An #soa dynamic array is built up at run time, and a literal is a fixed set of elements.
			// A fixed set is an #soa slice or #soa array, and `append` adds one to a dynamic array.
			begin_error_block()
			defer end_error_block()
			type_str := type_to_string(type)
			elem_str := type_to_string(t.Struct.soa_elem)
			error(
				node,
				"'%s' cannot be a compound literal: an #soa dynamic array is built up at run time",
				strings.to_string(type_str),
			)
			error_line(
				"\tSuggestion: Write a fixed set of elements as '#soa[]%s{...}' or '#soa[N]%s{...}', and 'append' it, e.g. 'append(&d, #soa[]%s{...})'\n",
				strings.to_string(elem_str),
				strings.to_string(elem_str),
				strings.to_string(elem_str),
			)
			gb_string_free(elem_str)
			gb_string_free(type_str)
			break
		}
		/*fallthrough*/
		fallthrough

	case Type_Slice,
	     Type_Array,
	     Type_DynamicArray,
	     Type_SimdVector,
	     Type_Matrix,
	     Type_FixedCapacityDynamicArray:
		elem_type: ^Type = nil
		context_name: string
		max_type_count: i64 = -1
		if t.kind == Type_Struct {
			elem_type = t.Struct.soa_elem
			context_name = "#soa array literal"
			if t.Struct.soa_kind == StructSoa_Slice {
				context_name = "#soa slice literal"
			} else if !is_to_be_determined_array_count {
				max_type_count = i64(t.Struct.soa_count)
			}
			if t.Struct.soa_kind == StructSoa_FixedCapacityDynamic {
				context_name = "#soa fixed capacity dynamic array literal"
				is_constant = false
			}
		} else if t.kind == Type_Slice {
			elem_type = t.Slice.elem
			context_name = "slice literal"
		} else if t.kind == Type_Array {
			elem_type = t.Array.elem
			context_name = "array literal"
			if !is_to_be_determined_array_count {
				max_type_count = t.Array.count
			}
		} else if t.kind == Type_Array {
			elem_type = t.Array.elem
			context_name = "array literal"
			if !is_to_be_determined_array_count {
				max_type_count = t.Array.count
			}
		} else if t.kind == Type_DynamicArray {
			elem_type = t.DynamicArray.elem
			context_name = "dynamic array literal"
			is_constant = false
		} else if t.kind == Type_FixedCapacityDynamicArray {
			elem_type = t.FixedCapacityDynamicArray.elem
			context_name = "fixed capacity dynamic array literal"
			max_type_count = t.FixedCapacityDynamicArray.capacity
		} else if t.kind == Type_SimdVector {
			elem_type = t.SimdVector.elem
			context_name = "simd vector literal"
			if !is_to_be_determined_array_count {
				max_type_count = t.SimdVector.count
			}
		} else if t.kind == Type_Matrix {
			elem_type = t.Matrix.elem
			context_name = "matrix literal"
			max_type_count = t.Matrix.row_count * t.Matrix.column_count
		} else {
			panic("unreachable")
		}

		max: i64 = 0

		bet := base_type(elem_type)
		if !elem_type_can_be_constant(bet) {
			is_constant = false
		}

		if bet == t_invalid {
			break
		}

		if len(cl.elems) > 0 && cl.elems[0].kind == Ast_FieldValue {
			rc := range_cache_make(heap_allocator())
			defer range_cache_destroy(&rc)

			for elem in cl.elems {
				if elem.kind != Ast_FieldValue {
					error(
						elem,
						"Mixture of 'field = value' and value elements in a literal is not allowed",
					)
					continue
				}
				if elem.kind != Ast_FieldValue {
					fmt.assertf(
						false,
						"expected '%s' got '%s'",
						ast_strings[Ast_FieldValue],
						ast_strings[elem.kind],
					)
				}
				fv := &elem.FieldValue

				if is_ast_range(fv.field) {
					op := fv.field.BinaryExpr.op

					x: Operand
					y: Operand
					ok := check_range(c, fv.field, false, &x, &y, nil)
					if !ok {
						continue
					}
					if x.mode != Addressing_Constant ||
					   !is_type_integer(core_type(x.type)) {
						error(x.expr, "Expected a constant integer as an array field")
						continue
					}

					if y.mode != Addressing_Constant ||
					   !is_type_integer(core_type(y.type)) {
						error(y.expr, "Expected a constant integer as an array field")
						continue
					}

					lo: i64 = exact_value_to_i64(x.value)
					hi: i64 = exact_value_to_i64(y.value)
					max_index: i64 = hi
					if op.kind == Token_RangeHalf { 	// ..< (exclusive)
						hi -= 1
					} else { 	// .. (inclusive)
						max_index += 1
					}

					new_range := range_cache_add_range(&rc, lo, hi)
					if !new_range {
						error(
							elem,
							"Overlapping field range index %d %s %d for %s",
							lo,
							op.string,
							hi,
							context_name,
						)
						continue
					}

					if max_type_count >= 0 && (lo < 0 || lo >= max_type_count) {
						error(
							elem,
							"Index %d is out of bounds (0..<%d) for %s",
							lo,
							max_type_count,
							context_name,
						)
						continue
					}
					if max_type_count >= 0 && (hi < 0 || hi >= max_type_count) {
						error(
							elem,
							"Index %d is out of bounds (0..<%d) for %s",
							hi,
							max_type_count,
							context_name,
						)
						continue
					}

					if max < hi {
						max = max_index
					}

					operand: Operand
					check_expr_with_type_hint(c, &operand, fv.value, elem_type)
					check_compound_literal_elem_fits(
						c,
						&operand,
						elem_type,
						type,
						"element",
						context_name,
					)
					check_assignment(c, &operand, elem_type, context_name)

					if is_constant {
						is_constant = check_is_operand_compound_lit_constant(
							c,
							&operand,
							elem_type,
						)
					}
				} else {
					op_index: Operand
					check_expr(c, &op_index, fv.field)

					if op_index.mode != Addressing_Constant ||
					   !is_type_integer(core_type(op_index.type)) {
						error(elem, "Expected a constant integer as an array field")
						continue
					}
					// add_type_and_value(c, op_index.expr, op_index.mode, op_index.type, op_index.value);

					index: i64 = exact_value_to_i64(op_index.value)

					if max_type_count >= 0 && (index < 0 || index >= max_type_count) {
						error(
							elem,
							"Index %d is out of bounds (0..<%d) for %s",
							index,
							max_type_count,
							context_name,
						)
						continue
					}

					new_index := range_cache_add_index(&rc, index)
					if !new_index {
						error(elem, "Duplicate field index %d for %s", index, context_name)
						continue
					}

					if max < index + 1 {
						max = index + 1
					}

					operand: Operand
					check_expr_with_type_hint(c, &operand, fv.value, elem_type)
					check_compound_literal_elem_fits(
						c,
						&operand,
						elem_type,
						type,
						"element",
						context_name,
					)
					check_assignment(c, &operand, elem_type, context_name)

					if is_constant {
						is_constant = check_is_operand_compound_lit_constant(
							c,
							&operand,
							elem_type,
						)
					}
				}
			}

			cl.max_count = max
		} else {
			for index := 0; index < len(cl.elems); index += 1 {
				defer max += 1

				e := cl.elems[index]
				if e == nil {
					error(node, "Invalid literal element")
					continue
				}

				if e.kind == Ast_FieldValue {
					error(
						e,
						"Mixture of 'field = value' and value elements in a literal is not allowed",
					)
					continue
				}

				if 0 <= max_type_count && max_type_count <= i64(index) {
					error(
						e,
						"Index %d is out of bounds (>= %d) for %s",
						index,
						max_type_count,
						context_name,
					)
				}

				operand: Operand
				check_multi_expr_with_type_hint(c, &operand, e, elem_type)
				if is_type_tuple(operand.type) {
					is_constant = false
					tt := &operand.type.Tuple
					tuple_fits := true
					for jj in 0 ..< len(tt.variables) {
						oo := operand
						oo.type = tt.variables[jj].type
						if tuple_fits {
							tuple_fits = check_compound_literal_elem_fits(
								c,
								&oo,
								elem_type,
								type,
								"element",
								context_name,
							)
						}
						check_assignment(c, &oo, elem_type, context_name)
					}

					max += i64(len(tt.variables)) - 1
					if 0 <= max_type_count && max_type_count <= max {
						error(
							e,
							"Expansion reaches index %d which goes out of bounds (>= %d) for %s",
							max,
							max_type_count,
							context_name,
						)
					}
				} else {
					check_compound_literal_elem_fits(
						c,
						&operand,
						elem_type,
						type,
						"element",
						context_name,
					)
					check_assignment(c, &operand, elem_type, context_name)

					if is_constant {
						is_constant = check_is_operand_compound_lit_constant(
							c,
							&operand,
							elem_type,
						)
					}
				}
			}
		}

		if t.kind == Type_Array {
			if is_to_be_determined_array_count {
				t.Array.count = max
			} else if len(cl.elems) > 0 && cl.elems[0].kind != Ast_FieldValue {
				if 0 < max && max < t.Array.count {
					error(
						node,
						"Expected %d values for this array literal, got %d",
						t.Array.count,
						max,
					)
				}
			}
		} else if t.kind == Type_SimdVector {
			// the length laws cannot be applied until the literal has supplied the count
			if is_to_be_determined_array_count {
				t.SimdVector.count = max
				if max < 1 || !is_power_of_two(max) {
					error(
						node,
						"Invalid length for #simd, expected a power of two length, got '%d'",
						max,
					)
				} else if max > SIMD_ELEMENT_COUNT_MAX {
					error(
						node,
						"#simd support a maximum element count of %d, got %d",
						SIMD_ELEMENT_COUNT_MAX,
						max,
					)
				}
			}
		} else if t.kind == Type_Struct &&
		   t.Struct.soa_kind == StructSoa_FixedCapacityDynamic {
			if max > i64(t.Struct.soa_count) {
				error(
					node,
					"Expected a maximum of %d values for this #soa fixed capacity dynamic array, got %d",
					t.Struct.soa_count,
					max,
				)
			}
		} else if t.kind == Type_Struct && t.Struct.soa_kind == StructSoa_Slice {
			// NOTE(bill): An #soa slice literal is a slice of an #soa array of its elements, as a slice literal is of an array.
			if max > 0 {
				cl.soa_backing = make_soa_struct_fixed(
					c,
					nil,
					nil,
					elem_type,
					max,
					nil,
				)
			}
		} else if t.kind == Type_Struct {
			assert(t.Struct.soa_kind == StructSoa_Fixed)
			if is_to_be_determined_array_count {
				t.Struct.soa_count = i32(max)
			} else if len(cl.elems) > 0 && cl.elems[0].kind != Ast_FieldValue {
				if 0 < max && max < i64(t.Struct.soa_count) {
					error(
						node,
						"Expected %d values for this #soa array literal, got %d",
						t.Struct.soa_count,
						max,
					)
				}
			}
		} else if t.kind == Type_FixedCapacityDynamicArray {
			if max > t.FixedCapacityDynamicArray.capacity {
				error(
					node,
					"Expected a maximum of %d values for this fixed capacity dynamic array, got %d",
					t.FixedCapacityDynamicArray.capacity,
					max,
				)
			}
		}

		if t.kind == Type_SimdVector {
			if !is_constant {
				// error(node, "Expected all constant elements for a simd vector");
			}
		}

		if t.kind == Type_DynamicArray {
			if check_for_dynamic_literals(c, node, cl) {
				add_package_dependency(c, "runtime", "__dynamic_array_reserve")
				add_package_dependency(c, "runtime", "__dynamic_array_append")
			}
		}

		if t.kind == Type_Matrix {
			if len(cl.elems) > 0 && cl.elems[0].kind != Ast_FieldValue {
				if 0 < max && max < max_type_count {
					error(
						node,
						"Expected %d values for this matrix literal, got %d",
						max_type_count,
						max,
					)
				}
			}
		}

		cl.max_count = max

	case Type_EnumeratedArray:
		elem_type := t.EnumeratedArray.elem
		index_type := t.EnumeratedArray.index
		context_name := "enumerated array literal"
		max_type_count: i64 = t.EnumeratedArray.count

		index_type_str := type_to_string(index_type)
		defer gb_string_free(index_type_str)

		total_lo: i64 = exact_value_to_i64(t.EnumeratedArray.min_value^)
		total_hi: i64 = exact_value_to_i64(t.EnumeratedArray.max_value^)

		total_lo_string: string
		total_hi_string: string
		assert(is_type_enum(index_type))
		{
			bt := base_type(index_type)
			assert(bt.kind == Type_Enum)
			for f in bt.Enum.fields {
				if f.kind != Entity_Constant {
					continue
				}
				if len(total_lo_string) == 0 &&
				   compare_exact_values(
					   Token_CmpEq,
					   f.Constant.value,
					   t.EnumeratedArray.min_value^,
				   ) {
					total_lo_string = f.token.string
				}
				if len(total_hi_string) == 0 &&
				   compare_exact_values(
					   Token_CmpEq,
					   f.Constant.value,
					   t.EnumeratedArray.max_value^,
				   ) {
					total_hi_string = f.token.string
				}
				if len(total_lo_string) != 0 && len(total_hi_string) != 0 {
					break
				}
			}
		}

		max: i64 = 0

		bet := base_type(elem_type)
		if !elem_type_can_be_constant(bet) {
			is_constant = false
		}

		if bet == t_invalid {
			break
		}
		is_partial :=
			cl.tag != nil && (cl.tag.BasicDirective.name.string == "partial")

		seen: SeenMap // NOTE(bill): Multimap, Key: ExactValue
		defer multi_map_destroy(&seen)

		if len(cl.elems) > 0 && cl.elems[0].kind == Ast_FieldValue {
			rc := range_cache_make(heap_allocator())
			defer range_cache_destroy(&rc)

			for elem in cl.elems {
				if elem.kind != Ast_FieldValue {
					error(
						elem,
						"Mixture of 'field = value' and value elements in a literal is not allowed",
					)
					continue
				}
				if elem.kind != Ast_FieldValue {
					fmt.assertf(
						false,
						"expected '%s' got '%s'",
						ast_strings[Ast_FieldValue],
						ast_strings[elem.kind],
					)
				}
				fv := &elem.FieldValue

				if is_ast_range(fv.field) {
					op := fv.field.BinaryExpr.op

					x: Operand
					y: Operand
					ok := check_range(c, fv.field, false, &x, &y, nil, index_type)
					if !ok {
						continue
					}
					if x.mode != Addressing_Constant ||
					   !are_types_identical(x.type, index_type) {
						error(
							x.expr,
							"Expected a constant enum of type '%s' as an array field",
							strings.to_string(index_type_str),
						)
						continue
					}

					if y.mode != Addressing_Constant ||
					   !are_types_identical(x.type, index_type) {
						error(
							y.expr,
							"Expected a constant enum of type '%s' as an array field",
							strings.to_string(index_type_str),
						)
						continue
					}

					lo: i64 = exact_value_to_i64(x.value)
					hi: i64 = exact_value_to_i64(y.value)
					max_index: i64 = hi
					if op.kind == Token_RangeHalf {
						hi -= 1
					}

					new_range := range_cache_add_range(&rc, lo, hi)
					if !new_range {
						lo_str := expr_to_string(x.expr)
						hi_str := expr_to_string(y.expr)
						error(
							elem,
							"Overlapping field range index %s %s %s for %s",
							strings.to_string(lo_str),
							op.string,
							strings.to_string(hi_str),
							context_name,
						)
						gb_string_free(hi_str)
						gb_string_free(lo_str)
						continue
					}

					// NOTE(bill): These are sanity checks for invalid enum values
					if max_type_count >= 0 && (lo < total_lo || lo > total_hi) {
						lo_str := expr_to_string(x.expr)
						error(
							elem,
							"Index %s is out of bounds (%s .. %s) for %s",
							strings.to_string(lo_str),
							total_lo_string,
							total_hi_string,
							context_name,
						)
						gb_string_free(lo_str)
						continue
					}
					if max_type_count >= 0 && (hi < 0 || hi > total_hi) {
						hi_str := expr_to_string(y.expr)
						error(
							elem,
							"Index %s is out of bounds (%s .. %s) for %s",
							strings.to_string(hi_str),
							total_lo_string,
							total_hi_string,
							context_name,
						)
						gb_string_free(hi_str)
						continue
					}

					if max < hi {
						max = max_index
					}

					operand: Operand
					check_expr_with_type_hint(c, &operand, fv.value, elem_type)
					check_compound_literal_elem_fits(
						c,
						&operand,
						elem_type,
						type,
						"element",
						context_name,
					)
					check_assignment(c, &operand, elem_type, context_name)

					if is_constant {
						is_constant = check_is_operand_compound_lit_constant(
							c,
							&operand,
							elem_type,
						)
					}

					upper_op: TokenKind = Token_LtEq
					if op.kind == Token_RangeHalf {
						upper_op = Token_Lt
					}
					add_to_seen_map_range(c, &seen, upper_op, &x, &x, &y)
				} else {
					op_index: Operand
					check_expr_with_type_hint(c, &op_index, fv.field, index_type)

					if op_index.mode != Addressing_Constant ||
					   !are_types_identical(op_index.type, index_type) {
						error(
							op_index.expr,
							"Expected a constant enum of type '%s' as an array field",
							strings.to_string(index_type_str),
						)
						continue
					}

					index: i64 = exact_value_to_i64(op_index.value)

					if max_type_count >= 0 && (index < total_lo || index > total_hi) {
						idx_str := expr_to_string(op_index.expr)
						error(
							elem,
							"Index %s is out of bounds (%s .. %s) for %s",
							strings.to_string(idx_str),
							total_lo_string,
							total_hi_string,
							context_name,
						)
						gb_string_free(idx_str)
						continue
					}

					new_index := range_cache_add_index(&rc, index)
					if !new_index {
						idx_str := expr_to_string(op_index.expr)
						error(
							elem,
							"Duplicate field index %s for %s",
							strings.to_string(idx_str),
							context_name,
						)
						gb_string_free(idx_str)
						continue
					}

					if max < index + 1 {
						max = index + 1
					}

					operand: Operand
					check_expr_with_type_hint(c, &operand, fv.value, elem_type)
					check_compound_literal_elem_fits(
						c,
						&operand,
						elem_type,
						type,
						"element",
						context_name,
					)
					check_assignment(c, &operand, elem_type, context_name)

					if is_constant {
						is_constant = check_is_operand_compound_lit_constant(
							c,
							&operand,
							elem_type,
						)
					}

					add_to_seen_map_operand(c, &seen, &op_index)
				}
			}

			cl.max_count = max

		} else {
			index: int = 0
			for ; index < len(cl.elems); index += 1 {
				e := cl.elems[index]
				if e == nil {
					error(node, "Invalid literal element")
					continue
				}

				if e.kind == Ast_FieldValue {
					error(
						e,
						"Mixture of 'field = value' and value elements in a literal is not allowed",
					)
					continue
				}

				if 0 <= max_type_count && max_type_count <= i64(index) {
					error(
						e,
						"Index %d is out of bounds (>= %d) for %s",
						index,
						max_type_count,
						context_name,
					)
				}

				operand: Operand
				check_expr_with_type_hint(c, &operand, e, elem_type)
				check_compound_literal_elem_fits(
					c,
					&operand,
					elem_type,
					type,
					"element",
					context_name,
				)
				check_assignment(c, &operand, elem_type, context_name)

				if is_constant {
					is_constant = check_is_operand_compound_lit_constant(
						c,
						&operand,
						elem_type,
					)
				}
			}

			if max < i64(index) {
				max = i64(index)
			}
		}

		was_error := false
		if len(cl.elems) > 0 && cl.elems[0].kind != Ast_FieldValue {
			if 0 < max && max < t.EnumeratedArray.count {
				error(
					node,
					"Expected %d values for this enumerated array literal, got %d",
					t.EnumeratedArray.count,
					max,
				)
				was_error = true
			} else {
				error(
					node,
					"Enumerated array literals must only have 'field = value' elements, bare elements are not allowed",
				)
				was_error = true
			}
		}

		// NOTE(bill): Check for missing cases when `#partial literal` is not present
		if len(cl.elems) > 0 && !was_error && !is_partial {

			et := base_type(index_type)
			assert(et.kind == Type_Enum)
			fields := et.Enum.fields

			unhandled := make(
				[dynamic]^Entity,
				0,
				len(fields),
				temporary_allocator(),
			)
			defer delete(unhandled)

			for f in fields {
				if f.kind != Entity_Constant {
					continue
				}
				v := f.Constant.value
				hash := hash_exact_value(v)
				found := multi_map_find_first(&seen, hash)
				if found == nil {
					append(&unhandled, f)
				}
			}

			if len(unhandled) > 0 {
				begin_error_block()
				defer end_error_block()

				if len(unhandled) == 1 {
					error_no_newline(
						node,
						"Unhandled enumerated array case: %s",
						unhandled[0].token.string,
					)
				} else {
					error(node, "Unhandled enumerated array cases:")
					for i in 0 ..< len(unhandled) {
						f := unhandled[i]
						error_line("\t%s\n", f.token.string)
					}
				}

				if !build_context.terse_errors {
					error_line("\n")
					error_line(
						"\tSuggestion: Was '#partial %s{...}' wanted?\n",
						strings.to_string(type_to_string(type)),
					)
				}
			}
		}

	case Type_Basic:
		if !is_type_any(t) {
			if len(cl.elems) != 0 {
				s := type_to_string(t)
				error(
					node,
					"Illegal compound literal, %s cannot be used as a compound literal with fields",
					strings.to_string(s),
				)
				gb_string_free(s)
				is_constant = false
			}
			break
		}
		if len(cl.elems) == 0 {
			break // NOTE(bill): No need to init
		}
		{ 	// Checker values
			field_types: [2]^Type = {t_rawptr, t_typeid}
			field_count: int = 2
			if cl.elems[0].kind == Ast_FieldValue {
				fields_visited: [2]bool

				for i in 0 ..< len(cl.elems) {
					elem := cl.elems[i]
					if elem.kind != Ast_FieldValue {
						error(
							elem,
							"Mixture of 'field = value' and value elements in a 'any' literal is not allowed",
						)
						continue
					}
					if elem.kind != Ast_FieldValue {
						fmt.assertf(
							false,
							"expected '%s' got '%s'",
							ast_strings[Ast_FieldValue],
							ast_strings[elem.kind],
						)
					}
					fv := &elem.FieldValue
					if fv.field.kind != Ast_Ident {
						expr_str := expr_to_string(fv.field)
						error(
							elem,
							"Invalid field name '%s' in 'any' literal",
							strings.to_string(expr_str),
						)
						gb_string_free(expr_str)
						continue
					}
					name := fv.field.Ident.token.string
					interned := fv.field.Ident.interned

					sel := lookup_field(type, interned, o.mode == Addressing_Type)
					if sel.entity == nil {
						error(elem, "Unknown field '%s' in 'any' literal", name)
						continue
					}

					index: int = int(sel.index[0])

					if fields_visited[index] {
						error(elem, "Duplicate field '%s' in 'any' literal", name)
						continue
					}

					fields_visited[index] = true
					check_expr(c, o, fv.value)

					// NOTE(bill): 'any' literals can never be constant
					is_constant = false

					check_assignment(c, o, field_types[index], "'any' literal")
				}
			} else {
				for index in 0 ..< len(cl.elems) {
					elem := cl.elems[index]
					if elem.kind == Ast_FieldValue {
						error(
							elem,
							"Mixture of 'field = value' and value elements in a 'any' literal is not allowed",
						)
						continue
					}

					check_expr(c, o, elem)
					if index >= field_count {
						error(
							o.expr,
							"Too many values in 'any' literal, expected %d",
							field_count,
						)
						break
					}

					// NOTE(bill): 'any' literals can never be constant
					is_constant = false

					check_assignment(c, o, field_types[index], "'any' literal")
				}
				if len(cl.elems) < field_count {
					error(
						cl.close,
						"Too few values in 'any' literal, expected %d, got %d",
						field_count,
						len(cl.elems),
					)
				}
			}
		}

	case Type_Map:
		if len(cl.elems) == 0 {
			break
		}
		is_constant = false
		{ 	// Checker values
			key_is_typeid := is_type_typeid(t.Map.key)
			value_is_typeid := is_type_typeid(t.Map.value)

			for elem in cl.elems {
				if elem.kind != Ast_FieldValue {
					error(
						elem,
						"Only 'field = value' elements are allowed in a map literal",
					)
					continue
				}
				if elem.kind != Ast_FieldValue {
					fmt.assertf(
						false,
						"expected '%s' got '%s'",
						ast_strings[Ast_FieldValue],
						ast_strings[elem.kind],
					)
				}
				fv := &elem.FieldValue

				if key_is_typeid {
					check_expr_or_type(c, o, fv.field, t.Map.key)
				} else {
					check_expr_with_type_hint(c, o, fv.field, t.Map.key)
				}
				check_compound_literal_elem_fits(
					c,
					o,
					t.Map.key,
					type,
					"key",
					"map literal",
				)
				check_assignment(c, o, t.Map.key, "map literal")
				if o.mode == Addressing_Invalid {
					continue
				}

				if value_is_typeid {
					check_expr_or_type(c, o, fv.value, t.Map.value)
				} else {
					check_expr_with_type_hint(c, o, fv.value, t.Map.value)
				}
				check_compound_literal_elem_fits(
					c,
					o,
					t.Map.value,
					type,
					"value",
					"map literal",
				)
				check_assignment(c, o, t.Map.value, "map literal")
			}
		}

		if check_for_dynamic_literals(c, node, cl) {
			add_map_reserve_dependencies(c)
			add_map_set_dependencies(c)
		}

	case Type_BitSet:
		if len(cl.elems) == 0 {
			break // NOTE(bill): No need to init
		}
		et := base_type(t.BitSet.elem)
		field_count: int = 0
		if et != nil && et.kind == Type_Enum {
			field_count = len(et.Enum.fields)
		}

		for elem in cl.elems {
			if elem.kind == Ast_FieldValue {
				error(elem, "'field = value' in a bit_set literal is not allowed")
				is_constant = false
				continue
			}

			check_expr_with_type_hint(c, o, elem, et)

			if is_constant {
				is_constant = o.mode == Addressing_Constant
			}

			if elem.kind == Ast_BinaryExpr {
				#partial switch elem.BinaryExpr.op.kind {
				case Token_Or:
					{
						x := expr_to_string(elem.BinaryExpr.left)
						y := expr_to_string(elem.BinaryExpr.right)
						e := expr_to_string(elem)
						error(
							elem,
							"Was the following intended? '%s, %s'; if not, surround the expression with parentheses '(%s)'",
							strings.to_string(x),
							strings.to_string(y),
							strings.to_string(e),
						)
						gb_string_free(e)
						gb_string_free(y)
						gb_string_free(x)
					}
				}
			}

			check_assignment(c, o, t.BitSet.elem, "bit_set literal")
			if o.mode == Addressing_Constant {
				lower: i64 = t.BitSet.lower
				upper: i64 = t.BitSet.upper
				v: i64 = exact_value_to_i64(o.value)
				if lower <= v && v <= upper {
					// okay
				} else {
					s := expr_to_string(o.expr)
					error(
						elem,
						"Bit field value out of bounds, %s (%d) not in the range %d .. %d",
						strings.to_string(s),
						v,
						lower,
						upper,
					)
					gb_string_free(s)
					continue
				}
			}
		}
	case Type_BitField:
		if len(cl.elems) == 0 {
			break // NOTE(bill): No need to init
		}
		// is_constant = false;
		if cl.elems[0].kind != Ast_FieldValue {
			type_str := type_to_string(type)
			error(
				node,
				"%s ('bit_field') compound literals are only allowed to contain 'field = value' elements",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
		} else {
			check_compound_literal_field_values(c, cl.elems, o, type, &is_constant)
		}

	case:
		if len(cl.elems) == 0 {
			break // NOTE(bill): No need to init
		}

		str := type_to_string(type)
		error(node, "Invalid compound literal type '%s'", strings.to_string(str))
		gb_string_free(str)
		return kind
	}

	if is_constant {
		o.mode = Addressing_Constant

		if is_type_bit_set(type) {
			// NOTE(bill): Encode as an integer

			bt := base_type(type)
			bits: BigInt
			one: BigInt
			big_int_from_u64(&one, 1)

			for e in cl.elems {
				assert(e.kind != Ast_FieldValue)

				tav := type_and_value_of_expr(e)
				if tav.mode != Addressing_Constant {
					continue
				}
				if tav.value.kind != ExactValue_Integer {
					continue
				}
				v: i64 = big_int_to_i64(&tav.value.value_integer)
				lower: i64 = bt.BitSet.lower
				index := u64(v - lower)
				bit: BigInt
				big_int_from_u64(&bit, index)
				big_int_shl(&bit, &one, &bit)
				big_int_or(&bits, &bits, &bit)
			}
			o.value.kind = ExactValue_Integer
			o.value.value_integer = bits
		} else if is_type_constant_type(type) && len(cl.elems) == 0 {
			value := exact_value_compound(node)
			bt := core_type(type)
			if bt.kind == Type_Basic {
				if (bt.Basic.flags & BasicFlag_Boolean) != 0 {
					value = exact_value_bool(false)
				} else if (bt.Basic.flags & BasicFlag_Integer) != 0 {
					value = exact_value_i64(0)
				} else if (bt.Basic.flags & BasicFlag_Unsigned) != 0 {
					value = exact_value_i64(0)
				} else if (bt.Basic.flags & BasicFlag_Float) != 0 {
					value = exact_value_float(0)
				} else if (bt.Basic.flags & BasicFlag_Complex) != 0 {
					value = exact_value_complex(0, 0)
				} else if (bt.Basic.flags & BasicFlag_Quaternion) != 0 {
					value = exact_value_quaternion(0, 0, 0, 0)
				} else if (bt.Basic.flags & BasicFlag_Pointer) != 0 {
					value = exact_value_pointer(0)
				} else if (bt.Basic.flags & BasicFlag_String) != 0 {
					empty_string: string
					value = exact_value_string(empty_string)
				} else if (bt.Basic.flags & BasicFlag_Rune) != 0 {
					value = exact_value_i64(0)
				}
			}

			o.value = value
		} else {
			o.value = exact_value_compound(node)
		}
	} else {
		o.mode = Addressing_Value
	}
	o.type = type
	return kind
}

// type info for a union type assertion is read only by the panic of the single-value form
add_type_info_for_union_type_assertion :: proc(
	c: ^CheckerContext,
	node: ^Ast,
	union_type: ^Type,
	variant: ^Type,
) {
	if node.TypeAssertion.optional_ok ||
	   (c.state_flags & StateFlag_no_type_assert) != 0 {
		return
	}
	if build_context.no_type_assert {
		f := Ast_file(node)
		if f == nil || (f.feature_flags & OptInFeatureFlag_ForceTypeAssert) == 0 {
			return
		}
	}
	add_type_info_type(c, union_type)
	add_type_info_type(c, variant)
}

check_type_assertion :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := Expr_Expr
	if node.kind != Ast_TypeAssertion {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_TypeAssertion],
			ast_strings[node.kind],
		)
	}
	ta := &node.TypeAssertion
	check_expr(c, o, ta.expr)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&ta.expr.viral_state_flags),
	)

	if o.mode == Addressing_Invalid {
		o.expr = node
		return kind
	}
	if o.mode == Addressing_Constant {
		expr_str := expr_to_string(o.expr)
		error(
			o.expr,
			"A type assertion cannot be applied to a constant expression: '%s'",
			strings.to_string(expr_str),
		)
		gb_string_free(expr_str)
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}

	if is_type_untyped(o.type) {
		expr_str := expr_to_string(o.expr)
		error(
			o.expr,
			"A type assertion cannot be applied to an untyped expression: '%s'",
			strings.to_string(expr_str),
		)
		gb_string_free(expr_str)
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}

	src := type_deref(o.type)
	bsrc := base_type(src)
	if bsrc.kind == Type_Union {
		wait_for_record_signal(
			&bsrc.Union.variants_wait_signal,
			&bsrc.Union.checking_thread,
		)
	}

	end: {
		if ta.type != nil &&
		   ta.type.kind == Ast_UnaryExpr &&
		   ta.type.UnaryExpr.op.kind == Token_Question {
			if !is_type_union(src) {
				str := type_to_string(o.type)
				error(
					o.expr,
					"Type assertions with .? can only operate on unions, got %s",
					strings.to_string(str),
				)
				gb_string_free(str)
				o.mode = Addressing_Invalid
				o.expr = node
				return kind
			}

			if len(bsrc.Union.variants) != 1 && type_hint != nil {
				allowed := false
				for vt in bsrc.Union.variants {
					if are_types_identical(vt, type_hint) {
						allowed = true
						add_type_info_for_union_type_assertion(c, node, o.type, vt)
						break
					}
				}
				if allowed {
					o.type = type_hint
					o.mode = Addressing_OptionalOk
					break end
				}
			}

			if len(bsrc.Union.variants) != 1 {
				error(
					o.expr,
					"Type assertions with .? can only operate on unions with 1 variant, got %d",
					i64(len(bsrc.Union.variants)),
				)
				o.mode = Addressing_Invalid
				o.expr = node
				return kind
			}

			add_type_info_for_union_type_assertion(
				c,
				node,
				o.type,
				bsrc.Union.variants[0],
			)

			o.type = bsrc.Union.variants[0]
			o.mode = Addressing_OptionalOk
		} else {
			t := check_type(c, ta.type)
			dst := t

			if is_type_union(src) {
				ok := false
				for vt in bsrc.Union.variants {
					if are_types_identical(vt, dst) {
						ok = true
						break
					}
				}

				if !ok {
					vt := type_info_variant_shim_type(bsrc, dst)
					if vt != nil {
						type_str := expr_to_string(ta.type)
						warning(
							ta.type,
							"'.(%s)' on 'runtime.Type_Info.variant' is deprecated as it now holds pointers; use '.(^%s)'",
							strings.to_string(type_str),
							strings.to_string(type_str),
						)
						gb_string_free(type_str)

						add_type_info_for_union_type_assertion(c, node, o.type, vt)

						o.type = t
						o.mode = Addressing_OptionalOk
						break end
					}

					expr_str := expr_to_string(o.expr)
					dst_type_str := type_to_string(t)
					defer gb_string_free(expr_str)
					defer gb_string_free(dst_type_str)
					if len(bsrc.Union.variants) == 0 {
						error(
							o.expr,
							"Cannot type assert '%s' to '%s' as this is an empty union",
							strings.to_string(expr_str),
							strings.to_string(dst_type_str),
						)
					} else {
						error(
							o.expr,
							"Cannot type assert '%s' to '%s' as it is not a variant of that union",
							strings.to_string(expr_str),
							strings.to_string(dst_type_str),
						)
					}
					o.mode = Addressing_Invalid
					o.expr = node
					return kind
				}

				add_type_info_for_union_type_assertion(c, node, o.type, t)

				o.type = t
				o.mode = Addressing_OptionalOk
			} else if is_type_any(src) {
				o.type = t
				o.mode = Addressing_OptionalOk

				add_type_info_type(c, o.type)
				add_type_info_type(c, t)
			} else {
				str := type_to_string(o.type)
				error(
					o.expr,
					"Type assertions can only operate on unions and 'any', got %s",
					strings.to_string(str),
				)
				gb_string_free(str)
				o.mode = Addressing_Invalid
				o.expr = node
				return kind
			}
		}
	}

	if (c.state_flags & StateFlag_no_type_assert) == 0 {
		has_context := true
		if len(c.proc_name) == 0 && c.curr_proc_sig == nil {
			has_context = false
		} else if (sync.atomic_load(&c.scope.flags) & ScopeFlag_ContextDefined) ==
		   0 {
			has_context = false
		}

		if has_context {
			add_package_dependency(c, "runtime", "type_assertion_check_with_context")
			add_package_dependency(
				c,
				"runtime",
				"type_assertion_check2_with_context",
			)
		} else {
			add_package_dependency(c, "runtime", "type_assertion_check_contextless")
			add_package_dependency(c, "runtime", "type_assertion_check2_contextless")
		}
	}
	return kind
}

check_selector_call_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	if node.kind != Ast_SelectorCallExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_SelectorCallExpr],
			ast_strings[node.kind],
		)
	}
	se := &node.SelectorCallExpr
	// IMPORTANT NOTE(bill, 2020-05-22): This is a complete hack to get a shorthand which is extremely useful for vtables
	// COM APIs is a great example of where this kind of thing is extremely useful
	// General idea:
	//
	//     x->y(123)  ==  x.y(x, 123)
	//
	// How this has been implemented at the moment is quite hacky but it's done so to reduce need for huge backend changes
	// Just regenerating a new AST aids things
	//
	// TODO(bill): Is this a good hack or not?
	//
	// NOTE(bill, 2020-05-22): I'm going to regret this decision, ain't I?

	if se.modified_call {
		// Prevent double evaluation
		o.expr = node
		o.type = node.tav.type
		o.value = AstTypeAndValue_value(&node.tav)^
		o.mode = node.tav.mode
		return Expr_Expr
	}

	allow_arrow_right_selector_expr: bool
	allow_arrow_right_selector_expr = c.allow_arrow_right_selector_expr
	c.allow_arrow_right_selector_expr = true
	x: Operand
	kind := check_expr_base(c, &x, se.expr, nil)
	c.allow_arrow_right_selector_expr = allow_arrow_right_selector_expr

	if x.mode == Addressing_Invalid ||
	   (x.type == t_invalid && x.mode != Addressing_ProcGroup) {
		o.mode = Addressing_Invalid
		o.type = t_invalid
		o.expr = node
		return kind
	}
	if !is_type_proc(x.type) && x.mode != Addressing_ProcGroup {
		type_str := type_to_string(x.type)
		error(
			se.call,
			"Selector call expressions expect a procedure type for the call, got '%s'",
			strings.to_string(type_str),
		)
		gb_string_free(type_str)

		o.mode = Addressing_Invalid
		o.type = t_invalid
		o.expr = node
		return Expr_Stmt
	}

	if se.call.kind != Ast_CallExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[se.call.kind],
		)
	}
	ce := &se.call.CallExpr

	assert(x.expr.kind == Ast_SelectorExpr)

	first_arg := x.expr.SelectorExpr.expr
	assert(first_arg != nil)

	e := entity_of_node(se.expr)
	if !(e != nil &&
		   (e.kind == Entity_Procedure || e.kind == Entity_ProcGroup)) {
		first_arg.state_flags |= StateFlag_SelectorCallExpr
	}

	if e.kind != Entity_ProcGroup {
		pt := base_type(x.type)
		if pt.kind != Type_Proc {
			fmt.assertf(
				false,
				"%s %s %s",
				e.token.string,
				entity_strings[e.kind],
				strings.to_string(type_to_string(x.type)),
			)
		}
		first_type: ^Type
		first_arg_name: string
		if pt.Proc.param_count > 0 {
			f := pt.Proc.params.Tuple.variables[0]
			first_type = f.type
			first_arg_name = f.token.string
		}
		if len(first_arg_name) == 0 {
			first_arg_name = "_"
		}

		if first_type == nil {
			error(
				se.call,
				"Selector call expressions expect a procedure type for the call with at least 1 parameter",
			)
			o.mode = Addressing_Invalid
			o.type = t_invalid
			o.expr = node
			return Expr_Stmt
		}

		y: Operand
		y.mode = first_arg.tav.mode
		y.type = first_arg.tav.type
		y.value = AstTypeAndValue_value(&first_arg.tav)^

		if check_is_assignable_to(c, &y, first_type) {
			// Do nothing, it's valid
		} else {
			z := y
			z.type = type_deref(y.type)
			if check_is_assignable_to(c, &z, first_type) {
				// NOTE(bill): AST GENERATION HACK!
				op := Token {
					kind = Token_Pointer,
				}
				first_arg = ast_deref_expr(Ast_file(first_arg), first_arg, op)
			} else if y.mode == Addressing_Variable {
				w := y
				w.type = alloc_type_pointer(y.type)
				if check_is_assignable_to(c, &w, first_type) {
					// NOTE(bill): AST GENERATION HACK!
					op := Token {
						kind = Token_And,
					}
					first_arg = ast_unary_expr(Ast_file(first_arg), op, first_arg)
				}
			}
		}

		if len(ce.args) > 0 {
			fail := false
			first_is_field_value := ce.args[0].kind == Ast_FieldValue
			for arg in ce.args {
				mix := false
				if first_is_field_value {
					mix = arg.kind != Ast_FieldValue
				} else {
					mix = arg.kind == Ast_FieldValue
				}
				if mix {
					fail = true
					break
				}
			}
		}
	}

	modified_args := permanent_slice_make(^Ast, len(ce.args) + 1)
	modified_args[0] = first_arg
	copy(modified_args[1:], ce.args)
	ce.args = modified_args
	se.modified_call = true

	allow_arrow_right_selector_expr = c.allow_arrow_right_selector_expr
	c.allow_arrow_right_selector_expr = true
	check_expr_base(c, o, se.call, type_hint)
	c.allow_arrow_right_selector_expr = allow_arrow_right_selector_expr

	o.expr = node
	return Expr_Expr
}

check_index_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := Expr_Expr
	assert(node.kind == Ast_IndexExpr)
	ie := &node.IndexExpr
	check_expr(c, o, ie.expr)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&ie.expr.viral_state_flags),
	)
	if o.mode == Addressing_Invalid {
		o.expr = node
		return kind
	}

	t := base_type(type_deref(o.type))
	is_ptr := is_type_pointer(o.type)
	is_const := o.mode == Addressing_Constant

	if is_type_map(t) {
		key: Operand
		if is_type_typeid(t.Map.key) {
			check_expr_or_type(c, &key, ie.index, t.Map.key)
		} else {
			check_expr_with_type_hint(c, &key, ie.index, t.Map.key)
		}
		check_assignment(c, &key, t.Map.key, "map index")
		// if (key.mode == Addressing_Invalid) {
		// 	o->mode = Addressing_Invalid;
		// 	o->expr = node;
		// 	return kind;
		// }
		o.mode = Addressing_MapIndex
		o.type = t.Map.value
		o.expr = node
		add_map_get_dependencies(c)
		add_map_set_dependencies(c)
		return Expr_Expr
	}

	max_count: i64 = -1
	valid := check_set_index_data(o, t, is_ptr, &max_count)
	if is_const {
		if is_type_array(t) {
			// Okay
		} else if is_type_slice(t) {
			// Okay
		} else if is_type_enumerated_array(t) {
			// Okay
		} else if is_type_fixed_capacity_dynamic_array(t) {
			// Okay
		} else if is_type_string(t) {
			// Okay
		} else if is_type_matrix(t) {
			// Okay
		} else if is_type_soa_struct(t) && t.Struct.soa_kind != StructSoa_Dynamic {
			// Okay
		} else {
			valid = false
		}
	}

	if !valid {
		begin_error_block()
		defer end_error_block()
		str := expr_to_string(o.expr)
		type_str := type_to_string(o.type)
		defer gb_string_free(str)
		defer gb_string_free(type_str)
		if is_const {
			error(
				o.expr,
				"Cannot index constant '%s' of type '%s'",
				strings.to_string(str),
				strings.to_string(type_str),
			)
		} else {
			error(
				o.expr,
				"Cannot index '%s' of type '%s'",
				strings.to_string(str),
				strings.to_string(type_str),
			)
		}
		if is_type_simd_vector(o.type) {
			error_line(
				"\tSuggestion: Use 'simd.extract' or 'simd.replace' instead depending on the situation\n",
			)
		}
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}

	if ie.index == nil {
		str := expr_to_string(o.expr)
		error(o.expr, "Missing index for '%s'", strings.to_string(str))
		gb_string_free(str)
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}

	index_type_hint: ^Type
	if is_type_enumerated_array(t) {
		bt := base_type(t)
		assert(bt.kind == Type_EnumeratedArray)
		index_type_hint = bt.EnumeratedArray.index
	}

	index: i64 = 0
	ok := check_index_value(
		c,
		o,
		t,
		false,
		ie.index,
		max_count,
		&index,
		index_type_hint,
	)
	if is_const {
		if index < 0 {
			begin_error_block()
			defer end_error_block()
			str := expr_to_string(o.expr)
			error(
				o.expr,
				"Cannot index a constant '%s' with a variable index",
				strings.to_string(str),
			)
			if !build_context.terse_errors {
				error_line(
					"\tSuggestion: store the constant into a variable or index it with a constant index\n",
				)
			}
			gb_string_free(str)
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		} else if ok && !is_type_matrix(t) {
			tav := type_and_value_of_expr(ie.expr)
			value := tav.value
			o.mode = Addressing_Constant
			success := false
			finish := false
			o.value = get_constant_field_single(
				c,
				value,
				i32(index),
				&success,
				&finish,
			)
			if !success {
				begin_error_block()
				defer end_error_block()
				str := expr_to_string(o.expr)
				error(
					o.expr,
					"Cannot index a constant '%s' with index %d",
					strings.to_string(str),
					index,
				)
				if !build_context.terse_errors {
					error_line(
						"\tSuggestion: store the constant into a variable in order to index it with a variable index\n",
					)
				}
				gb_string_free(str)
				o.mode = Addressing_Invalid
				o.expr = node
				return kind
			}
		}
	}
	if type_hint != nil && is_type_matrix(t) {
		// TODO(bill): allow matrix columns to be assignable to other types which are the same internally
		// if a type hint exists
	}
	return kind
}

check_slice_expr :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := Expr_Stmt
	assert(node.kind == Ast_SliceExpr)
	se := &node.SliceExpr
	check_expr(c, o, se.expr)
	sync.atomic_or(
		&node.viral_state_flags,
		sync.atomic_load(&se.expr.viral_state_flags),
	)

	if o.mode == Addressing_Invalid {
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}

	valid := false
	max_count: i64 = -1
	t := base_type(type_deref(o.type))
	#partial switch t.kind {
	case Type_Basic:
		if t.Basic.kind == Basic_string || t.Basic.kind == Basic_UntypedString {
			valid = true
			if o.mode == Addressing_Constant {
				assert(o.value.kind == ExactValue_String)
				max_count = i64(len(o.value.value_string))
			}
			o.type = type_deref(o.type)
		} else if t.Basic.kind == Basic_string16 {
			valid = true
			if o.mode == Addressing_Constant {
				assert(o.value.kind == ExactValue_String16)
				max_count = i64(o.value.value_string16.len)
			}
			o.type = type_deref(o.type)
		}
	case Type_Array:
		valid = true
		max_count = t.Array.count
		if is_type_soa_pointer(o.type) {
			// #soa element pointer; the pointed element is scattered like soa[i] itself,
			// so it can't be sliced through the ptr (nor directly -> soa[i][:] is also rejected below)
			str := expr_to_string(node)
			error(
				node,
				"Cannot slice '%s' through an #soa pointer, element is not contiguous in memory",
				strings.to_string(str),
			)
			gb_string_free(str)
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		}
		if o.mode != Addressing_Variable && !is_type_pointer(o.type) {
			str := expr_to_string(node)
			error(
				node,
				"Cannot slice array '%s', value is not addressable",
				strings.to_string(str),
			)
			gb_string_free(str)
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		}
		o.type = alloc_type_slice(t.Array.elem)
	case Type_MultiPointer:
		valid = true
		o.type = type_deref(o.type)
	case Type_Slice:
		valid = true
		o.type = type_deref(o.type)
	case Type_DynamicArray:
		valid = true
		o.type = alloc_type_slice(t.DynamicArray.elem)
	case Type_FixedCapacityDynamicArray:
		valid = true
		if o.mode != Addressing_Variable && !is_type_pointer(o.type) {
			str := expr_to_string(node)
			error(
				node,
				"Cannot slice a fixed capacity dynamic array '%s', value is not addressable",
				strings.to_string(str),
			)
			gb_string_free(str)
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		}
		o.type = alloc_type_slice(t.FixedCapacityDynamicArray.elem)
	case Type_Struct:
		if is_type_soa_struct(t) {
			valid = true
			if t.Struct.soa_kind == StructSoa_Fixed {
				max_count = i64(t.Struct.soa_count)
			}
			if soa_has_inline_fields(t) {
				if o.mode != Addressing_Variable && !is_type_pointer(o.type) {
					str := expr_to_string(node)
					error(
						node,
						"Cannot slice #soa array '%s', value is not addressable",
						strings.to_string(str),
					)
					gb_string_free(str)
					o.mode = Addressing_Invalid
					o.expr = node
					return kind
				}
			}
			o.type = make_soa_struct_slice(c, nil, nil, t.Struct.soa_elem)
		}
	case Type_EnumeratedArray:
		{
			begin_error_block()
			defer end_error_block()
			str := expr_to_string(o.expr)
			type_str := type_to_string(o.type)
			error(
				o.expr,
				"Cannot slice '%s' of type '%s', as enumerated arrays cannot be sliced",
				strings.to_string(str),
				strings.to_string(type_str),
			)
			error_line(
				"\tSuggestion: Slicing an enumerated array does not make much sense, but if you need such a construct, use 'slice.enumerated_array'\n",
			)
			gb_string_free(type_str)
			gb_string_free(str)
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		}
	}

	if !valid {
		str := expr_to_string(o.expr)
		type_str := type_to_string(o.type)
		error(
			o.expr,
			"Cannot slice '%s' of type '%s'",
			strings.to_string(str),
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		gb_string_free(str)
		o.mode = Addressing_Invalid
		o.expr = node
		return kind
	}
	if se.low == nil && se.high != nil {
		// It is okay to continue as it will assume the 1st index is zero
	}
	indices: [2]i64
	nodes := [2]^Ast{se.low, se.high}
	for i in 0 ..< len(nodes) {
		index := max_count
		if nodes[i] != nil {
			capacity: i64 = -1
			if max_count >= 0 {
				capacity = max_count
			}
			j: i64 = 0
			if check_index_value(c, o, t, true, nodes[i], capacity, &j) {
				index = j
			}
			sync.atomic_or(
				&node.viral_state_flags,
				sync.atomic_load(&nodes[i].viral_state_flags),
			)
		} else if i == 0 {
			index = 0
		}
		indices[i] = index
	}
	invalid_indices := false
	for i in 0 ..< len(indices) {
		a := indices[i]
		for j := i + 1; j < len(indices); j += 1 {
			b := indices[j]
			if a > b && b >= 0 {
				error(se.close, "Invalid slice indices: [%d > %d]", a, b)
				invalid_indices = true
			}
		}
	}
	if max_count < 0 {
		if o.mode == Addressing_Constant {
			s := expr_to_string(se.expr)
			error(se.expr, "Cannot slice constant value '%s'", strings.to_string(s))
			gb_string_free(s)
		}
	}
	if t.kind == Type_MultiPointer && se.high != nil {
		/*
			x[:]   -> [^]T
			x[i:]  -> [^]T
			x[:n]  -> []T
			x[i:n] -> []T
		*/
		o.type = alloc_type_slice(t.MultiPointer.elem)
	}
	o.mode = Addressing_Value
	if is_type_string(t) && max_count >= 0 && !invalid_indices {
		all_constant := true
		for i in 0 ..< len(nodes) {
			if nodes[i] != nil {
				tav := type_and_value_of_expr(nodes[i])
				if tav.mode != Addressing_Constant {
					all_constant = false
					break
				}
			}
		}
		if !all_constant {
			begin_error_block()
			defer end_error_block()
			str := expr_to_string(o.expr)
			error(
				o.expr,
				"Cannot slice '%s' with non-constant indices",
				strings.to_string(str),
			)
			if !build_context.terse_errors {
				error_line(
					"\tSuggestion: store the constant into a variable in order to index it with a variable index\n",
				)
			}
			gb_string_free(str)
			o.mode = Addressing_Value // NOTE(bill): Keep subsequent values going without erring
			o.expr = node
			return kind
		}
		o.mode = Addressing_Constant
		o.type = t
		if o.value.kind == ExactValue_String16 {
			s := o.value.value_string16
			fmt.assertf(
				indices[0] <= indices[1] && indices[1] <= i64(s.len),
				"%d..%d..%d",
				indices[0],
				indices[1],
				s.len,
			)
			o.value = exact_value_string16(
				String16{&s.text[int(indices[0])], int(indices[1] - indices[0])},
			)
		} else {
			s: string
			if o.value.kind == ExactValue_String {
				s = o.value.value_string
			}
			fmt.assertf(
				indices[0] <= indices[1] && indices[1] <= i64(len(s)),
				"%d..%d..%d",
				indices[0],
				indices[1],
				len(s),
			)
			o.value = exact_value_string(s[int(indices[0]):int(indices[1])])
		}
	}
	return kind
}

check_expr_base_internal :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	prev_state_flags := c.state_flags
	defer c.state_flags = prev_state_flags
	if node.state_flags != 0 {
		in_ := node.state_flags
		out := c.state_flags

		if (in_ & StateFlag_no_bounds_check) != 0 {
			out |= StateFlag_no_bounds_check
			out &~= StateFlag_bounds_check
		} else if (in_ & StateFlag_bounds_check) != 0 {
			out |= StateFlag_bounds_check
			out &~= StateFlag_no_bounds_check
		}

		if (in_ & StateFlag_no_type_assert) != 0 {
			out |= StateFlag_no_type_assert
			out &~= StateFlag_type_assert
		} else if (in_ & StateFlag_type_assert) != 0 {
			out |= StateFlag_type_assert
			out &~= StateFlag_no_type_assert
		}

		c.state_flags = out
	}

	kind := Expr_Stmt

	o.mode = Addressing_Invalid
	o.type = t_invalid
	o.value = ExactValue {
		kind = ExactValue_Invalid,
	}

	#partial switch node.kind {
	case:
		return kind

	case Ast_BadExpr:
		be := &node.BadExpr
		return kind

	case Ast_HelperType:
		ht := &node.HelperType
		type := check_type(c, ht.type)
		if type != nil && type != t_invalid {
			o.mode = Addressing_Type
			o.type = type
		}
		o.expr = node
		return kind

	case Ast_AsmTemplate:
		at := &node.AsmTemplate
		error(
			node,
			"'asm' templates must either be defined as a declaration or within a procedure call directly",
		)
		o.mode = Addressing_NoValue
		o.type = nil
		o.expr = node
		return kind

	case Ast_Implicit:
		i := &node.Implicit
		#partial switch i.kind {
		case Token_context:
			{
				if len(c.proc_name) == 0 && c.curr_proc_sig == nil {
					error(node, "'context' is only allowed within procedures")
					return kind
				}
				if unparen_expr(c.assignment_lhs_hint) == node {
					sync.atomic_or(&c.scope.flags, ScopeFlag_ContextDefined)}

				if (sync.atomic_load(&c.scope.flags) & ScopeFlag_ContextDefined) == 0 {
					error(node, "'context' has not been defined within this scope")
					// Continue with value
				}

				init_core_context(c.checker)
				o.mode = Addressing_Context
				o.type = t_context
			}

		case:
			error(node, "Illegal implicit name '%s'", i.string)
			return kind
		}

	case Ast_Ident:
		i := &node.Ident
		check_ident(c, o, node, nil, type_hint, false)
		{
			entity := sync.atomic_load(&node.Ident.entity)
			if entity != nil && entity.kind == Entity_Label {
				name := entity.token.string
				error(
					node,
					"'%s' is a label and cannot be used as an expression",
					name,
				)
				o.mode = Addressing_Invalid
			}
		}

	case Ast_Uninit:
		u := &node.Uninit
		o.mode = Addressing_Value
		o.type = t_untyped_uninit
		error(
			node,
			"Global variables will always be zeroed if left unassigned, --- is disallowed",
		)

	case Ast_BasicLit:
		bl := &node.BasicLit
		t := t_invalid
		#partial switch AstTypeAndValue_value(&node.tav).kind {
		case ExactValue_String:
			t = t_untyped_string
		case ExactValue_String16:
			t = t_string16 // TODO(bill): determine this correctly
		case ExactValue_Float:
			t = t_untyped_float
		case ExactValue_Rational:
			t = t_untyped_float // exact decimal float literal
		case ExactValue_Complex:
			t = t_untyped_complex
		case ExactValue_Quaternion:
			t = t_untyped_quaternion
		case ExactValue_Integer:
			t = t_untyped_integer
			if bl.token.kind == Token_Rune {
				t = t_untyped_rune
			} else if string_contains_char(bl.token.string, '.') {
				// NOTE(bill): A floating-point literal whose value happens to be an integer (e.g. `98765.0e309`) keeps
				// its exact value as an integer, but still defaults to untyped float because it was written in floating-point form.
				t = t_untyped_float
			}
		case:
			panic("Unhandled value type for basic literal")
		}

		o.mode = Addressing_Constant
		o.type = t
		o.value = AstTypeAndValue_value(&node.tav)^

	case Ast_BasicDirective:
		bd := &node.BasicDirective
		kind = check_basic_directive_expr(c, o, node, type_hint)

	case Ast_ProcGroup:
		pg := &node.ProcGroup
		error(node, "Illegal use of a procedure group")
		o.mode = Addressing_Invalid

	case Ast_AsmGroup:
		ag := &node.AsmGroup
		error(node, "Illegal use of a asm group")
		o.mode = Addressing_Invalid

	case Ast_ProcLit:
		pl := &node.ProcLit
		ctx := c^

		decl: ^DeclInfo = nil
		type := alloc_type(Type_Proc)
		check_open_scope(&ctx, pl.type)
		{
			poly_dep_capture_unreplayable(c)
			decl = make_decl_info(ctx.scope, ctx.decl)
			init_decl_info_proc(decl, node)
			if c.in_proc_sig {
				decl.proc_.enclosing_signature = c.curr_proc_sig
			}
			ctx.decl = decl
			defer ctx.decl = ctx.decl.parent

			if pl.tags != 0 {
				error(node, "A procedure literal cannot have tags")
				pl.tags = 0 // TODO(bill): Should I zero this?!
			}

			check_procedure_type(&ctx, type, pl.type, nil)
			if !is_type_proc(type) {
				str := expr_to_string(node)
				error(node, "Invalid procedure literal '%s'", strings.to_string(str))
				gb_string_free(str)
				check_close_scope(&ctx)
				return kind
			}

			if pl.body == nil {
				error(node, "A procedure literal must have a body")
				return kind
			}

			pl.decl = decl
			declares_polymorphic_params :=
				pl.type.kind == Ast_ProcType && pl.type.ProcType.generic
			if !type.Proc.is_polymorphic ||
			   (declares_polymorphic_params && !c.in_proc_sig) {
				check_procedure_later(
					ctx.checker,
					ctx.file,
					empty_token,
					decl,
					type,
					pl.body,
					pl.tags,
				)
			}
		}
		check_close_scope(&ctx)

		o.mode = Addressing_Value
		o.type = type
		o.value = exact_value_procedure(node)

	case Ast_TernaryIfExpr:
		te := &node.TernaryIfExpr
		kind = check_ternary_if_expr(c, o, node, type_hint)

	case Ast_TernaryWhenExpr:
		te := &node.TernaryWhenExpr
		kind = check_ternary_when_expr(c, o, node, type_hint)

	case Ast_OrElseExpr:
		oe := &node.OrElseExpr
		kind = check_or_else_expr(c, o, node, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&oe.x.viral_state_flags),
		)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&oe.y.viral_state_flags),
		)
		return kind

	case Ast_OrReturnExpr:
		re := &node.OrReturnExpr
		sync.atomic_or(&node.viral_state_flags, ViralStateFlag_ContainsOrReturn)
		kind = check_or_return_expr(c, o, node, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&re.expr.viral_state_flags),
		)
		return kind

	case Ast_OrBranchExpr:
		be := &node.OrBranchExpr
		kind = check_or_branch_expr(c, o, node, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&be.expr.viral_state_flags),
		)
		return kind

	case Ast_CompoundLit:
		cl := &node.CompoundLit
		kind = check_compound_literal(c, o, node, type_hint)

	case Ast_ParenExpr:
		pe := &node.ParenExpr
		kind = check_expr_base(c, o, pe.expr, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&pe.expr.viral_state_flags),
		)
		o.expr = node

	case Ast_TagExpr:
		te := &node.TagExpr
		name := te.name.string
		error(node, "Unknown tag expression, #%s", name)
		if te.expr != nil {
			kind = check_expr_base(c, o, te.expr, type_hint)
			sync.atomic_or(
				&node.viral_state_flags,
				sync.atomic_load(&te.expr.viral_state_flags),
			)
		}
		o.expr = node

	case Ast_TypeAssertion:
		ta := &node.TypeAssertion
		kind = check_type_assertion(c, o, node, type_hint)

	case Ast_TypeCast:
		tc := &node.TypeCast
		check_expr_or_type(c, o, tc.type, nil)
		if o.mode != Addressing_Type {
			str := expr_to_string(tc.type)
			error(tc.type, "Expected a type, got %s", strings.to_string(str))
			gb_string_free(str)
			o.mode = Addressing_Invalid
		}
		if o.mode == Addressing_Invalid {
			o.expr = node
			return kind
		}
		type := o.type
		check_expr_base(c, o, tc.expr, type)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&tc.expr.viral_state_flags),
		)

		if o.mode != Addressing_Invalid {
			#partial switch tc.token.kind {
			case Token_transmute:
				check_transmute(c, node, o, type, true)
			case Token_cast:
				check_cast(c, o, type, true)
			case:
				error(node, "Invalid AST: Invalid casting expression")
				o.mode = Addressing_Invalid
			}
		}
		return Expr_Expr

	case Ast_AutoCast:
		ac := &node.AutoCast
		check_expr_base(c, o, ac.expr, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&ac.expr.viral_state_flags),
		)

		if o.mode == Addressing_Invalid {
			o.expr = node
			return kind
		}
		if type_hint != nil {
			check_cast(c, o, type_hint)
		}
		o.expr = node
		return Expr_Expr

	case Ast_UnaryExpr:
		ue := &node.UnaryExpr
		th := type_hint
		if ue.op.kind == Token_And {
			th = type_deref(th)
		}
		check_expr_base(c, o, ue.expr, th)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&ue.expr.viral_state_flags),
		)

		if o.mode != Addressing_Invalid {
			check_unary_expr(c, o, ue.op, node)
		} else {
			begin_error_block()
			defer end_error_block()
			s := expr_to_string(ue.expr)
			defer gb_string_free(s)

			error(
				node,
				"Cannot address value '%s' as it has not got a determined type yet",
				strings.to_string(s),
			)

			e := entity_of_node(ue.expr)
			if e != nil && e.kind == Entity_Variable {
				error_line(
					"\tSuggestion: Add an explicit type to the declaration of '%s' rather than relying on type inference",
					e.token.string,
				)
			}
		}
		o.expr = node
		return Expr_Expr

	case Ast_BinaryExpr:
		be := &node.BinaryExpr
		check_binary_expr(c, o, node, type_hint, true)
		if o.mode == Addressing_Invalid {
			o.expr = node
			return kind
		}

	case Ast_SelectorExpr:
		se := &node.SelectorExpr
		check_selector(c, o, node, type_hint)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&se.expr.viral_state_flags),
		)

	case Ast_SelectorCallExpr:
		se := &node.SelectorCallExpr
		return check_selector_call_expr(c, o, node, type_hint)

	case Ast_ImplicitSelectorExpr:
		ise := &node.ImplicitSelectorExpr
		return check_implicit_selector_expr(c, o, node, type_hint)

	case Ast_IndexExpr:
		ie := &node.IndexExpr
		kind = check_index_expr(c, o, node, type_hint)

	case Ast_SliceExpr:
		se := &node.SliceExpr
		kind = check_slice_expr(c, o, node, type_hint)

	case Ast_MatrixIndexExpr:
		mie := &node.MatrixIndexExpr
		check_matrix_index_expr(c, o, node, type_hint)
		o.expr = node
		return Expr_Expr

	case Ast_CallExpr:
		ce := &node.CallExpr
		return check_call_expr(
			c,
			o,
			node,
			ce.proc_,
			ce.args[:],
			ce.inlining,
			ce.tailing,
			type_hint,
		)

	case Ast_DerefExpr:
		de := &node.DerefExpr
		check_expr_or_type(c, o, de.expr, nil)
		sync.atomic_or(
			&node.viral_state_flags,
			sync.atomic_load(&de.expr.viral_state_flags),
		)

		if o.mode == Addressing_Invalid {
			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		} else if o.mode == Addressing_Type {
			str := expr_to_string(o.expr)
			error(
				o.expr,
				"Cannot dereference '%s' because it is a type",
				strings.to_string(str),
			)

			o.mode = Addressing_Invalid
			o.expr = node
			return kind
		} else {
			t := base_type(o.type)
			if t.kind == Type_Pointer && !is_type_empty_union(t.Pointer.elem) {
				o.mode = Addressing_Variable
				o.type = t.Pointer.elem
			} else if t.kind == Type_SoaPointer {
				o.mode = Addressing_SoaVariable
				o.type = type_deref(t)
			} else {
				str := expr_to_string(o.expr)
				typ := type_to_string(o.type)
				begin_error_block()
				defer end_error_block()

				error(
					o.expr,
					"Cannot dereference '%s' of type '%s'",
					strings.to_string(str),
					strings.to_string(typ),
				)
				if o.type != nil && is_type_multi_pointer(o.type) {
					if !build_context.terse_errors {
						error_line("\tDid you mean '%s[0]'?\n", strings.to_string(str))
					}
				}

				gb_string_free(typ)
				gb_string_free(str)
				o.mode = Addressing_Invalid
				o.expr = node
				return kind
			}
		}

	case Ast_DistinctType,
	     Ast_TypeidType,
	     Ast_PolyType,
	     Ast_ProcType,
	     Ast_PointerType,
	     Ast_MultiPointerType,
	     Ast_ArrayType,
	     Ast_DynamicArrayType,
	     Ast_FixedCapacityDynamicArrayType,
	     Ast_StructType,
	     Ast_UnionType,
	     Ast_EnumType,
	     Ast_MapType,
	     Ast_BitSetType,
	     Ast_BitFieldType,
	     Ast_MatrixType,
	     Ast_RelativeType:
		o.mode = Addressing_Type
		o.type = check_type(c, node)
		if o.type == t_invalid {
			o.mode = Addressing_Invalid
		}
	}

	kind = Expr_Expr
	o.expr = node
	return kind
}

is_in_progress_type_operand :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
) -> bool {
	node := node
	if !c.allow_in_progress_type_operand ||
	   o.mode != Addressing_Type ||
	   o.type.kind != Type_Named {return false}
	node = unparen_expr(node)
	if node == nil ||
	   (node.kind != Ast_Ident && node.kind != Ast_SelectorExpr) {return false}
	e := o.type.Named.type_name
	return e != nil && sync.atomic_load(&e.state) == EntityState_InProgress
}

check_expr_base :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	node: ^Ast,
	type_hint: ^Type,
) -> ExprKind {
	kind := check_expr_base_internal(c, o, node, type_hint)
	if o.type != nil &&
	   core_type(o.type) == nil &&
	   !is_in_progress_type_operand(c, o, node) {
		o.type = t_invalid
		xs := expr_to_string(o.expr)
		if o.mode ==
		   Addressing_Type {error(o.expr, "Invalid type usage '%s'", strings.to_string(xs))} else {error(o.expr, "Invalid expression '%s'", strings.to_string(xs))}
		gb_string_free(xs)
	}
	if o.type != nil {
		if type_hint != nil {
			elem_type := core_broadcastable_elem_type(type_hint)
			if is_type_untyped(o.type) {
				if is_type_union(elem_type) {
					// NOTE: record it first so convert_to_typed's final update keeps a constant that becomes a value (e.g. broadcast to an array variant)
					add_untyped(c, node, o.mode, o.type, o.value)
					convert_to_typed(c, o, elem_type)
				}
			}
			if type_conversion_is_variant(
				elem_type,
				o.type,
			) {o.value.variant_type = o.type}
		}
		if is_type_untyped(o.type) {add_untyped(c, node, o.mode, o.type, o.value)}
	}
	check_rtti_type_disallowed(
		node,
		o.type,
		"An expression is using a type, %s, which has been disallowed",
	)
	add_type_and_value(c, node, o.mode, o.type, o.value)
	return kind
}

check_multi_expr_or_type :: proc(c: ^CheckerContext, o: ^Operand, e: ^Ast) {
	check_expr_base(c, o, e, nil)
	#partial switch o.mode {
	case Addressing_NoValue:
		error_operand_no_value(o)
	case:
		return // NOTE(bill): Valid
	}
	o.mode = Addressing_Invalid
}

check_multi_expr :: proc(c: ^CheckerContext, o: ^Operand, e: ^Ast) {
	check_expr_base(c, o, e, nil)
	#partial switch o.mode {
	case Addressing_NoValue:
		error_operand_no_value(o)
	case Addressing_Type:
		error_operand_not_expression(o)
	case:
		return // NOTE(bill): Valid
	}
	o.mode = Addressing_Invalid
}

check_multi_expr_with_type_hint :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	e: ^Ast,
	type_hint: ^Type,
) {
	check_expr_base(c, o, e, type_hint)
	#partial switch o.mode {
	case Addressing_NoValue:
		error_operand_no_value(o)
	case Addressing_Type:
		if type_hint != nil &&
		   is_type_typeid(type_hint) {add_type_info_type(c, o.type); return}
		error_operand_not_expression(o)
	case:
		return // NOTE(bill): Valid
	}
	o.mode = Addressing_Invalid
}

check_not_tuple :: proc(c: ^CheckerContext, o: ^Operand) {
	if o.mode == Addressing_Value {
		// NOTE(bill): Tuples are not first class thus never named
		if o.type.kind == Type_Tuple {
			count := len(o.type.Tuple.variables)
			error(
				o.expr,
				"%d-valued expression found where single value expected",
				count,
			)
			o.mode = Addressing_Invalid
			assert(count != 1)
		}
	}
}

check_expr :: proc(c: ^CheckerContext, o: ^Operand, e: ^Ast) {
	check_multi_expr(c, o, e)
	check_not_tuple(c, o)
}

check_expr_or_type :: proc(
	c: ^CheckerContext,
	o: ^Operand,
	e: ^Ast,
	type_hint: ^Type,
) {
	check_expr_base(c, o, e, type_hint)
	check_not_tuple(c, o)
	error_operand_no_value(o)
}

is_exact_value_zero :: proc(v: ^ExactValue) -> bool {
	#partial switch v.kind {
	case ExactValue_Invalid:
		return true
	case ExactValue_Bool:
		return !v.value_bool
	case ExactValue_String:
		return len(v.value_string) == 0
	case ExactValue_String16:
		return v.value_string16.len == 0
	case ExactValue_Integer:
		return big_int_is_zero(&v.value_integer)
	case ExactValue_Float:
		return v.value_float == 0.0
	case ExactValue_Rational:
		return big_int_is_zero(&v.value_rational.a)
	case ExactValue_Complex:
		if v.value_complex !=
		   nil {return is_exact_value_zero(&v.value_complex.real) && is_exact_value_zero(&v.value_complex.imag)}
		return true
	case ExactValue_Quaternion:
		if v.value_quaternion !=
		   nil {return is_exact_value_zero(&v.value_quaternion.real) && is_exact_value_zero(&v.value_quaternion.imag) && is_exact_value_zero(&v.value_quaternion.jmag) && is_exact_value_zero(&v.value_quaternion.kmag)}
		return true
	case ExactValue_Pointer:
		return v.value_pointer == 0
	case ExactValue_Compound:
		if v.value_compound == nil {return true} else {
			if v.value_compound.kind !=
			   Ast_CompoundLit {fmt.assertf(false, "expected '%s' got '%s'", ast_strings[Ast_CompoundLit], ast_strings[v.value_compound.kind])}
			cl := &v.value_compound.CompoundLit
			if len(cl.elems) == 0 {return true} else {
				for elem in cl.elems {
					if elem.tav.mode != Addressing_Constant {return false}
					if !is_exact_value_zero(
						AstTypeAndValue_value(&elem.tav),
					) {return false}
				}
				return true
			}
		}
	case ExactValue_Procedure:
		return v.value_procedure == nil
	case ExactValue_Typeid:
		return v.value_typeid == nil
	case ExactValue_Variant:
		if v.value_variant == nil {return true}
		if v.value_variant.tav.mode != Addressing_Constant {return false}
		return is_exact_value_zero(AstTypeAndValue_value(&v.value_variant.tav))
	}
	return true
}

compound_lit_elem_index :: proc(
	type_: ^Type,
	elem: ^Ast,
	positional_index: int,
	index: ^i64,
) -> bool {
	if elem.kind != Ast_FieldValue {index^ = i64(positional_index); return true}
	if elem.kind !=
	   Ast_FieldValue {fmt.assertf(false, "expected '%s' got '%s'", ast_strings[Ast_FieldValue], ast_strings[elem.kind])}
	fv := &elem.FieldValue
	if is_ast_range(fv.field) {return false}
	if is_type_struct(type_) {
		if fv.field.kind != Ast_Ident {return false}
		sel := lookup_field(type_, fv.field.Ident.interned, false)
		if len(sel.index) != 1 {return false}
		index^ = i64(sel.index[0])
		return true
	}
	if fv.field.tav.mode != Addressing_Constant {return false}
	index^ = exact_value_to_i64(AstTypeAndValue_value(&fv.field.tav)^)
	return true
}

compound_lit_elem_value :: proc(elem: ^Ast) -> ExactValue {
	if elem.kind ==
	   Ast_FieldValue {return AstTypeAndValue_value(&elem.FieldValue.value.tav)^}
	return AstTypeAndValue_value(&elem.tav)^
}

compare_exact_values_compound_lit :: proc(
	op: TokenKind,
	x: ExactValue,
	y: ExactValue,
) -> bool {
	if x.value_compound.kind !=
	   Ast_CompoundLit {fmt.assertf(false, "expected '%s' got '%s'", ast_strings[Ast_CompoundLit], ast_strings[x.value_compound.kind])}
	if y.value_compound.kind !=
	   Ast_CompoundLit {fmt.assertf(false, "expected '%s' got '%s'", ast_strings[Ast_CompoundLit], ast_strings[y.value_compound.kind])}
	x_cl := &x.value_compound.CompoundLit
	y_cl := &y.value_compound.CompoundLit
	if len(x_cl.elems) != len(y_cl.elems) {return false}
	test := op == Token_CmpEq
	has_field_values :=
		len(x_cl.elems) > 0 && x_cl.elems[0].kind == Ast_FieldValue ||
		len(y_cl.elems) > 0 && y_cl.elems[0].kind == Ast_FieldValue
	if has_field_values {
		lhs_elems := make(
			[]IndexedCompoundLitElem,
			len(x_cl.elems),
			temporary_allocator(),
		)
		rhs_elems := make(
			[]IndexedCompoundLitElem,
			len(y_cl.elems),
			temporary_allocator(),
		)
		indices_ok := true
		for i in 0 ..< len(x_cl.elems) {
			if !compound_lit_elem_index(
				   x.value_compound.tav.type,
				   x_cl.elems[i],
				   i,
				   &lhs_elems[i].index,
			   ) ||
			   !compound_lit_elem_index(
					   y.value_compound.tav.type,
					   y_cl.elems[i],
					   i,
					   &rhs_elems[i].index,
				   ) {indices_ok = false; break}
			lhs_elems[i].elem = x_cl.elems[i]
			rhs_elems[i].elem = y_cl.elems[i]
		}
		if indices_ok {
			compare_indices :: proc(x, y: rawptr) -> i32 {
				x_elem := cast(^IndexedCompoundLitElem)x
				y_elem := cast(^IndexedCompoundLitElem)y
				x_index := x_elem.index
				y_index := y_elem.index
				return i32(x_index > y_index) - i32(x_index < y_index)
			}
			gb_sort(
				raw_data(lhs_elems),
				len(lhs_elems),
				size_of(IndexedCompoundLitElem),
				compare_indices,
			)
			gb_sort(
				raw_data(rhs_elems),
				len(rhs_elems),
				size_of(IndexedCompoundLitElem),
				compare_indices,
			)
			for i in 0 ..< len(lhs_elems) {
				if lhs_elems[i].index != rhs_elems[i].index ||
				   compare_exact_values(
					   op,
					   compound_lit_elem_value(lhs_elems[i].elem),
					   compound_lit_elem_value(rhs_elems[i].elem),
				   ) !=
					   test {return !test}
			}
			return test
		}
	}
	for i in 0 ..< len(x_cl.elems) {
		lhs := x_cl.elems[i]
		rhs := y_cl.elems[i]
		if compare_exact_values(
			   op,
			   AstTypeAndValue_value(&lhs.tav)^,
			   AstTypeAndValue_value(&rhs.tav)^,
		   ) !=
		   test {return !test}
	}
	return test
}

compare_exact_values_variant :: proc(
	op: TokenKind,
	x: ExactValue,
	y: ExactValue,
) -> bool {
	lhs := x.value_variant
	rhs := y.value_variant
	return compare_exact_values(
		op,
		AstTypeAndValue_value(&lhs.tav)^,
		AstTypeAndValue_value(&rhs.tav)^,
	)
}

match_exact_values_variant :: proc(x: ^ExactValue, y: ^ExactValue) {
	assert(x.kind == ExactValue_Variant)
	for x.value_variant != nil &&
	    x.value_variant.tav.mode ==
		    Addressing_Constant {x^ = AstTypeAndValue_value(&x.value_variant.tav)^}
	for y.kind == ExactValue_Variant &&
	    y.value_variant != nil &&
	    y.value_variant.tav.mode ==
		    Addressing_Constant {y^ = AstTypeAndValue_value(&y.value_variant.tav)^}
	match_exact_values(x, y)
}

write_struct_fields_to_string :: proc(
	str: gbString,
	params: []^Ast,
	flags: u32,
) -> gbString {
	str := str
	for i in 0 ..< len(params) {
		if i > 0 {str = gb_string_appendc(str, ", ")}
		str = write_expr_to_string(
			str,
			params[i],
			flags & ExprString_ShortLiterals,
		)
	}
	return str
}

string_append_string :: proc(str: gbString, string_: string) -> gbString {
	if len(string_) >
	   0 {return gb_string_append_length(str, raw_data(string_), len(string_))}
	return str
}

string_append_token :: proc(str: gbString, token: Token) -> gbString {
	str := str
	str = string_append_string(str, token.string)
	return str
}

string_append_short_literal :: proc(str: gbString, s: string) -> gbString {
	str := str
	limit :: 36
	if len(s) <= limit {return string_append_string(str, s)}
	head := limit / 5
	tail := len(s) - limit / 5
	for head > 0 && (s[head] & 0xC0) == 0x80 {head -= 1}
	for tail < len(s) && (s[tail] & 0xC0) == 0x80 {tail += 1}
	omitted := 0
	for i := head; i < tail; i += 1 {if (s[i] & 0xC0) != 0x80 {omitted += 1}}
	quote := s[0]
	str = gb_string_append_length(str, raw_data(s), head)
	str = gb_string_append_fmt(str, "%c..%d chars..%c", quote, omitted, quote)
	str = gb_string_append_length(str, raw_data(s[tail:]), len(s) - tail)
	return str
}

write_expr_to_string :: proc(
	str: gbString,
	node: ^Ast,
	flags: u32,
) -> gbString {
	str := str
	if node == nil {
		return str
	}

	if is_ast_stmt(node) {
		assert(cstring("stmt passed to write_expr_to_string") != nil)
	}

	#partial switch node.kind {
	case:
		str = gb_string_appendc(str, "(BadExpr)")

	case Ast_Ident:
		i := &node.Ident
		str = string_append_token(str, i.token)

	case Ast_Implicit:
		i := &node.Implicit
		str = string_append_token(str, i^)

	case Ast_BasicLit:
		bl := &node.BasicLit
		if (flags & ExprString_ShortLiterals) != 0 &&
		   bl.token.kind == Token_String {
			str = string_append_short_literal(str, bl.token.string)
		} else {
			str = string_append_token(str, bl.token)
		}

	case Ast_BasicDirective:
		bd := &node.BasicDirective
		str = gb_string_append_rune(str, '#')
		str = string_append_string(str, bd.name.string)

	case Ast_Uninit:
		str = gb_string_appendc(str, "---")

	case Ast_ProcGroup:
		pg := &node.ProcGroup
		str = gb_string_appendc(str, "proc{")
		for i in 0 ..< len(pg.args) {
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = write_expr_to_string(str, pg.args[i], flags)
		}
		str = gb_string_append_rune(str, '}')

	case Ast_AsmGroup:
		pg := &node.AsmGroup
		str = gb_string_appendc(str, "asm{")
		for i in 0 ..< len(pg.args) {
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = write_expr_to_string(str, pg.args[i], flags)
		}
		str = gb_string_append_rune(str, '}')

	case Ast_ProcLit:
		pl := &node.ProcLit
		str = write_expr_to_string(str, pl.type, flags)
		if pl.body != nil {
			str = gb_string_appendc(str, " {...}")
		} else {
			str = gb_string_appendc(str, " ---")
		}
		// NOTE(tf2spi):
		// Two proc literals with the same signature output the same expr above
		// which poses challenges for name canonicalization. Include the below
		// discriminator with the file and offset to help with this.
		// NOTE: the file by package and name, not its ID, as IDs follow the order files were parsed in
		pos := ast_token(node).pos
		pl_file := Ast_file(node)
		pl_pkg := pl_file.pkg.name if pl_file != nil && pl_file.pkg != nil else ""
		pl_name :=
			filename_without_directory(pl_file.fullpath) if pl_file != nil else ""
		str = gb_string_append_fmt(
			str,
			" /* %s:%s!%d */",
			pl_pkg,
			pl_name,
			pos.offset,
		)

	case Ast_CompoundLit:
		cl := &node.CompoundLit
		str = write_expr_to_string(str, cl.type, flags)
		str = gb_string_append_rune(str, '{')
		if (flags & ExprString_Shorthand) != 0 {
			str = gb_string_appendc(str, "...")
		} else {
			for i in 0 ..< len(cl.elems) {
				if i > 0 {
					str = gb_string_appendc(str, ", ")
				}
				str = write_expr_to_string(str, cl.elems[i], flags)
			}
		}
		str = gb_string_append_rune(str, '}')

	case Ast_TagExpr:
		te := &node.TagExpr
		str = gb_string_append_rune(str, '#')
		str = string_append_token(str, te.name)
		str = write_expr_to_string(str, te.expr, flags)

	case Ast_UnaryExpr:
		ue := &node.UnaryExpr
		str = string_append_token(str, ue.op)
		str = write_expr_to_string(str, ue.expr, flags)

	case Ast_DerefExpr:
		de := &node.DerefExpr
		str = write_expr_to_string(str, de.expr, flags)
		str = gb_string_append_rune(str, '^')

	case Ast_BinaryExpr:
		be := &node.BinaryExpr
		str = write_expr_to_string(str, be.left, flags)
		str = gb_string_append_rune(str, ' ')
		str = string_append_token(str, be.op)
		str = gb_string_append_rune(str, ' ')
		str = write_expr_to_string(str, be.right, flags)

	case Ast_TernaryIfExpr:
		te := &node.TernaryIfExpr
		x := ast_token(te.x).pos
		cond := ast_token(te.cond).pos
		if token_pos_cmp(x, cond) < 0 {
			str = write_expr_to_string(str, te.x, flags)
			str = gb_string_appendc(str, " if ")
			str = write_expr_to_string(str, te.cond, flags)
			str = gb_string_appendc(str, " else ")
			str = write_expr_to_string(str, te.y, flags)
		} else {
			str = write_expr_to_string(str, te.cond, flags)
			str = gb_string_appendc(str, " ? ")
			str = write_expr_to_string(str, te.x, flags)
			str = gb_string_appendc(str, " : ")
			str = write_expr_to_string(str, te.y, flags)
		}

	case Ast_TernaryWhenExpr:
		te := &node.TernaryWhenExpr
		str = write_expr_to_string(str, te.x, flags)
		str = gb_string_appendc(str, " when ")
		str = write_expr_to_string(str, te.cond, flags)
		str = gb_string_appendc(str, " else ")
		str = write_expr_to_string(str, te.y, flags)

	case Ast_OrElseExpr:
		oe := &node.OrElseExpr
		str = write_expr_to_string(str, oe.x, flags)
		str = gb_string_appendc(str, " or_else ")
		str = write_expr_to_string(str, oe.y, flags)

	case Ast_OrReturnExpr:
		oe := &node.OrReturnExpr
		str = write_expr_to_string(str, oe.expr, flags)
		str = gb_string_appendc(str, " or_return")

	case Ast_OrBranchExpr:
		oe := &node.OrBranchExpr
		str = write_expr_to_string(str, oe.expr, flags)
		str = gb_string_append_rune(str, ' ')
		str = string_append_token(str, oe.token)
		if oe.label != nil {
			str = gb_string_append_rune(str, ' ')
			str = write_expr_to_string(str, oe.label, flags)
		}

	case Ast_ParenExpr:
		pe := &node.ParenExpr
		str = gb_string_append_rune(str, '(')
		str = write_expr_to_string(str, pe.expr, flags)
		str = gb_string_append_rune(str, ')')

	case Ast_SelectorExpr:
		se := &node.SelectorExpr
		str = write_expr_to_string(str, se.expr, flags)
		str = string_append_token(str, se.token)
		str = write_expr_to_string(str, se.selector, flags)

	case Ast_ImplicitSelectorExpr:
		se := &node.ImplicitSelectorExpr
		str = gb_string_append_rune(str, '.')
		str = write_expr_to_string(str, se.selector, flags)

	case Ast_SelectorCallExpr:
		se := &node.SelectorCallExpr
		str = write_expr_to_string(str, se.expr, flags)
		str = gb_string_appendc(str, "(")
		ce := &se.call.CallExpr
		if se.call.kind != Ast_CallExpr {
			fmt.assertf(
				false,
				"expected '%s' got '%s'",
				ast_strings[Ast_CallExpr],
				ast_strings[se.call.kind],
			)
		}
		start := 1 if se.modified_call else 0
		for i := start; i < len(ce.args); i += 1 {
			arg := ce.args[i]
			if i > start {
				str = gb_string_appendc(str, ", ")
			}
			str = write_expr_to_string(str, arg, flags)
		}
		str = gb_string_appendc(str, ")")

	case Ast_TypeAssertion:
		ta := &node.TypeAssertion
		str = write_expr_to_string(str, ta.expr, flags)
		if ta.type != nil &&
		   ta.type.kind == Ast_UnaryExpr &&
		   ta.type.UnaryExpr.op.kind == Token_Question {
			str = gb_string_appendc(str, ".?")
		} else {
			str = gb_string_appendc(str, ".(")
			str = write_expr_to_string(str, ta.type, flags)
			str = gb_string_append_rune(str, ')')
		}

	case Ast_TypeCast:
		tc := &node.TypeCast
		str = string_append_token(str, tc.token)
		str = gb_string_append_rune(str, '(')
		str = write_expr_to_string(str, tc.type, flags)
		str = gb_string_append_rune(str, ')')
		str = write_expr_to_string(str, tc.expr, flags)

	case Ast_AutoCast:
		ac := &node.AutoCast
		str = string_append_token(str, ac.token)
		str = gb_string_append_rune(str, ' ')
		str = write_expr_to_string(str, ac.expr, flags)

	case Ast_IndexExpr:
		ie := &node.IndexExpr
		str = write_expr_to_string(str, ie.expr, flags)
		str = gb_string_append_rune(str, '[')
		str = write_expr_to_string(str, ie.index, flags)
		str = gb_string_append_rune(str, ']')

	case Ast_SliceExpr:
		se := &node.SliceExpr
		str = write_expr_to_string(str, se.expr, flags)
		str = gb_string_append_rune(str, '[')
		str = write_expr_to_string(str, se.low, flags)
		str = string_append_token(str, se.interval)
		str = write_expr_to_string(str, se.high, flags)
		str = gb_string_append_rune(str, ']')

	case Ast_MatrixIndexExpr:
		mie := &node.MatrixIndexExpr
		str = write_expr_to_string(str, mie.expr, flags)
		str = gb_string_append_rune(str, '[')
		str = write_expr_to_string(str, mie.row_index, flags)
		str = gb_string_appendc(str, ", ")
		str = write_expr_to_string(str, mie.column_index, flags)
		str = gb_string_append_rune(str, ']')

	case Ast_Ellipsis:
		e := &node.Ellipsis
		str = gb_string_appendc(str, "..")
		str = write_expr_to_string(str, e.expr, flags)

	case Ast_FieldValue:
		fv := &node.FieldValue
		str = write_expr_to_string(str, fv.field, flags)
		str = gb_string_appendc(str, " = ")
		str = write_expr_to_string(str, fv.value, flags)
	case Ast_EnumFieldValue:
		fv := &node.EnumFieldValue
		str = write_expr_to_string(str, fv.name, flags)
		if fv.value != nil {
			str = gb_string_appendc(str, " = ")
			str = write_expr_to_string(str, fv.value, flags)
		}

	case Ast_HelperType:
		ht := &node.HelperType
		str = gb_string_appendc(str, "#type ")
		str = write_expr_to_string(str, ht.type, flags)

	case Ast_DistinctType:
		ht := &node.DistinctType
		str = gb_string_appendc(str, "distinct ")
		str = write_expr_to_string(str, ht.type, flags)

	case Ast_PolyType:
		pt := &node.PolyType
		str = gb_string_append_rune(str, '$')
		str = write_expr_to_string(str, pt.type, flags)
		if pt.specialization != nil {
			str = gb_string_append_rune(str, '/')
			str = write_expr_to_string(str, pt.specialization, flags)
		}

	case Ast_PointerType:
		pt := &node.PointerType
		if pt.tag != nil {
			str = write_expr_to_string(str, pt.tag, 0)
		}
		str = gb_string_append_rune(str, '^')
		str = write_expr_to_string(str, pt.type, flags)

	case Ast_MultiPointerType:
		pt := &node.MultiPointerType
		str = gb_string_appendc(str, "[^]")
		str = write_expr_to_string(str, pt.type, flags)

	case Ast_ArrayType:
		at := &node.ArrayType
		if at.tag != nil {
			str = write_expr_to_string(str, at.tag, 0)
		}
		str = gb_string_append_rune(str, '[')
		if at.count != nil &&
		   at.count.kind == Ast_UnaryExpr &&
		   at.count.UnaryExpr.op.kind == Token_Question {
			str = gb_string_appendc(str, "?")
		} else {
			str = write_expr_to_string(str, at.count, flags)
		}
		str = gb_string_append_rune(str, ']')
		str = write_expr_to_string(str, at.elem, flags)

	case Ast_FixedCapacityDynamicArrayType:
		at := &node.FixedCapacityDynamicArrayType
		if at.tag != nil {
			str = write_expr_to_string(str, at.tag, 0)
		}
		str = gb_string_appendc(str, "[dynamic; ")
		str = write_expr_to_string(str, at.capacity, 0)
		str = gb_string_append_rune(str, ']')
		str = write_expr_to_string(str, at.elem, flags)
	case Ast_DynamicArrayType:
		at := &node.DynamicArrayType
		if at.tag != nil {
			str = write_expr_to_string(str, at.tag, 0)
		}
		str = gb_string_appendc(str, "[dynamic]")
		str = write_expr_to_string(str, at.elem, flags)

	case Ast_BitSetType:
		bs := &node.BitSetType
		str = gb_string_appendc(str, "bit_set[")
		str = write_expr_to_string(str, bs.elem, flags)
		if bs.underlying != nil {
			str = gb_string_appendc(str, "; ")
			str = write_expr_to_string(str, bs.underlying, flags)
		}
		str = gb_string_appendc(str, "]")

	case Ast_MapType:
		mt := &node.MapType
		str = gb_string_appendc(str, "map[")
		str = write_expr_to_string(str, mt.key, flags)
		str = gb_string_append_rune(str, ']')
		str = write_expr_to_string(str, mt.value, flags)

	case Ast_MatrixType:
		mt := &node.MatrixType
		str = gb_string_appendc(str, "matrix[")
		str = write_expr_to_string(str, mt.row_count, flags)
		str = gb_string_appendc(str, ", ")
		str = write_expr_to_string(str, mt.column_count, flags)
		str = gb_string_append_rune(str, ']')
		str = write_expr_to_string(str, mt.elem, flags)

	case Ast_Field:
		f := &node.Field
		if (f.flags & FieldFlag_using) != 0 {
			str = gb_string_appendc(str, "using ")
		}
		if (f.flags & FieldFlag_no_alias) != 0 {
			str = gb_string_appendc(str, "#no_alias ")
		}
		if (f.flags & FieldFlag_c_vararg) != 0 {
			str = gb_string_appendc(str, "#c_vararg ")
		}
		if (f.flags & FieldFlag_any_int) != 0 {
			str = gb_string_appendc(str, "#any_int ")
		}
		if (f.flags & FieldFlag_no_broadcast) != 0 {
			str = gb_string_appendc(str, "#no_broadcast ")
		}
		if (f.flags & FieldFlag_const) != 0 {
			str = gb_string_appendc(str, "#const ")
		}
		if (f.flags & FieldFlag_subtype) != 0 {
			str = gb_string_appendc(str, "#subtype ")
		}
		if (f.flags & FieldFlag_soa_split) != 0 {
			str = gb_string_appendc(str, "#soa_split ")
		}

		for i in 0 ..< len(f.names) {
			name := f.names[i]
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = write_expr_to_string(str, name, flags)
		}
		if len(f.names) > 0 {
			if f.type == nil && f.default_value != nil {
				str = gb_string_append_rune(str, ' ')
			}
			str = gb_string_appendc(str, ":")
		}
		if f.type != nil {
			str = gb_string_append_rune(str, ' ')
			str = write_expr_to_string(str, f.type, flags)
		}
		if f.default_value != nil {
			if f.type != nil {
				str = gb_string_append_rune(str, ' ')
			}
			str = gb_string_appendc(str, "= ")
			str = write_expr_to_string(str, f.default_value, flags)
		}

	case Ast_FieldList:
		f := &node.FieldList
		has_name := false
		for i in 0 ..< len(f.list) {
			field_node := f.list[i]
			field := &field_node.Field
			if field_node.kind != Ast_Field {
				fmt.assertf(
					false,
					"expected '%s' got '%s'",
					ast_strings[Ast_Field],
					ast_strings[field_node.kind],
				)
			}
			if len(field.names) > 1 {
				has_name = true
				break
			}

			if len(field.names) == 0 {
				continue
			}
			if !is_blank_ident(field.names[0]) {
				has_name = true
				break
			}
		}

		for i in 0 ..< len(f.list) {
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			if has_name {
				str = write_expr_to_string(str, f.list[i], flags)
			} else {
				field_node := f.list[i]
				field := &field_node.Field
				if field_node.kind != Ast_Field {
					fmt.assertf(
						false,
						"expected '%s' got '%s'",
						ast_strings[Ast_Field],
						ast_strings[field_node.kind],
					)
				}

				if (field.flags & FieldFlag_using) != 0 {
					str = gb_string_appendc(str, "using ")
				}
				if (field.flags & FieldFlag_no_alias) != 0 {
					str = gb_string_appendc(str, "#no_alias ")
				}
				if (field.flags & FieldFlag_c_vararg) != 0 {
					str = gb_string_appendc(str, "#c_vararg ")
				}
				if (field.flags & FieldFlag_any_int) != 0 {
					str = gb_string_appendc(str, "#any_int ")
				}
				if (field.flags & FieldFlag_no_broadcast) != 0 {
					str = gb_string_appendc(str, "#no_broadcast ")
				}
				if (field.flags & FieldFlag_const) != 0 {
					str = gb_string_appendc(str, "#const ")
				}
				if (field.flags & FieldFlag_subtype) != 0 {
					str = gb_string_appendc(str, "#subtype ")
				}
				if (field.flags & FieldFlag_soa_split) != 0 {
					str = gb_string_appendc(str, "#soa_split ")
				}

				str = write_expr_to_string(str, field.type, flags)
			}
		}

	case Ast_CallExpr:
		ce := &node.CallExpr
		#partial switch ce.tailing {
		case ProcTailing_must_tail:
			str = gb_string_appendc(str, "#must_tail ")
		}

		#partial switch ce.inlining {
		case ProcInlining_inline:
			str = gb_string_appendc(str, "#force_inline ")
		case ProcInlining_no_inline:
			str = gb_string_appendc(str, "#force_no_inline ")
		}

		str = write_expr_to_string(str, ce.proc_, flags)
		str = gb_string_appendc(str, "(")

		idx0 := int(ce.was_selector)
		for i := idx0; i < len(ce.args); i += 1 {
			arg := ce.args[i]
			if i > idx0 {
				str = gb_string_appendc(str, ", ")
			}
			str = write_expr_to_string(str, arg, flags)
		}
		str = gb_string_appendc(str, ")")

	case Ast_TypeidType:
		tt := &node.TypeidType
		str = gb_string_appendc(str, "typeid")
		if tt.specialization != nil {
			str = gb_string_appendc(str, "/")
			str = write_expr_to_string(str, tt.specialization, flags)
		}

	case Ast_ProcType:
		pt := &node.ProcType
		str = gb_string_appendc(str, "proc(")
		str = write_expr_to_string(str, pt.params, flags)
		str = gb_string_appendc(str, ")")
		if pt.results != nil {
			str = gb_string_appendc(str, " -> ")

			parens_needed := false
			if pt.results != nil && pt.results.kind == Ast_FieldList {
				for field in pt.results.FieldList.list {
					f := &field.Field
					if field.kind != Ast_Field {
						fmt.assertf(
							false,
							"expected '%s' got '%s'",
							ast_strings[Ast_Field],
							ast_strings[field.kind],
						)
					}
					if len(f.names) != 0 {
						parens_needed = true
						break
					}
				}
			}

			if parens_needed {
				str = gb_string_append_rune(str, '(')
			}
			str = write_expr_to_string(str, pt.results, flags)
			if parens_needed {
				str = gb_string_append_rune(str, ')')
			}
		}

	case Ast_StructType:
		st := &node.StructType
		str = gb_string_appendc(str, "struct ")
		if st.polymorphic_params != nil {
			str = gb_string_append_rune(str, '(')
			str = write_expr_to_string(str, st.polymorphic_params, flags)
			str = gb_string_appendc(str, ") ")
		}
		if st.is_packed {
			str = gb_string_appendc(str, "#packed ")
		}
		if st.is_raw_union {
			str = gb_string_appendc(str, "#raw_union ")
		}
		if st.is_all_or_none {
			str = gb_string_appendc(str, "#all_or_none ")
		}
		if st.is_simple {
			str = gb_string_appendc(str, "#simple ")
		}
		if st.align != nil {
			str = gb_string_appendc(str, "#align ")
			str = write_expr_to_string(str, st.align, flags)
			str = gb_string_append_rune(str, ' ')
		}
		str = gb_string_append_rune(str, '{')
		if (flags & ExprString_Shorthand) != 0 {
			str = gb_string_appendc(str, "...")
		} else {
			str = write_struct_fields_to_string(str, st.fields, flags)
		}
		str = gb_string_append_rune(str, '}')

	case Ast_UnionType:
		st := &node.UnionType
		str = gb_string_appendc(str, "union ")
		if st.polymorphic_params != nil {
			str = gb_string_append_rune(str, '(')
			str = write_expr_to_string(str, st.polymorphic_params, flags)
			str = gb_string_appendc(str, ") ")
		}
		#partial switch st.kind {
		case UnionType_no_nil:
			str = gb_string_appendc(str, "#no_nil ")
		case UnionType_shared_nil:
			str = gb_string_appendc(str, "#shared_nil ")
		}
		if st.align != nil {
			str = gb_string_appendc(str, "#align ")
			str = write_expr_to_string(str, st.align, flags)
			str = gb_string_append_rune(str, ' ')
		}
		str = gb_string_append_rune(str, '{')
		if (flags & ExprString_Shorthand) != 0 {
			str = gb_string_appendc(str, "...")
		} else {
			str = write_struct_fields_to_string(str, st.variants, flags)
		}
		str = gb_string_append_rune(str, '}')

	case Ast_EnumType:
		et := &node.EnumType
		str = gb_string_appendc(str, "enum ")
		if et.base_type != nil {
			str = write_expr_to_string(str, et.base_type, flags)
			str = gb_string_append_rune(str, ' ')
		}
		str = gb_string_append_rune(str, '{')
		if (flags & ExprString_Shorthand) != 0 {
			str = gb_string_appendc(str, "...")
		} else {
			for i in 0 ..< len(et.fields) {
				if i > 0 {
					str = gb_string_appendc(str, ", ")
				}
				str = write_expr_to_string(str, et.fields[i], flags)
			}
		}
		str = gb_string_append_rune(str, '}')

	case Ast_RelativeType:
		rt := &node.RelativeType
		str = write_expr_to_string(str, rt.tag, flags)
		str = gb_string_appendc(str, "")
		str = write_expr_to_string(str, rt.type, flags)

	case Ast_BitFieldField:
		f := &node.BitFieldField
		str = write_expr_to_string(str, f.name, flags)
		str = gb_string_appendc(str, ": ")
		str = write_expr_to_string(str, f.type, flags)
		str = gb_string_appendc(str, " | ")
		str = write_expr_to_string(str, f.bit_size, flags)
	case Ast_BitFieldType:
		bf := &node.BitFieldType
		str = gb_string_appendc(str, "bit_field ")
		if (flags & ExprString_Shorthand) == 0 {
			str = write_expr_to_string(str, bf.backing_type, flags)
		}
		str = gb_string_appendc(str, " {")
		if (flags & ExprString_Shorthand) != 0 {
			str = gb_string_appendc(str, "...")
		} else {
			for i in 0 ..< len(bf.fields) {
				if i > 0 {
					str = gb_string_appendc(str, ", ")
				}
				str = write_expr_to_string(str, bf.fields[i], 0)
			}
		}
		str = gb_string_appendc(str, "}")

	case Ast_AsmTemplate:
		at := &node.AsmTemplate
		str = gb_string_appendc(str, "asm")
		{
			pt := &at.signature.ProcType
			if at.signature.kind != Ast_ProcType {
				fmt.assertf(
					false,
					"expected '%s' got '%s'",
					ast_strings[Ast_ProcType],
					ast_strings[at.signature.kind],
				)
			}

			str = gb_string_appendc(str, "(")
			str = write_expr_to_string(str, pt.params, flags)
			str = gb_string_appendc(str, ")")
			if pt.results != nil {
				str = gb_string_appendc(str, " -> ")

				parens_needed := false
				if pt.results != nil && pt.results.kind == Ast_FieldList {
					for field in pt.results.FieldList.list {
						f := &field.Field
						if field.kind != Ast_Field {
							fmt.assertf(
								false,
								"expected '%s' got '%s'",
								ast_strings[Ast_Field],
								ast_strings[field.kind],
							)
						}
						if len(f.names) != 0 {
							parens_needed = true
							break
						}
					}
				}

				if parens_needed {
					str = gb_string_append_rune(str, '(')
				}
				str = write_expr_to_string(str, pt.results, flags)
				if parens_needed {
					str = gb_string_append_rune(str, ')')
				}
			}
		}

		if len(at.specs) != 0 {
			str = gb_string_append_rune(str, '[')
			for j in 0 ..< len(at.specs) {
				if j > 0 {
					str = gb_string_appendc(str, ", ")
				}
				spec := at.specs[j]
				str = write_expr_to_string(str, spec, flags)
			}
			str = gb_string_append_rune(str, ']')
		}
		str = gb_string_append_rune(str, '{')
		for j in 0 ..< len(at.instructions) {
			if j > 0 {
				str = gb_string_appendc(str, "; ")
			}
			instr := at.instructions[j]
			str = write_expr_to_string(str, instr, flags)
			if instr.kind == Ast_AsmLabelDecl {
				str = gb_string_appendc(str, ":")
			}
		}
		str = gb_string_append_rune(str, '}')

	case Ast_AsmRegister:
		ar := &node.AsmRegister
		str = gb_string_appendc(str, "%")
		str = gb_string_append_length(
			str,
			raw_data(ar.name.string),
			len(ar.name.string),
		)

	case Ast_AsmSpec:
		spec := &node.AsmSpec
		if spec.name != nil {
			str = write_expr_to_string(str, spec.name, flags)
			if spec.tied_name != nil {
				str = gb_string_appendc(str, " -> ")
				str = write_expr_to_string(str, spec.tied_name, flags)
			}
		}
		if spec.type != nil {
			str = gb_string_appendc(str, ": ")
			str = write_expr_to_string(str, spec.type, flags)
		}
		if spec.value != nil {
			str = gb_string_appendc(str, " = ")
			str = write_expr_to_string(str, spec.value, flags)
		}
		for dir in spec.directives {
			str = gb_string_appendc(str, " ")
			str = write_expr_to_string(str, dir, flags)
		}

	case Ast_AsmClobber:
		clobber := &node.AsmClobber
		str = gb_string_appendc(str, "#")
		str = gb_string_append_length(
			str,
			raw_data(clobber.name.string),
			len(clobber.name.string),
		)
		if clobber.value != nil {
			str = gb_string_appendc(str, " ")
			str = write_expr_to_string(str, clobber.value, flags)
		}

	case Ast_AsmLabelDecl:
		label := &node.AsmLabelDecl
		str = gb_string_appendc(str, ".")
		str = write_expr_to_string(str, label.name, flags)

	case Ast_AsmInstruction:
		instr := &node.AsmInstruction
		str = write_expr_to_string(str, instr.name, flags)
		for j in 0 ..< len(instr.operands) {
			if j == 0 {
				str = gb_string_appendc(str, " ")
			} else {
				str = gb_string_appendc(str, ", ")
			}
			operand := instr.operands[j]
			str = write_expr_to_string(str, operand, flags)
		}

	case Ast_AsmMemoryTerm:
		term := &node.AsmMemoryTerm
		assert(term.operand != nil)
		str = write_expr_to_string(str, term.operand, flags)
		if term.scale != nil {
			str = gb_string_append_length(
				str,
				raw_data(term.scale_op.string),
				len(term.scale_op.string),
			)
			str = write_expr_to_string(str, term.scale, flags)
		}
	case Ast_AsmMemoryOperand:
		op := &node.AsmMemoryOperand
		str = gb_string_appendc(str, "[")
		if op.segment_override != nil {
			str = write_expr_to_string(str, op.segment_override, flags)
			str = gb_string_appendc(str, ":")
		}
		for i in 0 ..< len(op.terms) {
			term := op.terms[i]
			assert(term.kind == Ast_AsmMemoryTerm)
			tok := term.AsmMemoryTerm.op
			if i > 0 || tok.kind != Token_Add {
				str = gb_string_appendc(str, " ")
				str = gb_string_append_length(
					str,
					raw_data(tok.string),
					len(tok.string),
				)
				str = gb_string_appendc(str, " ")
			}
			str = write_expr_to_string(str, term, flags)
		}
		str = gb_string_appendc(str, "]")
		if op.type != nil {
			str = gb_string_appendc(str, ":")
			str = write_expr_to_string(str, op.type, flags)
		}
	}

	return str
}

expr_to_string_Ast :: proc(expression: ^Ast) -> gbString {
	return write_expr_to_string(
		gb_string_make(heap_allocator(), ""),
		expression,
		ExprString_ShortLiterals,
	)
}

expr_to_string_Ast_allocator :: proc(
	expression: ^Ast,
	allocator: Allocator,
) -> gbString {
	return write_expr_to_string(
		gb_string_make(allocator, ""),
		expression,
		ExprString_ShortLiterals,
	)
}

expr_to_string_exact_Ast :: proc(expression: ^Ast) -> gbString {
	return write_expr_to_string(
		gb_string_make(heap_allocator(), ""),
		expression,
		0,
	)
}

expr_to_string_exact_Ast_allocator :: proc(
	expression: ^Ast,
	allocator: Allocator,
) -> gbString {
	return write_expr_to_string(gb_string_make(allocator, ""), expression, 0)
}

expr_to_string_shorthand :: proc(expression: ^Ast) -> gbString {
	return write_expr_to_string(
		gb_string_make(heap_allocator(), ""),
		expression,
		1,
	)
}

check_did_you_mean_type :: proc {
	check_did_you_mean_type_Array,
	check_did_you_mean_type_Slice,
}
lookup_procedure_parameter :: proc {
	lookup_procedure_parameter_TypeProc,
	lookup_procedure_parameter_Type,
}
add_to_seen_map :: proc {
	add_to_seen_map_range,
	add_to_seen_map_operand,
}
expr_to_string :: proc {
	expr_to_string_Ast,
	expr_to_string_Ast_allocator,
}
expr_to_string_exact :: proc {
	expr_to_string_exact_Ast,
	expr_to_string_exact_Ast_allocator,
}
