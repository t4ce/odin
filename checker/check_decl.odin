package checker

import "core:fmt"
import "core:mem"
import "core:strings"
import "core:sync"

// NOTE(bill): 'content_name' is for debugging and error messages
check_init_variable :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	operand: ^Operand,
	context_name: string,
) -> ^Type {
	if operand.mode == Addressing_Invalid ||
	   operand.type == t_invalid ||
	   e.type == t_invalid {
		if operand.mode == Addressing_Builtin {
			begin_error_block()
			defer end_error_block()
			expr_str := expr_to_string(operand.expr)
			error(
				operand.expr,
				"Cannot assign built-in procedure '%s' in %s",
				strings.to_string(expr_str),
				context_name,
			)
			error_line(
				"\tBuilt-in procedures are implemented by the compiler and might not be actually instantiated procedure\n",
			)
			operand.mode = Addressing_Invalid
			gb_string_free(expr_str)
		}

		if operand.mode == Addressing_ProcGroup {
			if e.type == nil {
				error(
					operand.expr,
					"Cannot determine type from overloaded procedure '%s'",
					operand.proc_group.token.string,
				)
			} else {
				check_assignment(ctx, operand, e.type, "variable assignment")
				if operand.mode != Addressing_Type {
					return operand.type
				}
			}
		}

		if e.type == nil {
			e.type = t_invalid
		}
		return nil
	}

	if e.kind == Entity_Variable {
		e.Variable.init_expr = operand.expr
	}

	if operand.mode == Addressing_Type {
		if e.type != nil &&
		   is_type_typeid(e.type) &&
		   !is_type_polymorphic(operand.type) {
			add_type_info_type(ctx, operand.type)
			add_type_and_value(
				ctx,
				operand.expr,
				Addressing_Value,
				e.type,
				exact_value_typeid(operand.type),
			)
			return e.type
		} else {
			begin_error_block()
			defer end_error_block()
			t := type_to_string(operand.type)
			defer gb_string_free(t)
			if is_type_polymorphic(operand.type) {
				error(
					operand.expr,
					"Cannot assign a non-specialized polymorphic type '%s' to variable '%s'",
					strings.to_string(t),
					e.token.string,
				)
			} else {
				error(
					operand.expr,
					"Cannot assign a type '%s' to variable '%s'",
					strings.to_string(t),
					e.token.string,
				)
			}
			if e.type == nil {
				error_line(
					"\tThe type of the variable '%s' cannot be inferred as a type and does not have a default type\n",
					e.token.string,
				)
			}
			e.type = operand.type
			return nil
		}
	}

	if e.type == nil {
		// NOTE(bill): Use the type of the operand
		t := operand.type
		if is_type_untyped(t) {
			if is_type_untyped_uninit(t) {
				error(e.token, "Invalid use of --- in %s", context_name)
				e.type = t_invalid
				return nil
			} else if t == t_invalid || is_type_untyped_nil(t) {
				error(e.token, "Invalid use of untyped nil in %s", context_name)
				e.type = t_invalid
				return nil
			}
			t = default_type(t)
		}
		if is_type_polymorphic(t) {
			e2 := entity_of_node(operand.expr)
			if e2 == nil {
				e.type = t_invalid
				return nil
			}
			if sync.atomic_load(&e2.state) != EntityState_Resolved {
				e.type = t
				return nil
			}
			str := type_to_string(t)
			defer gb_string_free(str)
			error(
				operand.expr,
				"Invalid use of a non-specialized polymorphic type '%s' in %s",
				strings.to_string(str),
				context_name,
			)
			e.type = t_invalid
			return nil
		} else if is_type_empty_union(t) {
			str := type_to_string(t)
			defer gb_string_free(str)
			error(
				e.token,
				"An empty union '%s' cannot be instantiated in %s",
				strings.to_string(str),
				context_name,
			)
			e.type = t_invalid
			return nil
		}
		assert(is_type_typed(t))
		e.type = t
	}

	sync.atomic_store(&e.parent_proc_decl, ctx.curr_proc_decl)
	check_assignment(ctx, operand, e.type, context_name)
	if operand.mode == Addressing_Invalid {
		return nil
	}
	return e.type
}

check_init_variables :: proc(
	ctx: ^CheckerContext,
	lhs: [^]^Entity,
	lhs_count: int,
	inits: []^Ast,
	context_name: string,
) {
	if (lhs == nil || lhs_count == 0) && len(inits) == 0 {
		return
	}

	// NOTE(bill): If there is a bad syntax error, rhs > lhs which would mean there would need to be
	// an extra allocation
	operands := make([dynamic]Operand, 0, 2 * lhs_count, temporary_allocator())
	defer delete(operands)
	check_unpack_arguments(
		ctx,
		lhs,
		lhs_count,
		&operands,
		inits,
		UnpackFlag_AllowOk | UnpackFlag_AllowUndef,
	)

	rhs_count := len(operands)
	max_ := min(lhs_count, rhs_count)
	for i in 0 ..< max_ {
		e := lhs[i]
		d := decl_info_of_entity(e)
		o := &operands[i]
		check_init_variable(ctx, e, o, context_name)
		if d != nil {
			d.init_expr = o.expr
		}
	}
	if rhs_count > 0 && lhs_count != rhs_count {
		error(
			lhs[0].token,
			"Assignment count mismatch '%d' = '%d'",
			lhs_count,
			rhs_count,
		)
	}
}

add_deps_from_child_to_parent :: proc(decl: ^DeclInfo) {
	if decl == nil {
		return
	}
	for p := decl.parent;
	    p != nil &&
	    (sync.atomic_load(&p.scope.flags) &
			    (ScopeFlag_Pkg | ScopeFlag_Global)) ==
		    0;
	    p = p.parent {
		rw_mutex_shared_lock(&decl.deps_mutex)
		rw_mutex_lock(&p.deps_mutex)
		for e in decl.deps.entries {
			ptr_set_add(&p.deps, e)
		}
		rw_mutex_unlock(&p.deps_mutex)
		rw_mutex_shared_unlock(&decl.deps_mutex)

		rw_mutex_shared_lock(&decl.type_info_deps_mutex)
		rw_mutex_lock(&p.type_info_deps_mutex)
		it := type_set_begin(&decl.type_info_deps)
		end := type_set_end(&decl.type_info_deps)
		for !TypeSetIterator_operator_eq(&it, end) {
			tt := TypeSetIterator_operator_TypeInfoPair_ptr(it)
			type_set_add(&p.type_info_deps, tt^)
			TypeSetIterator_operator_inc(&it)
		}
		rw_mutex_unlock(&p.type_info_deps_mutex)
		rw_mutex_shared_unlock(&decl.type_info_deps_mutex)
	}
}

override_entity_in_scope :: proc(
	original_entity: ^Entity,
	new_entity: ^Entity,
) {
	// NOTE(bill): The original_entity's scope may not be same scope that it was inserted into
	// e.g. file entity inserted into its package scope
	original_name := original_entity.token.string
	_ = original_name
	original_intern := entity_interned_name(original_entity)
	hash := sync.atomic_load(&original_entity.interned_name_hash)

	found_scope: ^Scope
	found_entity: ^Entity
	scope_lookup_parent(
		original_entity.scope,
		original_intern,
		&found_scope,
		&found_entity,
		hash,
	)
	if found_scope == nil {
		return
	}

	// IMPORTANT NOTE(bill, 2021-04-10): Overriding behaviour was flawed in that the
	// original entity was still used check checked, but the checking was only
	// relying on "constant" data such as the Entity.type and Entity.Constant.value
	//
	// Therefore two things can be done: the type can be assigned to state that it
	// has been "evaluated" and the variant data can be copied across
	rw_mutex_lock(&found_scope.mutex)
	scope_map_replace(&found_scope.elements, original_intern, hash, new_entity)
	rw_mutex_unlock(&found_scope.mutex)

	sync.atomic_or(&original_entity.flags, EntityFlag_Overridden)
	original_entity.type = new_entity.type
	original_entity.kind = new_entity.kind
	original_entity.decl_info = new_entity.decl_info
	original_entity.aliased_of = new_entity
	sync.atomic_store(
		&original_entity.identifier,
		sync.atomic_load(&new_entity.identifier),
	)

	if sync.atomic_load(&original_entity.identifier) != nil &&
	   sync.atomic_load(&original_entity.identifier).kind == Ast_Ident {
		sync.atomic_store(
			&sync.atomic_load(&original_entity.identifier).Ident.entity,
			new_entity,
		)
	}

	// IMPORTANT NOTE(bill, 2021-04-10): copy only the variants
	// This is most likely NEVER required, but it does not at all hurt to keep
	offset := int(
		uintptr(&original_entity.Dummy.start) - uintptr(original_entity),
	)
	size := size_of(Entity) - offset
	dst := ([^]byte)(rawptr(&original_entity.Dummy.start))[:size]
	src := ([^]byte)(rawptr(&new_entity.Dummy.start))[:size]
	copy(dst, src)
}

check_override_as_type_due_to_aliasing :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	entity: ^Entity,
	init: ^Ast,
	named_type: ^Type,
) -> bool {
	if entity != nil && entity.kind == Entity_TypeName {
		// @TypeAliasingProblem
		// NOTE(bill, 2022-02-03): This is used to solve the problem caused by type aliases
		// being "confused" as constants
		//
		//         A :: B
		//         C :: proc "c" (^A)
		//         B :: struct {x: C}
		//
		//     A gets evaluated first, and then checks B.
		//     B then checks C.
		//     C then tries to check A which is unresolved but thought to be a constant.
		//     Therefore within C's check, A errs as "not a type".
		//
		// This is because a const declaration may or may not be a type and this cannot
		// be determined from a syntactical standpoint.
		// This check allows the compiler to override the entity to be checked as a type.
		//
		// There is no problem if B is prefixed with the `#type` helper enforcing at
		// both a syntax and semantic level that B must be a type.
		//
		//         A :: #type B
		//
		// This approach is not fool proof and can fail in case such as:
		//
		//         X :: type_of(x)
		//         X :: Foo(int).Type
		//
		// Since even these kind of declarations may cause weird checking cycles.
		// For the time being, these are going to be treated as an unfortunate error
		// until there is a proper delaying system to try declaration again if they
		// have failed.
		if e.type != nil && is_type_typed(e.type) {
			return false
		}
		e.kind = Entity_TypeName
		check_type_decl(ctx, e, init, named_type)
		return true
	}
	return false
}

check_proc_decl :: proc(ctx: ^CheckerContext, e: ^Entity, d: ^DeclInfo) {
	assert(e.type == nil)
	if d.proc_lit.kind != Ast_ProcLit {
		// TOOD(bill): Better error message
		error(d.proc_lit, "Expected a procedure to check")
		return
	}
	proc_type := e.type
	if d.proc_.gen_proc_type != nil {
		proc_type = d.proc_.gen_proc_type
	} else {
		proc_type = alloc_type_proc(
			e.scope,
			nil,
			0,
			nil,
			0,
			false,
			default_calling_convention(),
		)
	}
	e.type = proc_type
	pl := &d.proc_lit.ProcLit
	check_open_scope(ctx, pl.type)
	defer check_close_scope(ctx)
	ctx.scope.procedure_entity = e
	decl_type: ^Type
	if d.type_expr != nil {
		decl_type = check_type(ctx, d.type_expr)
		if !is_type_proc(decl_type) {
			str := type_to_string(decl_type)
			error(
				d.type_expr,
				"Expected a procedure type, got '%s'",
				strings.to_string(str),
			)
			gb_string_free(str)
		}
	}
	tmp_ctx := ctx^
	tmp_ctx.allow_polymorphic_types = true
	if decl_type != nil {
		tmp_ctx.type_hint = decl_type
	}
	check_procedure_type(&tmp_ctx, proc_type, pl.type, nil)
	if decl_type != nil {
		x: Operand
		x.type = e.type
		x.mode = Addressing_Variable
		if !check_is_assignable_to(ctx, &x, decl_type) {
			expr_str := expr_to_string(d.proc_lit)
			op_type_str := type_to_string(e.type)
			type_str := type_to_string(decl_type)
			error(
				e.token,
				"Cannot assign '%s' of type '%s' to '%s'",
				strings.to_string(expr_str),
				strings.to_string(op_type_str),
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			gb_string_free(op_type_str)
			gb_string_free(expr_str)
		}
	}
	pt := &proc_type.Proc
	ac := make_attribute_context(
		e.Procedure.link_prefix,
		e.Procedure.link_suffix,
	)
	if d != nil {
		proc_decl_attribute_ := DeclAttributeProc(proc_decl_attribute)
		check_decl_attributes(ctx, d.attributes, &proc_decl_attribute_, &ac)
	}
	if ac.test {
		sync.atomic_or(&e.flags, EntityFlag_Test)}
	if ac.init && ac.fini {
		error(
			e.token,
			"A procedure cannot be both declared as @(init) and @(fini)",
		)
	} else if ac.init {
		sync.atomic_or(&e.flags, EntityFlag_Init)} else if ac.fini {
		sync.atomic_or(&e.flags, EntityFlag_Fini)}
	if build_context.disable_init_fini &&
	   (sync.atomic_load(&e.flags) & (EntityFlag_Init | EntityFlag_Fini)) != 0 {
		error(
			e.token,
			"@(init) and @(fini) have been disabled with '-disable-init-fini'",
		)
	}
	if ac.set_cold {
		sync.atomic_or(&e.flags, EntityFlag_Cold)}
	e.Procedure.optimization_mode = ProcedureOptimizationMode(
		ac.optimization_mode,
	)
	check_objc_methods(ctx, e, &ac)
	check_target_feature_attributes(&ac, e, proc_type)
	#partial switch e.Procedure.optimization_mode {
	case ProcedureOptimizationMode_None:
		if pl.inlining == ProcInlining_inline {
			error(
				e.token,
				"#force_inline cannot be used in conjunction with the attribute 'optimization_mode' with neither \"none\" nor \"minimal\"",
			)
		}
	}
	// NOTE(harold): For Objective-C method implementations, this must happen after
	//				 check_objc_methods() is called as it re-sets ac.is_export to true unconditionally.
	//				 The same is true for the linkage, set below.
	e.Procedure.entry_point_only = ac.entry_point_only
	e.Procedure.is_export = ac.is_export
	has_instrumentation := false
	if pl.body == nil {
		has_instrumentation = false
		if ac.no_instrumentation != Instrumentation_Default {
			error(
				e.token,
				"@(no_instrumentation) is not allowed on foreign procedures",
			)
		}
	} else {
		file := e.token.pos.file_id != 0 ? global_files[e.token.pos.file_id] : nil
		if file != nil {
			has_instrumentation = (file.flags & AstFile_NoInstrumentation) == 0
		}
		switch ac.no_instrumentation {
		case Instrumentation_Enabled:
			has_instrumentation = true
		case Instrumentation_Default:
		case Instrumentation_Disabled:
			has_instrumentation = false
		}
	}
	instrumentation_proc_type_str := "proc \"contextless\" (proc_address: rawptr, call_site_return_address: rawptr, loc: runtime.Source_Code_Location)"
	if ac.instrumentation_enter && ac.instrumentation_exit {
		error(
			e.token,
			"A procedure cannot be marked with both @(instrumentation_enter) and @(instrumentation_exit)",
		)
		has_instrumentation = false
		sync.atomic_or(
			&e.flags,
			EntityFlag_Require,
		)} else if ac.instrumentation_enter {
		init_core_source_code_location(ctx.checker)
		if !is_valid_instrumentation_call(e.type) {
			init_core_source_code_location(ctx.checker)
			s := type_to_string(e.type)
			error(
				e.token,
				"@(instrumentation_enter) procedures must have the type '%s', got %s",
				instrumentation_proc_type_str,
				strings.to_string(s),
			)
			gb_string_free(s)
		}
		if (sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg)) ==
		   0 {
			error(
				e.token,
				"@(instrumentation_enter) procedures must be declared at the file scope",
			)
		}
		mutex_lock(&ctx.info.instrumentation_mutex)
		defer mutex_unlock(&ctx.info.instrumentation_mutex)
		if ctx.info.instrumentation_enter_entity != nil {
			error(e.token, "@(instrumentation_enter) has already been set")
		} else {
			ctx.info.instrumentation_enter_entity = e
		}
		has_instrumentation = false
		sync.atomic_or(
			&e.flags,
			EntityFlag_Require,
		)} else if ac.instrumentation_exit {
		init_core_source_code_location(ctx.checker)
		if !is_valid_instrumentation_call(e.type) {
			s := type_to_string(e.type)
			error(
				e.token,
				"@(instrumentation_exit) procedures must have the type '%s', got %s",
				instrumentation_proc_type_str,
				strings.to_string(s),
			)
			gb_string_free(s)
		}
		if (sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg)) ==
		   0 {
			error(
				e.token,
				"@(instrumentation_exit) procedures must be declared at the file scope",
			)
		}
		mutex_lock(&ctx.info.instrumentation_mutex)
		defer mutex_unlock(&ctx.info.instrumentation_mutex)
		if ctx.info.instrumentation_exit_entity != nil {
			error(e.token, "@(instrumentation_exit) has already been set")
		} else {
			ctx.info.instrumentation_exit_entity = e
		}
		has_instrumentation = false
		sync.atomic_or(&e.flags, EntityFlag_Require)}
	e.Procedure.has_instrumentation = has_instrumentation
	e.Procedure.no_sanitize_address = ac.no_sanitize_address
	e.Procedure.no_sanitize_memory = ac.no_sanitize_memory
	e.Procedure.no_sanitize_thread = ac.no_sanitize_thread
	e.Procedure.fast_math_flags = ac.fast_math_flags
	e.Procedure.futex = ProcedureFutex(ac.futex)
	e.Procedure.synchronizes = ac.synchronizes
	e.Procedure.synchronizes_shared = ac.synchronizes_shared
	if ac.futex == u8(ProcedureFutex_None) && len(ac.futex_parameter) != 0 {
		error(e.token, "@(futex_parameter) can only be used with @(futex)")
	}
	if ac.futex != u8(ProcedureFutex_None) {
		param: ^Entity
		if pt.param_count > 0 {
			for i in 0 ..< len(pt.params.Tuple.variables) {
				v := pt.params.Tuple.variables[i]
				if len(ac.futex_parameter) == 0 ||
				   v.token.string == ac.futex_parameter {
					param = v
					e.Procedure.futex_parameter = i32(i)
					break
				}
			}
		}
		if param == nil && len(ac.futex_parameter) != 0 {
			error(
				e.token,
				"@(futex_parameter) names '%s', which is not a parameter of '%s'",
				ac.futex_parameter,
				e.token.string,
			)
		} else if param == nil ||
		   !is_type_pointer(param.type) ||
		   !(is_type_integer(type_deref(param.type)) ||
				   is_type_polymorphic(type_deref(param.type))) {
			error(
				e.token,
				"A procedure with @(futex) must take a pointer to an integer as its first parameter, or the one @(futex_parameter) names, which is what it waits on or wakes",
			)
		}
	}
	e.deprecated_message = ac.deprecated_message
	e.warning_message = ac.warning_message
	ac.link_name = handle_link_name(
		ctx,
		e.token,
		ac.link_name,
		ac.link_prefix,
		ac.link_suffix,
	)
	if len(ac.link_section) > 0 {
		e.Procedure.link_section = ac.link_section
	}
	if ac.has_disabled_proc {
		if ac.disabled_proc {
			sync.atomic_or(&e.flags, EntityFlag_Disabled)}
		t := base_type(e.type)
		assert(t.kind == Type_Proc)
		if t.Proc.result_count != 0 {
			error(
				e.token,
				"Procedure with the 'disabled' attribute may not have any return values",
			)
		}
	}
	// NOTE(harold): See export/linkage note above(where is_export is assigned) regarding Objective-C method implementations
	is_foreign := e.Procedure.is_foreign
	is_export := e.Procedure.is_export
	if len(ac.linkage) != 0 {
		if ac.linkage ==
		   "internal" {sync.atomic_or(&e.flags, EntityFlag_CustomLinkage_Internal)} else if ac.linkage == "strong" {sync.atomic_or(&e.flags, EntityFlag_CustomLinkage_Strong)} else if ac.linkage == "weak" {sync.atomic_or(&e.flags, EntityFlag_CustomLinkage_Weak)} else if ac.linkage == "link_once" {sync.atomic_or(&e.flags, EntityFlag_CustomLinkage_LinkOnce)}
		if is_foreign &&
		   (sync.atomic_load(&e.flags) & EntityFlag_CustomLinkage_Internal) != 0 {
			error(
				e.token,
				"A foreign procedure may not have an \"internal\" linkage",
			)
		}
	}
	if ac.require_declaration {
		sync.atomic_or(&e.flags, EntityFlag_Require)
		pl.inlining = ProcInlining_no_inline
	}
	if e.pkg != nil &&
	   e.token.string == "main" &&
	   !build_context.no_entry_point {
		if e.pkg.kind != Package_Runtime {
			if pt.param_count != 0 || pt.result_count != 0 {
				str := type_to_string(proc_type)
				error(
					e.token,
					"Procedure type of 'main' was expected to be 'proc()', got %s",
					strings.to_string(str),
				)
				gb_string_free(str)
			}
			if build_context.bedrock {
				#partial switch pt.calling_convention {
				case ProcCC_Odin, ProcCC_Contextless:
				// Okay
				case:
					error(
						e.token,
						"Procedure 'main' cannot have a custom calling convention beyond \"odin\" and \"contextless\" with '-bedrock'",
					)
					pt.calling_convention = ProcCC_Odin
				}
			} else {
				if pt.calling_convention != default_calling_convention() {
					error(
						e.token,
						"Procedure 'main' cannot have a custom calling convention",
					)
				}
				pt.calling_convention = default_calling_convention()
			}
			if e.pkg.kind == Package_Init {
				mutex_lock(&ctx.info.entry_point_mutex)
				prev_entry_point := ctx.info.entry_point
				if prev_entry_point == nil {
					ctx.info.entry_point = e
				}
				mutex_unlock(&ctx.info.entry_point_mutex)
				if prev_entry_point != nil {
					begin_error_block()
					error(e.token, "Redeclaration of the entry point procedure 'main'")
					error_line(
						"\tSuggestion: Is this a single-file package? If so, try compiling using the `-file` flag.\n",
					)
					end_error_block()
				}
			}
		}
	}
	if is_foreign && is_export {
		error(pl.type, "A foreign procedure cannot have an 'export' tag")
	}
	if pt.is_polymorphic {
		if pl.body == nil {
			error(e.token, "Polymorphic procedures must have a body")
		}
		if is_foreign {
			error(e.token, "A foreign procedure cannot be a polymorphic")
			return
		}
	}
	if pl.body != nil {
		if is_foreign {
			error(pl.body, "A foreign procedure cannot have a body")
		}
		// if (proc_type->Proc.c_vararg) {
		// 	error(pl->body, "A procedure with a '#c_vararg' field cannot have a body and must be foreign");
		// }
		d.scope = ctx.scope
		assert(pl.body.kind == Ast_BlockStmt)
		if !pt.is_polymorphic {
			check_procedure_later(
				ctx.checker,
				ctx.file,
				e.token,
				d,
				proc_type,
				pl.body,
				pl.tags,
			)
		}
	} else if !is_foreign && !e.Procedure.is_objc_impl_or_import {
		if e.Procedure.is_export {
			error(e.token, "Foreign export procedures must have a body")
		} else {
			error(e.token, "Only a foreign procedure cannot have a body")
		}
	}
	if ac.require_results {
		if pt.result_count == 0 {
			error(
				pl.type,
				"'require_results' is not needed on a procedure with no results",
			)
		} else {
			pt.require_results = true
		}
	} else if d.foreign_require_results && pt.result_count != 0 {
		pt.require_results = true
	}
	if len(ac.link_name) > 0 {
		ln := ac.link_name
		e.Procedure.link_name = ln
		if ln == "memcpy" ||
		   ln == "memmove" ||
		   ln == "mem_copy" ||
		   ln == "mem_copy_non_overlapping" {
			e.Procedure.is_memcpy_like = true
		}
	}
	if ac.deferred_procedure.entity != nil {
		e.Procedure.deferred_procedure = ac.deferred_procedure
		mpsc_enqueue(&ctx.checker.procs_with_deferred_to_check, e)
	}
	if is_foreign {
		name := e.token.string
		if len(e.Procedure.link_name) > 0 {name = e.Procedure.link_name}
		foreign_library := init_entity_foreign_library(ctx, e)
		e.Procedure.is_foreign = true
		e.Procedure.link_name = name
		e.Procedure.foreign_library = foreign_library
		if is_arch_wasm() && foreign_library != nil {
			// NOTE(bill): this must be delayed because the foreign import paths might not be evaluated yet until much later
			mpsc_enqueue(&ctx.info.foreign_decls_to_check, e)
		} else if !e.Procedure.is_objc_impl_or_import {
			check_foreign_procedure(ctx, e, d)
		}
	} else {
		name := e.token.string
		if len(e.Procedure.link_name) > 0 {name = e.Procedure.link_name}
		if len(e.Procedure.link_name) > 0 || is_export {
			add_link_name_use(ctx.info, name, e, d, LinkNameUse_Procedure)
		}
	}
	if len(e.Procedure.link_name) > 0 {
		sync.atomic_or(&e.flags, EntityFlag_CustomLinkName)}
}

check_try_override_const_decl :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	entity: ^Entity,
	init: ^Ast,
	named_type: ^Type,
) -> bool {
	init := init
	if entity == nil {
		for {
			init = unparen_expr(init)
			if init == nil {
				return false
			}
			if init.kind == Ast_TernaryWhenExpr {
				we := &init.TernaryWhenExpr
				if we.cond == nil {
					return false
				}
				if AstTypeAndValue_value(&we.cond.tav).kind != ExactValue_Bool {
					return false
				}
				init = AstTypeAndValue_value(&we.cond.tav).value_bool ? we.x : we.y
				continue
			}
			if init.kind == Ast_ProcLit {
				// NOTE(bill, 2024-07-04): Override as a procedure entity because this could be within a `when` statement
				e.kind = Entity_Procedure
				e.type = nil
				d := decl_info_of_entity(e)
				init_decl_info_proc(d, init)
				check_proc_decl(ctx, e, d)
				return true
			}
			break
		}
		return false
	}
	#partial switch entity.kind {
	case Entity_TypeName:
		if check_override_as_type_due_to_aliasing(
			ctx,
			e,
			entity,
			init,
			named_type,
		) {
			return true
		}
	case Entity_Builtin:
		if e.type != nil {
			return false
		}
		e.kind = Entity_Builtin
		e.Builtin.id = entity.Builtin.id
		e.type = t_invalid
		return true
	}
	if e.type != nil && entity.type != nil {
		x: Operand
		x.type = entity.type
		x.mode = Addressing_Variable
		if !check_is_assignable_to(ctx, &x, e.type) {
			return false
		}
	}
	// NOTE(bill): Override aliased entity
	#partial switch entity.kind {
	case Entity_ProcGroup, Entity_Procedure:
		override_entity_in_scope(e, entity)
		return true
	}
	return false
}

check_init_constant :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	operand: ^Operand,
) {
	if operand.mode == Addressing_Invalid ||
	   operand.type == t_invalid ||
	   e.type == t_invalid {
		if e.type == nil {
			e.type = t_invalid
		}
		return
	}
	if operand.mode != Addressing_Constant {
		entity := entity_of_node(operand.expr)
		if check_try_override_const_decl(ctx, e, entity, operand.expr, nil) {
			return
		}
	}
	if operand.mode != Addressing_Constant {
		str := expr_to_string(operand.expr)
		error(
			operand.expr,
			"'%s' is not a compile-time known constant",
			strings.to_string(str),
		)
		gb_string_free(str)
		if e.type == nil {
			e.type = t_invalid
		}
		return
	}
	if e.type == nil { 	// NOTE(bill): type inference
		e.type = operand.type
	}
	check_assignment(ctx, operand, e.type, "constant declaration")
	if operand.mode == Addressing_Invalid {
		return
	}
	if is_type_proc(e.type) {
		error(e.token, "Illegal declaration of a constant procedure value")
	}
	if is_type_any(e.type) {
		error(e.token, "Illegal declaration of a constant 'any' value")
	}
	sync.atomic_store(&e.parent_proc_decl, ctx.curr_proc_decl)
	e.Constant.value = operand.value
}

is_type_distinct :: proc(node: ^Ast) -> bool {
	node := node
	for {
		if node == nil {
			return false
		}
		if node.kind == Ast_ParenExpr {
			node = node.ParenExpr.expr
		} else if node.kind == Ast_HelperType {
			node = node.HelperType.type
		} else {
			break
		}
	}
	#partial switch node.kind {
	case Ast_DistinctType:
		return true
	case Ast_StructType,
	     Ast_UnionType,
	     Ast_EnumType,
	     Ast_ProcType,
	     Ast_BitFieldType:
		return true
	case Ast_PointerType, Ast_ArrayType, Ast_DynamicArrayType, Ast_MapType:
		return false
	}
	return false
}

remove_type_alias_clutter :: proc(node: ^Ast) -> ^Ast {
	node := node
	for {
		if node == nil {
			return nil
		}
		if node.kind == Ast_ParenExpr {
			node = node.ParenExpr.expr
		} else if node.kind == Ast_DistinctType {
			node = node.DistinctType.type
		} else {
			return node
		}
	}
}

clone_enum_type :: proc(
	ctx: ^CheckerContext,
	original_enum_type: ^Type,
	named_type: ^Type,
) -> ^Type {
	// NOTE(bill, 2022-02-05): Stupid edge case for `distinct` declarations
	//
	//         X :: enum {A, B, C}
	//         Y :: distinct X
	//
	// To make Y be just like X, it will need to copy the elements of X and change their type
	// so that they match Y rather than X.
	assert(original_enum_type != nil)
	assert(named_type != nil)
	assert(original_enum_type.kind == Type_Enum)
	assert(named_type.kind == Type_Named)

	parent := original_enum_type.Enum.scope.parent
	scope := create_scope(nil, parent)
	et := alloc_type_enum()
	et.Enum.base_type = original_enum_type.Enum.base_type
	et.Enum.min_value = original_enum_type.Enum.min_value
	et.Enum.max_value = original_enum_type.Enum.max_value
	et.Enum.min_value_index = original_enum_type.Enum.min_value_index
	et.Enum.max_value_index = original_enum_type.Enum.max_value_index
	et.Enum.scope = scope

	fields := make(
		[dynamic]^Entity,
		len(original_enum_type.Enum.fields),
		permanent_allocator(),
	)
	for i in 0 ..< len(fields) {
		old := original_enum_type.Enum.fields[i]
		e := alloc_entity_constant(
			scope,
			old.token,
			named_type,
			old.Constant.value,
		)
		e.file = old.file
		sync.atomic_store(
			&e.identifier,
			clone_ast(sync.atomic_load(&old.identifier)),
		)
		sync.atomic_or(&e.flags, EntityFlag_Visited)
		sync.atomic_store(&e.state, EntityState_Resolved)
		e.Constant.flags = old.Constant.flags
		e.Constant.docs = old.Constant.docs
		e.Constant.comment = old.Constant.comment
		fields[i] = e
		add_entity(ctx, scope, nil, e)
		add_entity_use(ctx, sync.atomic_load(&e.identifier), e)
	}
	et.Enum.fields = fields
	return et
}

check_type_decl :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	init_expr: ^Ast,
	def: ^Type,
) {
	assert(e.type == nil)
	decl := decl_info_of_entity(e)
	is_distinct := is_type_distinct(init_expr)
	te := remove_type_alias_clutter(init_expr)
	e.type = t_invalid
	name := e.token.string
	named := alloc_type_named(name, nil, e)
	if def != nil && def.kind == Type_Named {
		def.Named.base = named
	}
	e.type = named

	if !is_distinct {
		e.TypeName.is_type_alias = true
	}
	check_type_path_push(ctx, e)
	bt := check_type_expr(ctx, te, named)
	check_type_path_pop(ctx)
	base := base_type(bt)
	if base == nil {
		// `bt` is a named type that is still being checked, e.g. a cycle back through a
		// pointer or slice, so chain to it and let it resolve when it does.
		base = bt
	} else if is_distinct && bt.kind == Type_Named && base.kind == Type_Enum {
		base = clone_enum_type(ctx, base, named)
	}
	named.Named.base = base

	if is_distinct {
		if is_type_typeid(e.type) {
			error(init_expr, "'distinct' cannot be applied to 'typeid'")
			is_distinct = false
		} else if is_type_any(e.type) {
			error(init_expr, "'distinct' cannot be applied to 'any'")
			is_distinct = false
		} else if is_type_simd_vector(e.type) || is_type_soa_pointer(e.type) {
			str := type_to_string(e.type)
			error(
				init_expr,
				"'distinct' cannot be applied to '%s'",
				strings.to_string(str),
			)
			gb_string_free(str)
			is_distinct = false
		}
	} else {
		if is_type_typeid(e.type) {
			error(init_expr, "'typeid' cannot be aliased")
		} else if is_type_any(e.type) {
			error(init_expr, "'any' cannot be aliased")
		}
	}
	if !is_distinct {
		e.type = bt
		named.Named.base = bt
	}
	e.TypeName.is_type_alias = !is_distinct

	if decl.type_expr != nil {
		t := check_type(ctx, decl.type_expr)
		if t != nil && !is_type_typeid(t) {
			operand: Operand
			operand.mode = Addressing_Type
			operand.type = e.type
			operand.expr = init_expr
			check_assignment(ctx, &operand, t, "constant declaration")
		}
	}

	if decl != nil {
		ac: AttributeContext
		type_decl_attribute_ := DeclAttributeProc(type_decl_attribute)
		check_decl_attributes(ctx, decl.attributes, &type_decl_attribute_, &ac)
		e.deprecated_message = ac.deprecated_message
		if e.kind == Entity_TypeName && ac.objc_class != "" {
			e.TypeName.objc_class_name = ac.objc_class
			if ac.objc_is_implementation {
				e.TypeName.objc_is_implementation = ac.objc_is_implementation
				e.TypeName.objc_superclass = ac.objc_superclass
				e.TypeName.objc_ivar = ac.objc_ivar
				e.TypeName.objc_context_provider = ac.objc_context_provider

				mutex_lock(&ctx.info.objc_class_name_mutex)
				class_exists := string_set_update(
					&ctx.info.obcj_class_name_set,
					ac.objc_class,
				)
				mutex_unlock(&ctx.info.objc_class_name_mutex)
				if class_exists {
					error(
						e.token,
						"@(objc_class) name '%s' has already been used elsewhere",
						ac.objc_class,
					)
				}
				mpsc_enqueue(&ctx.info.objc_class_implementations, e)
				assert(
					e.TypeName.objc_ivar == nil ||
					e.TypeName.objc_ivar.kind == Type_Named,
				)

				// Enqueue the contex_provider proc to be checked after it is resolved
				if e.TypeName.objc_context_provider != nil {
					mpsc_enqueue(
						&ctx.checker.procs_with_objc_context_provider_to_check,
						e,
					)
				}

				// TODO(harold): I think there's a Check elsewhere in the checker for checking cycles.
				//					See about moving this to the right location.
				// Ensure superclass hierarchy are all Objective-C classes and does not cycle

				// NOTE(harold): We check for superclass unconditionally (before checking if super is null)
				//				 because this should be the case 99.99% of the time. Not subclassing something that
				//				 is, or is the child of, NSObject means the objc runtime messaging will not properly work on this type.
				super_set: TypeSet
				type_set_init(&super_set, 8)
				defer type_set_destroy(&super_set)
				type_set_update(&super_set, e.type)
				super := ac.objc_superclass
				for super != nil {
					if super.kind != Type_Named {
						error(
							e.token,
							"@(objc_superclass) Referenced type must be a named struct",
						)
						break
					}
					if type_set_update(&super_set, super) {
						error(
							e.token,
							"@(objc_superclass) Superclass hierarchy cycle encountered",
						)
						break
					}
					check_single_global_entity(
						ctx.checker,
						super.Named.type_name,
						super.Named.type_name.decl_info,
					)
					named_type := base_named_type(super)
					assert(named_type.kind == Type_Named)
					if !is_type_objc_object(named_type) {
						error(
							e.token,
							"@(objc_superclass) Superclass '%s' must be an Objective-C class",
							named_type.Named.name,
						)
						break
					}
					if named_type.Named.type_name.TypeName.objc_class_name == "" {
						error(
							e.token,
							"@(objc_superclass) Superclass '%s' must have a valid @(objc_class) attribute",
							named_type.Named.name,
						)
						break
					}
					super = named_type.Named.type_name.TypeName.objc_superclass
				}
			} else {
				if ac.objc_ivar != nil {
					error(
						e.token,
						"@(objc_ivar) may only be applied when the @(obj_implement) attribute is also applied",
					)
				} else if ac.objc_context_provider != nil {
					error(
						e.token,
						"@(objc_context_provider) may only be applied when the @(obj_implement) attribute is also applied",
					)
				}
			}
			if type_size_of(e.type) > 0 {
				error(e.token, "@(objc_class) marked type must be of zero size")
			}
		} else if ac.objc_is_implementation {
			error(
				e.token,
				"@(objc_implement) may only be applied when the @(objc_class) attribute is also applied",
			)
		}
		if ac.raddbg_type_view {
			type_view: RaddbgTypeView
			type_view.type = e.type
			type_view.view = ac.raddbg_type_view_string
			mpsc_enqueue(&ctx.info.raddbg_type_views_queue, type_view)
		}
	}

	// using decl
	if decl.is_using {
		error(
			init_expr,
			"'using' an enum declaration is not allowed, prefer using implicit selector expressions e.g. '.A'",
		)
	}
}

check_const_decl :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	type_expr: ^Ast,
	init: ^Ast,
	named_type: ^Type,
) {
	init := init
	assert(e.type == nil)
	assert(e.kind == Entity_Constant)
	init = unparen_expr(init)
	if (sync.atomic_load(&e.flags) & EntityFlag_Visited) != 0 {
		e.type = t_invalid
		return
	}
	sync.atomic_or(&e.flags, EntityFlag_Visited)
	if type_expr != nil {
		e.type = check_type(ctx, type_expr)
		if are_types_identical(e.type, t_typeid) {
			e.type = nil
			e.kind = Entity_TypeName
			check_type_decl(ctx, e, init, named_type)
			return
		}
	}
	operand: Operand
	if init != nil {
		entity := check_entity_from_ident_or_selector(ctx, init, false)
		if check_override_as_type_due_to_aliasing(
			ctx,
			e,
			entity,
			init,
			named_type,
		) {
			return
		}
		entity = nil
		if init.kind == Ast_Ident {
			entity = check_ident(ctx, &operand, init, nil, e.type, true)
		} else if init.kind == Ast_SelectorExpr {
			entity = check_selector(ctx, &operand, init, e.type)
		} else {
			check_expr_or_type(ctx, &operand, init, e.type)
			if init.kind == Ast_CallExpr {
				entity = init.CallExpr.entity_procedure_of
			}
		}
		#partial switch operand.mode {
		case Addressing_Type:
			if e.type != nil && !is_type_typeid(e.type) {
				check_assignment(ctx, &operand, e.type, "constant declaration")
			}
			e.kind = Entity_TypeName
			e.type = nil
			if entity != nil &&
			   entity.type != nil &&
			   is_type_polymorphic_record_unspecialized(entity.type) {
				decl := decl_info_of_entity(e)
				if decl != nil {
					if len(decl.attributes) > 0 {
						error(
							decl.attributes[0],
							"Constant alias declarations cannot have attributes",
						)
					}
				}
				override_entity_in_scope(e, entity)
				return
			}
			check_type_decl(ctx, e, ctx.decl.init_expr, named_type)
			return

		// NOTE(bill): Check to see if the expression it to be aliases
		case Addressing_Builtin:
			if e.type != nil {
				error(
					type_expr,
					"A constant alias of a built-in procedure may not have a type initializer",
				)
			}
			e.kind = Entity_Builtin
			e.Builtin.id = i32(operand.builtin_id)
			e.type = t_invalid
			return
		case Addressing_ProcGroup:
			assert(operand.proc_group != nil)
			assert(operand.proc_group.kind == Entity_ProcGroup)
			// NOTE(bill, 2020-06-10): It is better to just clone the contents than overriding the entity in the scope
			// Thank goodness I made entities a tagged union to allow for this implace patching
			e.kind = Entity_ProcGroup
			e.ProcGroup.entities = make(
				[dynamic]^Entity,
				len(operand.proc_group.ProcGroup.entities),
				heap_allocator(),
			)
			copy(e.ProcGroup.entities[:], operand.proc_group.ProcGroup.entities[:])
			return
		}
		if entity != nil {
			if e.type != nil {
				x: Operand
				x.type = entity.type
				x.mode = Addressing_Variable
				if entity.kind == Entity_Constant {
					x.mode = Addressing_Constant
					x.value = entity.Constant.value
				}
				if !check_is_assignable_to(ctx, &x, e.type) {
					expr_str := expr_to_string(init)
					op_type_str := type_to_string(entity.type)
					type_str := type_to_string(e.type)
					error(
						e.token,
						"Cannot assign '%s' of type '%s' to '%s'",
						strings.to_string(expr_str),
						strings.to_string(op_type_str),
						strings.to_string(type_str),
					)
					gb_string_free(type_str)
					gb_string_free(op_type_str)
					gb_string_free(expr_str)
				}
			}
			// NOTE(bill): Override aliased entity
			#partial switch entity.kind {
			case Entity_ProcGroup,
			     Entity_Procedure,
			     Entity_LibraryName,
			     Entity_ImportName:
				decl := decl_info_of_entity(e)
				if decl != nil {
					if len(decl.attributes) > 0 {
						error(
							decl.attributes[0],
							"Constant alias declarations cannot have attributes",
						)
					}
				}
				override_entity_in_scope(e, entity)
				return
			}
		}
	}
	check_init_constant(ctx, e, &operand)
	if operand.mode == Addressing_Invalid ||
	   base_type(operand.type) == t_invalid {
		str := expr_to_string(init)
		error(init, "Invalid declaration value '%s'", strings.to_string(str))
		gb_string_free(str)
	}
	decl := decl_info_of_entity(e)
	if decl != nil {
		const_decl_attribute_ := DeclAttributeProc(const_decl_attribute)
		check_decl_attributes(ctx, decl.attributes, &const_decl_attribute_, nil)
	}
}

sig_compare_Type :: proc(a: ^TypeCheckSig, x: ^Type, y: ^Type) -> bool {
	x := core_type(x)
	y := core_type(y)
	return a^(x) && a^(y)
}

sig_compare_TypeCheckSig :: proc(
	a: ^TypeCheckSig,
	b: ^TypeCheckSig,
	x: ^Type,
	y: ^Type,
) -> bool {
	x := core_type(x)
	y := core_type(y)
	if a^ == b^ {
		return sig_compare_Type(a, x, y)
	}
	return (a^(x) && b^(y)) || (b^(x) && a^(y))
}

signature_parameter_similar_enough :: proc(x: ^Type, y: ^Type) -> bool {
	x := x
	y := y
	if is_type_bit_set(x) {
		x = bit_set_to_int(x)
	}
	if is_type_bit_set(y) {
		y = bit_set_to_int(y)
	}
	is_pointer := TypeCheckSig(is_type_pointer)
	is_multi_pointer := TypeCheckSig(is_type_multi_pointer)
	is_proc := TypeCheckSig(is_type_proc)
	is_integer := TypeCheckSig(is_type_integer)
	is_boolean := TypeCheckSig(is_type_boolean)
	is_cstring := TypeCheckSig(is_type_cstring)
	is_u8_ptr := TypeCheckSig(is_type_u8_ptr)
	is_u8_multi_ptr := TypeCheckSig(is_type_u8_multi_ptr)
	is_cstring16 := TypeCheckSig(is_type_cstring16)
	is_u16_ptr := TypeCheckSig(is_type_u16_ptr)
	is_u16_multi_ptr := TypeCheckSig(is_type_u16_multi_ptr)
	is_uintptr := TypeCheckSig(is_type_uintptr)
	is_rawptr := TypeCheckSig(is_type_rawptr)
	is_slice := TypeCheckSig(is_type_slice)

	if sig_compare_Type(&is_pointer, x, y) {return true}
	if sig_compare_Type(&is_multi_pointer, x, y) {return true}
	if sig_compare_Type(&is_proc, x, y) {return true}
	if sig_compare_Type(&is_integer, x, y) {
		assert(core_type(x).kind == Type_Basic)
		assert(core_type(y).kind == Type_Basic)
		sx := type_size_of(x)
		sy := type_size_of(y)
		if sx == sy {return true}
	}
	if sig_compare_TypeCheckSig(&is_integer, &is_boolean, x, y) {
		assert(core_type(x).kind == Type_Basic)
		assert(core_type(y).kind == Type_Basic)
		sx := type_size_of(x)
		sy := type_size_of(y)
		if sx == sy {return true}
	}
	if sig_compare_TypeCheckSig(&is_cstring, &is_u8_ptr, x, y) {return true}
	if sig_compare_TypeCheckSig(
		&is_cstring,
		&is_u8_multi_ptr,
		x,
		y,
	) {return true}
	if sig_compare_TypeCheckSig(&is_cstring16, &is_u16_ptr, x, y) {return true}
	if sig_compare_TypeCheckSig(
		&is_cstring16,
		&is_u16_multi_ptr,
		x,
		y,
	) {return true}
	if sig_compare_TypeCheckSig(&is_uintptr, &is_rawptr, x, y) {return true}
	if sig_compare_TypeCheckSig(&is_proc, &is_pointer, x, y) {return true}
	if sig_compare_TypeCheckSig(
		&is_pointer,
		&is_multi_pointer,
		x,
		y,
	) {return true}
	if sig_compare_TypeCheckSig(&is_proc, &is_multi_pointer, x, y) {return true}
	if sig_compare_Type(&is_slice, x, y) {
		s1 := core_type(x)
		s2 := core_type(y)
		if signature_parameter_similar_enough(s1.Slice.elem, s2.Slice.elem) {
			return true
		}
	}
	x_base := base_type(x)
	y_base := base_type(y)
	if x_base == y_base {
		return true
	}
	end: {
		if x_base.kind == y_base.kind && x_base.kind == Type_Struct {
			xs := type_size_of(x_base)
			ys := type_size_of(y_base)
			xa := type_align_of(x_base)
			ya := type_align_of(y_base)
			if x_base.Struct.is_raw_union == y_base.Struct.is_raw_union &&
			   xs == ys &&
			   xa == ya {
				if xs > 16 {
					// @@ABI NOTE(bill): Just allow anything over 16-bytes to be allowed, because on all current ABIs
					// it will be passed by point
					// NOTE(bill): this must be changed when ABI changes
					return true
				}
				if x_base.Struct.is_raw_union {
					return true
				}
				if len(x_base.Struct.fields) == len(y_base.Struct.fields) {
					for i in 0 ..< len(x_base.Struct.fields) {
						a := x_base.Struct.fields[i]
						b := y_base.Struct.fields[i]
						similar := signature_parameter_similar_enough(a.type, b.type)
						if !similar {
							// NOTE(bill): If the fields are not similar enough, then stop.
							break end
						}
					}
				}
				// HACK NOTE(bill): Allow this for the time begin until it actually becomes a practical problem
				return true
			}
		}
	}
	return are_types_identical(x, y)
}

are_signatures_similar_enough :: proc(a_: ^Type, b_: ^Type) -> bool {
	assert(a_.kind == Type_Proc)
	assert(b_.kind == Type_Proc)
	a := &a_.Proc
	b := &b_.Proc
	if a.param_count != b.param_count {return false}
	if a.result_count != b.result_count {return false}
	if a.c_vararg != b.c_vararg {return false}
	if a.variadic != b.variadic {return false}
	if a.variadic && a.variadic_index != b.variadic_index {return false}
	for i in 0 ..< a.param_count {
		x := core_type(a.params.Tuple.variables[i].type)
		y := core_type(b.params.Tuple.variables[i].type)
		if x.kind == Type_BitSet && x.BitSet.underlying != nil {
			x = core_type(x.BitSet.underlying)
		}
		if y.kind == Type_BitSet && y.BitSet.underlying != nil {
			y = core_type(y.BitSet.underlying)
		}
		// Allow a `#c_vararg args: ..any` with `#c_vararg args: ..foo`.
		if a.variadic && i == a.variadic_index {
			assert(x.kind == Type_Slice)
			assert(y.kind == Type_Slice)
			x_elem := core_type(x.Slice.elem)
			y_elem := core_type(y.Slice.elem)
			if is_type_any(x_elem) || is_type_any(y_elem) {
				continue
			}
		}
		if !signature_parameter_similar_enough(x, y) {return false}
	}
	for i in 0 ..< a.result_count {
		x := core_type(a.results.Tuple.variables[i].type)
		y := core_type(b.results.Tuple.variables[i].type)
		if x.kind == Type_BitSet && x.BitSet.underlying != nil {
			x = core_type(x.BitSet.underlying)
		}
		if y.kind == Type_BitSet && y.BitSet.underlying != nil {
			y = core_type(y.BitSet.underlying)
		}
		if !signature_parameter_similar_enough(x, y) {return false}
	}
	return true
}

init_entity_foreign_library :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
) -> ^Entity {
	ident: ^Ast
	foreign_library: ^^Entity
	#partial switch e.kind {
	case Entity_Procedure:
		ident = e.Procedure.foreign_library_ident
		foreign_library = &e.Procedure.foreign_library
	case Entity_Variable:
		ident = e.Variable.foreign_library_ident
		foreign_library = &e.Variable.foreign_library
	case:
		return nil
	}
	if ident == nil {
		error(e.token, "foreign entities must declare which library they are from")
	} else if ident.kind != Ast_Ident {
		error(ident, "foreign library names must be an identifier")
	} else {
		name := ident.Ident.token.string
		found := scope_lookup(ctx.scope, ident.Ident.interned, ident.Ident.hash)
		if found != nil {
			found = resolve_alias_entity(ctx, found, nil)
		}
		if found == nil {
			if is_blank_ident(name) {
				// NOTE(bill): link against nothing
			} else {
				error(ident, "Undeclared name: %s", name)
			}
		} else if found.kind != Entity_LibraryName {
			error(ident, "'%s' cannot be used as a library name", name)
		} else {
			// TODO(bill): Extra stuff to do with library names?
			foreign_library^ = found
			sync.atomic_or(&found.flags, EntityFlag_Used)
			add_entity_use(ctx, ident, found)
			return found
		}
	}
	return nil
}

handle_link_name :: proc(
	ctx: ^CheckerContext,
	token: Token,
	link_name: string,
	link_prefix: string,
	link_suffix: string,
) -> string {
	link_name := link_name
	original_link_name := link_name
	if len(link_prefix) > 0 {
		if len(original_link_name) > 0 {
			error(token, "'link_name' and 'link_prefix' cannot be used together")
		} else {
			len_ := len(link_prefix) + len(token.string)
			name := make([]u8, len_ + 1, permanent_allocator())
			copy(name[:len(link_prefix)], link_prefix)
			copy(name[len(link_prefix):len_], token.string)
			name[len_] = 0
			link_name = string(name[:len_])
		}
	}
	if len(link_suffix) > 0 {
		if len(original_link_name) > 0 {
			error(token, "'link_name' and 'link_suffix' cannot be used together")
		} else {
			new_name := token.string
			if link_name != original_link_name {
				new_name = link_name
			}
			len_ := len(new_name) + len(link_suffix)
			name := make([]u8, len_ + 1, permanent_allocator())
			copy(name[:len(new_name)], new_name)
			copy(name[len(new_name):len_], link_suffix)
			name[len_] = 0
			link_name = string(name[:len_])
		}
	}
	return link_name
}

check_objc_methods :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	ac: ^AttributeContext,
) {
	if ac.objc_type == nil {
		return
	}
	t := ac.objc_type
	assert(t.kind == Type_Named) // NOTE(harold): This is already checked for at the attribute resolution stage.

	// Attempt to infer th objc_name automatically if the proc name contains
	// the type name objc_type's name, followed by an underscore, as a prefix.
	if len(ac.objc_name) == 0 {
		proc_name := e.token.string
		type_name := t.Named.name
		if len(proc_name) > len(type_name) + 1 &&
		   proc_name[len(type_name)] == '_' &&
		   type_name == proc_name[:len(type_name)] {
			ac.objc_name = proc_name[len(type_name) + 1:]
		} else {
			error(
				e.token,
				"@(objc_name) requires that @(objc_type) be set or inferred by prefixing the proc name with the type and underscore: MyObjcType_myProcName :: proc().",
			)
		}
	}
	tn := t.Named.type_name
	assert(tn.kind == Entity_TypeName)
	// NOTE: Any file of the type's package may add methods to it, but only at file scope.
	if tn.pkg != e.pkg ||
	   e.scope == nil ||
	   (sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg)) ==
		   0 {
		error(
			e.token,
			"@(objc_name) attribute may only be applied to procedures at file scope within the same package as the type",
		)
	} else {
		// Enable implementation by default if the class is an implementer too and
		// @objc_implement was not set to false explicitly in this proc.
		implement := tn.TypeName.objc_is_implementation
		if ac.objc_is_implementation && !tn.TypeName.objc_is_implementation {
			error(
				e.token,
				"Cannot apply @(objc_is_implement) to a procedure whose type does not also have @(objc_is_implement) set",
			)
		}
		if ac.objc_is_disabled_implement {
			implement = false
		}
		objc_selector := ac.objc_selector != "" ? ac.objc_selector : ac.objc_name
		if e.kind == Entity_Procedure {
			has_body := e.decl_info.proc_lit.ProcLit.body != nil
			e.Procedure.is_objc_impl_or_import = implement || !has_body
			e.Procedure.is_objc_class_method = ac.objc_is_class_method
			e.Procedure.objc_selector_name = objc_selector
			e.Procedure.objc_class = tn
			proc_ := &e.type.Proc
			first_param :=
				proc_.param_count > 0 ? proc_.params.Tuple.variables[0].type : t_untyped_nil
			if implement {
				if !has_body {
					error(
						e.token,
						"Procedures with @(objc_is_implement) must have a body",
					)
				} else if !tn.TypeName.objc_is_implementation {
					error(
						e.token,
						"@(objc_is_implement) attribute may only be applied to procedures whose class also have @(objc_is_implement) applied",
					)
				} else if !ac.objc_is_class_method &&
				   !(first_param.kind == Type_Pointer &&
						   internal_check_is_assignable_to(t, first_param.Pointer.elem)) {
					error(
						e.token,
						"Objective-C instance methods implementations require the first parameter to be a pointer to the class type set by @(objc_type)",
					)
				} else if proc_.calling_convention == ProcCC_Odin &&
				   tn.TypeName.objc_context_provider == nil {
					error(
						e.token,
						"Objective-C methods with Odin calling convention can only be used with classes that have @(objc_context_provider) set",
					)
				} else if ac.objc_is_class_method &&
				   proc_.calling_convention != ProcCC_CDecl {
					error(
						e.token,
						"Objective-C class methods (objc_is_class_method=true) that have @objc_is_implementation can only use \"c\" calling convention",
					)
				} else if proc_.result_count > 1 {
					error(
						e.token,
						"Objective-C method implementations may return at most 1 value",
					)
				} else {
					// Always export unconditionally
					// NOTE(harold): This means check_objc_methods() MUST be called before
					//               e->Procedure.is_export is set in check_proc_decl()!
					if ac.is_export {
						error(
							e.token,
							"Explicit export not allowed when @(objc_implement) is set. It set exported implicitly",
						)
					}
					if ac.link_name != "" {
						error(
							e.token,
							"Explicit linkage not allowed when @(objc_implement) is set. It set to \"strong\" implicitly",
						)
					}
					ac.is_export = true
					ac.linkage = "strong"
					method := ObjcMethodData{ac^, e}
					method.ac.objc_selector = objc_selector
					info := ctx.info
					mutex_lock(&info.objc_method_mutex)
					defer mutex_unlock(&info.objc_method_mutex)
					method_list := map_get(&info.objc_method_implementations, t)
					if method_list != nil {
						append(method_list, method)
					} else {
						list := make([dynamic]ObjcMethodData, 1, 8, permanent_allocator())
						list[0] = method
						map_set(&info.objc_method_implementations, t, list)
					}
				}
			} else if !has_body {
				if ac.objc_selector == "" {
					error(
						e.token,
						"The @(objc_selector) attribute is required for imported Objective-C methods",
					)
					return
				} else if proc_.calling_convention != ProcCC_CDecl {
					error(
						e.token,
						"Imported Objective-C methods must use the \"c\" calling convention",
					)
					return
				} else if tn.TypeName.objc_context_provider != nil {
					error(
						e.token,
						"Imported Objective-C class '%s' must not declare context providers.",
						tn.type.Named.name,
					)
					return
				} else if tn.TypeName.objc_is_implementation {
					error(
						e.token,
						"Imported Objective-C methods used in a class with @(objc_implement) is not allowed.",
					)
					return
				} else if !ac.objc_is_class_method &&
				   !(first_param.kind == Type_Pointer &&
						   internal_check_is_assignable_to(t, first_param.Pointer.elem)) {
					error(
						e.token,
						"Objective-C instance methods require the first parameter to be a pointer to the class type set by @(objc_type)",
					)
					return
				}
			} else if ac.objc_selector != "" {
				error(
					e.token,
					"@(objc_selector) may only be applied to procedures that are Objective-C method implementations or are imported.",
				)
				return
			}
		} else {
			assert(e.kind == Entity_ProcGroup)
			if tn.TypeName.objc_is_implementation {
				error(
					e.token,
					"Objective-C procedure groups cannot use the @(objc_implement) attribute.",
				)
				return
			}
		}
		mutex_lock(&global_type_name_objc_metadata_mutex)
		defer mutex_unlock(&global_type_name_objc_metadata_mutex)
		if tn.TypeName.objc_metadata == nil {
			tn.TypeName.objc_metadata = create_type_name_obj_c_metadata()
		}
		md := tn.TypeName.objc_metadata
		mutex_lock(md.mutex)
		defer mutex_unlock(md.mutex)
		if !ac.objc_is_class_method {
			ok := true
			for entry in md.value_entries {
				if string_interner_load(entry.interned) == ac.objc_name {
					error(
						e.token,
						"Previous declaration of @(objc_name=\"%s\")",
						ac.objc_name,
					)
					ok = false
					break
				}
			}
			if ok {
				append(
					&md.value_entries,
					TypeNameObjCMetadataEntry{string_interner_insert(ac.objc_name), e},
				)
			}
		} else {
			ok := true
			for entry in md.type_entries {
				if string_interner_load(entry.interned) == ac.objc_name {
					error(
						e.token,
						"Previous declaration of @(objc_name=\"%s\")",
						ac.objc_name,
					)
					ok = false
					break
				}
			}
			if ok {
				append(
					&md.type_entries,
					TypeNameObjCMetadataEntry{string_interner_insert(ac.objc_name), e},
				)
			}
		}
	}
}

check_target_feature_attributes :: proc(
	ac: ^AttributeContext,
	entity: ^Entity,
	type: ^Type,
) {
	assert(type.kind == Type_Proc)
	pt := &type.Proc
	if len(ac.require_target_feature) != 0 &&
	   len(ac.enable_target_feature) != 0 {
		error(
			entity.token,
			"A procedure cannot have both @(require_target_feature=\"...\") and @(enable_target_feature=\"...\")",
		)
	}
	if build_context.strict_target_features &&
	   len(ac.enable_target_feature) != 0 {
		ac.require_target_feature = ac.enable_target_feature
		ac.enable_target_feature = ac.enable_target_feature[:0]
	}
	if len(ac.require_target_feature) != 0 {
		pt.require_target_feature = ac.require_target_feature
		invalid: string
		if !check_target_feature_is_valid_globally(
			ac.require_target_feature,
			&invalid,
		) {
			error(
				entity.token,
				"Required target feature '%s' is not a valid target feature",
				invalid,
			)
		} else if !check_target_feature_is_enabled(
			ac.require_target_feature,
			nil,
		) {
			sync.atomic_or(&entity.flags, EntityFlag_Disabled)}
	} else if len(ac.enable_target_feature) != 0 {
		// NOTE: disallow wasm, features on that arch are always global to the module.
		if is_arch_wasm() {
			error(
				entity.token,
				"@(enable_target_feature=\"...\") is not allowed on wasm, features for wasm must be declared globally",
			)
		}
		pt.enable_target_feature = ac.enable_target_feature
		invalid: string
		if !check_target_feature_is_valid_globally(
			ac.enable_target_feature,
			&invalid,
		) {
			error(
				entity.token,
				"Procedure enabled target feature '%s' is not a valid target feature",
				invalid,
			)
		}
	}
}

add_link_name_use :: proc(
	info: ^CheckerInfo,
	name: string,
	e: ^Entity,
	d: ^DeclInfo,
	kind: LinkNameUseKind,
) {
	mutex_lock(&info.foreign_mutex)
	append(&info.link_names, LinkNameUse{name, e, d, kind})
	mutex_unlock(&info.foreign_mutex)
}

link_name_use_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := (^LinkNameUse)(a)
	y := (^LinkNameUse)(b)
	cmp: i32
	if raw_data(x.name) == raw_data(y.name) {
		cmp = i32(len(x.name) - len(y.name))
	} else if raw_data(x.name) == nil {
		cmp = -1
	} else if raw_data(y.name) == nil {
		cmp = 1
	} else {
		cmp = i32(
			mem.compare_ptrs(
				raw_data(x.name),
				raw_data(y.name),
				min(len(x.name), len(y.name)),
			),
		)
		if cmp == 0 {
			cmp = i32(len(x.name) - len(y.name))
		}
	}
	if cmp != 0 {
		return cmp
	}
	if x.kind != y.kind {
		// NOTE(sobex): sort Procedure before ForeignProcedure
		return i32(y.kind) < i32(x.kind) ? -1 : 1
	}
	if x.entity != y.entity {
		return entity_source_order_cmp(x.entity, y.entity)
	}
	return 0
}

check_link_name_uses :: proc(c: ^Checker) {
	uses := &c.info.link_names
	gb_sort(raw_data(uses^), len(uses^), size_of(LinkNameUse), link_name_use_cmp)
	first: ^LinkNameUse
	for i in 0 ..< len(uses^) {
		u := &uses[i]
		if i > 0 && uses[i - 1].name != u.name {
			first = nil
		} else if i > 0 && uses[i - 1].entity == u.entity {
			continue
		}
		name := u.name
		is_entry_name :=
			name == "main" ||
			(name == "wmain" && build_context.metrics.os == TargetOs_windows)
		if is_entry_name && u.kind != LinkNameUse_Variable {
			if u.kind == LinkNameUse_ForeignProcedure ||
			   u.entity.pkg.kind != Package_Runtime {
				error(
					u.decl.proc_lit,
					"The link name '%s' is reserved for internal use",
					name,
				)
			}
			continue
		}
		if first == nil {
			first = u
			continue
		}
		if build_context.workspace {
			// packages checked together may be of different programs, so a link name may be used by each
			continue
		}
		e := u.entity
		f := first.entity
		pos := f.token.pos
		this_type := base_type(e.type)
		other_type := base_type(f.type)
		#partial switch u.kind {
		case LinkNameUse_ForeignProcedure:
			if is_type_proc(this_type) && is_type_proc(other_type) {
				if !are_signatures_similar_enough(this_type, other_type) {
					error(
						u.decl.proc_lit,
						"Redeclaration of foreign procedure '%s' with different type signatures\n\tat %s",
						name,
						token_pos_to_string(pos),
					)
				}
			} else if !signature_parameter_similar_enough(this_type, other_type) {
				error(
					u.decl.proc_lit,
					"Foreign entity '%s' declared elsewhere with a different type\n\tat %s",
					name,
					token_pos_to_string(pos),
				)
			}
		case LinkNameUse_Procedure:
			// TODO(bill): Better error message?
			error(
				u.decl.proc_lit,
				"Non-unique linking name for procedure '%s'\n\tother at %s",
				name,
				token_pos_to_string(pos),
			)
		case LinkNameUse_Variable:
			if e.type == nil ||
			   f.type == nil ||
			   !signature_parameter_similar_enough(this_type, other_type) {
				error(
					e.token,
					"Foreign entity '%s' previously declared elsewhere with a different type\n\tat %s",
					name,
					token_pos_to_string(pos),
				)
			}
		}
	}
}

check_foreign_procedure :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	d: ^DeclInfo,
) {
	assert(e != nil)
	assert(e.kind == Entity_Procedure)
	add_link_name_use(
		ctx.info,
		e.Procedure.link_name,
		e,
		d,
		LinkNameUse_ForeignProcedure,
	)
}

is_valid_instrumentation_call :: proc(type: ^Type) -> bool {
	if type == nil || type.kind != Type_Proc {
		return false
	}
	if type.Proc.calling_convention != ProcCC_Contextless {
		return false
	}
	if type.Proc.result_count != 0 {
		return false
	}
	if type.Proc.param_count != 3 {
		return false
	}
	p0 := type.Proc.params.Tuple.variables[0].type
	p1 := type.Proc.params.Tuple.variables[1].type
	p3 := type.Proc.params.Tuple.variables[2].type
	return(
		is_type_rawptr(p0) &&
		is_type_rawptr(p1) &&
		are_types_identical(p3, t_source_code_location) \
	)
}

check_global_variable_decl :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	type_expr: ^Ast,
	init_expr: ^Ast,
) {
	assert(e.type == nil)
	assert(e.kind == Entity_Variable)
	if (sync.atomic_load(&e.flags) & EntityFlag_Visited) != 0 {
		e.type = t_invalid
		return
	}
	sync.atomic_or(&e.flags, EntityFlag_Visited)
	ac := make_attribute_context(e.Variable.link_prefix, e.Variable.link_suffix)
	ac.init_expr_list_count = init_expr != nil ? 1 : 0
	decl := decl_info_of_entity(e)
	assert(decl == ctx.decl)
	if decl != nil {
		var_decl_attribute_ := DeclAttributeProc(var_decl_attribute)
		check_decl_attributes(ctx, decl.attributes, &var_decl_attribute_, &ac)
	}
	if ac.require_declaration {
		sync.atomic_or(&e.flags, EntityFlag_Require)
		mpsc_enqueue(&ctx.info.required_global_variable_queue, e)
	}
	e.Variable.thread_local_model = ac.thread_local_model
	e.Variable.is_export = ac.is_export
	e.Variable.custom_align = ac.align
	sync.atomic_and(&e.flags, ~u64(EntityFlag_Static))
	if ac.is_static {
		error(
			e.token,
			"@(static) is not supported for global variables, nor required",
		)
	}
	if ac.rodata {
		e.Variable.is_rodata = true
	}
	ac.link_name = handle_link_name(
		ctx,
		e.token,
		ac.link_name,
		ac.link_prefix,
		ac.link_suffix,
	)
	if is_arch_wasm() && len(e.Variable.thread_local_model) != 0 {
		e.Variable.thread_local_model = e.Variable.thread_local_model[:0]
		// NOTE(bill): ignore this message for the time being
		// error(e->token, "@(thread_local) is not supported for this target platform");
	}
	if build_context.no_thread_local {
		e.Variable.thread_local_model = e.Variable.thread_local_model[:0]
	}
	context_name := "variable declaration"
	if type_expr != nil {
		e.type = check_type(ctx, type_expr)
	}
	if e.type != nil {
		if is_type_polymorphic(base_type(e.type)) {
			str := type_to_string(e.type)
			defer gb_string_free(str)
			error(
				e.token,
				"Invalid use of a polymorphic type '%s' in %s",
				strings.to_string(str),
				context_name,
			)
			e.type = t_invalid
		} else if is_type_empty_union(e.type) {
			str := type_to_string(e.type)
			defer gb_string_free(str)
			error(
				e.token,
				"An empty union '%s' cannot be instantiated in %s",
				strings.to_string(str),
				context_name,
			)
			e.type = t_invalid
		}
	}
	if e.Variable.is_foreign {
		if init_expr != nil {
			error(
				e.token,
				"A foreign variable declaration cannot have a default value",
			)
		}
		init_entity_foreign_library(ctx, e)
		if is_arch_wasm() && e.Variable.foreign_library != nil {
			error(
				e.token,
				"A foreign variable declaration can not be scoped to a module and must be declared in a 'foreign {' (without a library) block",
			)
		}
	}
	if len(ac.link_name) > 0 {
		e.Variable.link_name = ac.link_name
	}
	if len(ac.link_section) > 0 {
		e.Variable.link_section = ac.link_section
	}
	if e.Variable.is_foreign || e.Variable.is_export {
		name := e.token.string
		if len(e.Variable.link_name) > 0 {
			name = e.Variable.link_name
		}
		add_link_name_use(ctx.info, name, e, decl, LinkNameUse_Variable)
	}
	if len(e.Variable.link_name) > 0 {
		sync.atomic_or(&e.flags, EntityFlag_CustomLinkName)}
	if init_expr == nil {
		if type_expr == nil {
			e.type = t_invalid
		}
		return
	}
	o: Operand
	check_expr_with_type_hint(ctx, &o, init_expr, e.type)
	if check_vet_shadowing_assignment(ctx.checker, e, init_expr) {
		error(e.token, "Illegal declaration cycle of `%s`", e.token.string)
		o.mode = Addressing_Invalid
		o.type = t_invalid
		e.type = t_invalid
	}
	check_init_variable(ctx, e, &o, "variable declaration")
	if e.Variable.is_rodata && o.mode != Addressing_Constant {
		begin_error_block()
		defer end_error_block()
		error(
			o.expr,
			"Variables declared with @(rodata) must have constant initialization",
		)
		expr := unparen_expr(o.expr)
		if is_type_struct(e.type) && expr != nil && expr.kind == Ast_CompoundLit {
			fmt.assertf(
				expr.kind == Ast_CompoundLit,
				"expected '%s' got '%s'",
				ast_strings[Ast_CompoundLit],
				ast_strings[expr.kind],
			)
			cl := &expr.CompoundLit
			for elem_ in cl.elems {
				elem := elem_
				if elem.kind == Ast_FieldValue {
					elem = elem.FieldValue.value
				}
				elem = unparen_expr(elem)
				e := entity_of_node(elem)
				if elem.tav.mode != Addressing_Constant &&
				   e == nil &&
				   elem.kind != Ast_ProcLit {
					tok := ast_token(elem)
					pos := tok.pos
					s := type_to_string(type_of_expr(elem))
					error_line(
						"%s Element is not constant, which is required for @(rodata), of type %s\n",
						token_pos_to_string(pos),
						strings.to_string(s),
					)
					gb_string_free(s)
				}
			}
		}
	}
	check_rtti_type_disallowed(
		e.token,
		e.type,
		"A variable declaration is using a type, %s, which has been disallowed",
	)
}

check_proc_group_decl :: proc(
	ctx: ^CheckerContext,
	pg_entity: ^Entity,
	d: ^DeclInfo,
) {
	assert(pg_entity.kind == Entity_ProcGroup)
	pge := &pg_entity.ProcGroup
	proc_group_name := pg_entity.token.string
	fmt.assertf(
		d.init_expr.kind == Ast_ProcGroup,
		"expected '%s' got '%s'",
		ast_strings[Ast_ProcGroup],
		ast_strings[d.init_expr.kind],
	)
	pg := &d.init_expr.ProcGroup
	pge.entities = make([dynamic]^Entity, 0, len(pg.args), permanent_allocator())
	// NOTE(bill): This must be set here to prevent cycles in checking if someone
	// places the entity within itself
	pg_entity.type = t_invalid
	entity_set: PtrSet(^Entity)
	ptr_set_init(&entity_set, 2 * len(pg.args))
	for arg_ in pg.args {
		arg := arg_
		e: ^Entity
		o: Operand
		if arg.kind == Ast_BinaryExpr && arg.BinaryExpr.op.kind == Token_where {
			cond_expr := arg.BinaryExpr.right
			cond: Operand
			check_expr(ctx, &cond, cond_expr)
			if cond.mode != Addressing_Invalid {
				if cond.mode != Addressing_Constant ||
				   !is_type_boolean(cond.type) ||
				   cond.value.kind != ExactValue_Bool {
					error(
						arg,
						"Expected a constant binary expression for the 'where' clause",
					)
				} else if !cond.value.value_bool {
					continue
				}
			}
			arg = arg.BinaryExpr.left
		}
		prev_in_proc_group_decl := ctx.in_proc_group_decl
		ctx.in_proc_group_decl = true
		if arg.kind == Ast_Ident {
			e = check_ident(ctx, &o, arg, nil, nil, true)
		} else if arg.kind == Ast_SelectorExpr {
			e = check_selector(ctx, &o, arg, nil)
		}
		ctx.in_proc_group_decl = prev_in_proc_group_decl
		if e == nil {
			error(
				arg,
				"Expected a valid entity name in procedure group, got %s",
				ast_strings[arg.kind],
			)
			continue
		}
		if e.kind == Entity_Variable {
			if !is_type_proc(e.type) {
				s := type_to_string(e.type)
				defer gb_string_free(s)
				error(arg, "Expected a procedure, got %s", strings.to_string(s))
				continue
			}
		} else if e.kind != Entity_Procedure {
			error(arg, "Expected a procedure entity")
			continue
		}
		if ptr_set_update(&entity_set, e) {
			error(arg, "Previous use of `%s` in procedure group", e.token.string)
			continue
		}
		append(&pge.entities, e)
	}
	ptr_set_destroy(&entity_set)
	// NOTE(bill, 2026-10-01): an invalid overload is dropped from this group only, as others may be using that procedure
	invalid := make([]bool, len(pge.entities), temporary_allocator())
	defer delete(invalid)
	for j in 0 ..< len(pge.entities) {
		invalid[j] = false
	}
	for j in 0 ..< len(pge.entities) {
		p := pge.entities[j]
		if p.type == t_invalid || invalid[j] {
			// NOTE(bill): This invalid overload has already been handled
			continue
		}
		if (sync.atomic_load(&p.flags) & EntityFlag_Disabled) != 0 {
			continue
		}
		name := p.token.string
		for k := j + 1; k < len(pge.entities); k += 1 {
			q := pge.entities[k]
			assert(p != q)
			is_invalid := false
			different_results := false
			pos := q.token.pos
			if q.type == nil || q.type == t_invalid || invalid[k] {
				continue
			}
			if (sync.atomic_load(&q.flags) & EntityFlag_Disabled) != 0 {
				continue
			}
			kind := are_proc_types_overload_safe(p.type, q.type)
			both_have_where_clauses := false
			if p.decl_info != nil &&
			   q.decl_info != nil &&
			   p.decl_info.proc_lit != nil &&
			   q.decl_info.proc_lit != nil {
				assert(p.decl_info.proc_lit.kind == Ast_ProcLit)
				assert(q.decl_info.proc_lit.kind == Ast_ProcLit)
				pl := &p.decl_info.proc_lit.ProcLit
				ql := &q.decl_info.proc_lit.ProcLit
				// Allow collisions if the procedures both have 'where' clauses and are both polymorphic
				pw :=
					pl.where_token.kind != Token_Invalid &&
					is_type_polymorphic(p.type, true)
				qw :=
					ql.where_token.kind != Token_Invalid &&
					is_type_polymorphic(q.type, true)
				both_have_where_clauses = pw && qw
			}
			if !both_have_where_clauses {
				#partial switch kind {
				case ProcOverload_Identical:
					is_invalid = true
				// case ProcOverload_CallingConvention:
				// is_invalid = true;
				// break;
				case ProcOverload_ParamVariadic:
					is_invalid = true
				case ProcOverload_ResultCount, ProcOverload_ResultTypes:
					is_invalid = true
					different_results = true
				case ProcOverload_Polymorphic:
				case ProcOverload_ParamCount,
				     ProcOverload_ParamTypes,
				     ProcOverload_ParamConstant,
				     ProcOverload_TargetFeatures:
				// This is okay :)
				}
			}
			if is_invalid {
				// NOTE(bill): only now, as the error block is shared by every thread
				begin_error_block()
				defer end_error_block()
				if different_results {
					error(
						p.token,
						"Overloaded procedure '%s' has the same parameters but different results in the procedure group '%s'",
						name,
						proc_group_name,
					)
				} else {
					error(
						p.token,
						"Overloaded procedure '%s' has the same type as another procedure in the procedure group '%s'",
						name,
						proc_group_name,
					)
				}
				error_line("\tprevious procedure at %s\n", token_pos_to_string(pos))
				invalid[k] = true
			}
		}
	}
	valid_count := 0
	for j in 0 ..< len(pge.entities) {
		if !invalid[j] {
			pge.entities[valid_count] = pge.entities[j]
			valid_count += 1
		}
	}
	resize(&pge.entities, valid_count)
	ac: AttributeContext
	proc_group_attribute_ := DeclAttributeProc(proc_group_attribute)
	check_decl_attributes(ctx, d.attributes, &proc_group_attribute_, &ac)
	check_objc_methods(ctx, pg_entity, &ac)
}

check_asm_group_decl :: proc(
	ctx: ^CheckerContext,
	asm_entity: ^Entity,
	d: ^DeclInfo,
) {
	assert(asm_entity.kind == Entity_ProcGroup)
	pge := &asm_entity.ProcGroup
	proc_group_name := asm_entity.token.string
	fmt.assertf(
		d.init_expr.kind == Ast_AsmGroup,
		"expected '%s' got '%s'",
		ast_strings[Ast_AsmGroup],
		ast_strings[d.init_expr.kind],
	)
	pg := &d.init_expr.AsmGroup
	pge.entities = make([dynamic]^Entity, 0, len(pg.args), permanent_allocator())
	// NOTE(bill): This must be set here to prevent cycles in checking if someone
	// places the entity within itself
	asm_entity.type = t_invalid
	entity_set: PtrSet(^Entity)
	ptr_set_init(&entity_set, 2 * len(pg.args))
	for arg_ in pg.args {
		arg := arg_
		e: ^Entity
		o: Operand
		if arg.kind == Ast_BinaryExpr && arg.BinaryExpr.op.kind == Token_where {
			cond_expr := arg.BinaryExpr.right
			cond: Operand
			check_expr(ctx, &cond, cond_expr)
			if cond.mode != Addressing_Invalid {
				if cond.mode != Addressing_Constant ||
				   !is_type_boolean(cond.type) ||
				   cond.value.kind != ExactValue_Bool {
					error(
						arg,
						"Expected a constant binary expression for the 'where' clause",
					)
				} else if !cond.value.value_bool {
					continue
				}
			}
			arg = arg.BinaryExpr.left
		}
		prev_hint := ctx.asm_template_hint
		ctx.asm_template_hint = arg
		if arg.kind == Ast_Ident {
			e = check_ident(ctx, &o, arg, nil, nil, true)
		} else if arg.kind == Ast_SelectorExpr {
			e = check_selector(ctx, &o, arg, nil)
		}
		ctx.asm_template_hint = prev_hint
		if e == nil {
			error(
				arg,
				"Expected a valid entity name in asm template group, got %s",
				ast_strings[arg.kind],
			)
			continue
		}
		if e.kind != Entity_AsmTemplate {
			error(arg, "Expected an asm template")
			continue
		}
		if ptr_set_update(&entity_set, e) {
			error(arg, "Previous use of `%s` in asm template group", e.token.string)
			continue
		}
		append(&pge.entities, e)
	}
	ptr_set_destroy(&entity_set)
	for j in 0 ..< len(pge.entities) {
		p := pge.entities[j]
		if p.type == t_invalid {
			// NOTE(bill): This invalid overload has already been handled
			continue
		}
		if (sync.atomic_load(&p.flags) & EntityFlag_Disabled) != 0 {
			continue
		}
		name := p.token.string
		for k := j + 1; k < len(pge.entities); k += 1 {
			q := pge.entities[k]
			assert(p != q)
			is_invalid := false
			pos := q.token.pos
			if q.type == nil || q.type == t_invalid {
				continue
			}
			begin_error_block()
			defer end_error_block()
			if (sync.atomic_load(&q.flags) & EntityFlag_Disabled) != 0 {
				continue
			}
			kind := are_proc_types_overload_safe(p.type, q.type)
			both_have_where_clauses := false
			// NOTE(bill): asm template do not have `where` clauses
			if !both_have_where_clauses {
				#partial switch kind {
				case ProcOverload_Identical:
					error(
						p.token,
						"Overloaded asm template '%s' has the same type as another asm template in the asm template group '%s'",
						name,
						proc_group_name,
					)
					is_invalid = true
				// case ProcOverload_CallingConvention:
				// error(p->token, "Overloaded asm template '%.*s' has the same type as another asm template in the asm template group '%.*s'", LIT(name), LIT(proc_group_name));
				// is_invalid = true;
				// break;
				case ProcOverload_ParamVariadic:
					error(
						p.token,
						"Overloaded asm template '%s' has the same type as another asm template in the asm template group '%s'",
						name,
						proc_group_name,
					)
					is_invalid = true
				case ProcOverload_ResultCount, ProcOverload_ResultTypes:
					error(
						p.token,
						"Overloaded asm template '%s' has the same parameters but different results in the asm template group '%s'",
						name,
						proc_group_name,
					)
					is_invalid = true
				case ProcOverload_Polymorphic:
				case ProcOverload_ParamCount,
				     ProcOverload_ParamTypes,
				     ProcOverload_ParamConstant,
				     ProcOverload_TargetFeatures:
				// This is okay :)
				}
			}
			if is_invalid {
				error_line("\tprevious asm template at %s\n", token_pos_to_string(pos))
				q.type = t_invalid
			}
		}
	}
	ac: AttributeContext
	proc_group_attribute_ := DeclAttributeProc(proc_group_attribute)
	check_decl_attributes(ctx, d.attributes, &proc_group_attribute_, &ac)
	check_objc_methods(ctx, asm_entity, &ac)
}

check_entity_decl :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	d: ^DeclInfo,
	named_type: ^Type,
) {
	d := d
	if sync.atomic_load(&e.state) == EntityState_Resolved {
		return
	}
	trial_scope: GlobalWhenTrialEntityScope
	if global_when_trial != nil &&
	   !global_when_trial_begin_entity(e, &trial_scope) {
		return
	}
	defer global_when_trial_end_entity(&trial_scope)

	// NOTE(bill): checked by whichever thread claims it first; any other that needs it meanwhile waits for it
	owner, claimed := sync.atomic_compare_exchange_strong(
		&e.checking_thread,
		0,
		i32(current_thread_index()) + 1,
	)
	if !claimed {
		if thread_wait_for_owner(&e.checking_thread, owner, owner) {
			return
		}
		// NOTE: this thread is checking it already, or the thread checking it waits for this one
		error(e.token, "Illegal declaration cycle of `%s`", e.token.string)
		return
	}
	if sync.atomic_load(&e.state) == EntityState_Resolved {
		// NOTE: another thread finished it before this one claimed it
		sync.atomic_store(&e.checking_thread, 0)
		futex_broadcast(&e.checking_thread)
		return
	}
	is_lazy := (sync.atomic_load(&e.flags) & EntityFlag_Lazy) != 0
	timing_frame := global_entity_timing_begin(e)
	name := e.token.string
	end: {
		if e.type != nil || sync.atomic_load(&e.state) != EntityState_Unresolved {
			error(e.token, "Illegal declaration cycle of `%s`", name)
		} else {
			assert(sync.atomic_load(&e.state) == EntityState_Unresolved)
			if d == nil {
				d = decl_info_of_entity(e)
				if d == nil {
					// TODO(bill): Err here?
					e.type = t_invalid
					sync.atomic_store(&e.state, EntityState_Resolved)
					set_base_type(named_type, t_invalid)
					break end
				}
			}
			c := ctx^
			prev_instantiations := global_error_context.instantiations
			defer global_error_context.instantiations = prev_instantiations
			if (sync.atomic_load(&d.scope.flags) & ScopeFlag_File) != 0 {
				// NOTE(bill): a global is checked in a context of its own file, never in that of whatever needed it first,
				// which may be in another file or package, or a procedure body (nor is it part of its instantiation).
				// Only the cycle detection carries over.
				global_error_context.instantiations = {}
				type_path := c.type_path
				untyped := c.untyped
				offset := int(uintptr(&c.pkg) - uintptr(&c))
				mem.zero(&c.pkg, size_of(CheckerContext) - offset)
				add_curr_ast_file(&c, d.scope.file)
				c.type_path = type_path
				c.untyped = untyped
			}
			c.scope = d.scope
			c.decl = d
			c.type_level = 0
			c.curr_proc_calling_convention = ProcCC_Contextless
			// NOTE: a file scope's is set from its own file and shared by every thread, see `create_scope_from_file`
			set_context := (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) == 0
			prev_flags := sync.atomic_load(&c.scope.flags)
			defer if set_context {
				sync.atomic_store(&c.scope.flags, prev_flags)
			}
			if set_context {
				if (check_feature_flags(ctx, d.decl_node) &
					   OptInFeatureFlag_GlobalContext) !=
				   0 {
					sync.atomic_or(&c.scope.flags, ScopeFlag_ContextDefined)} else {
					sync.atomic_and(&c.scope.flags, ~u32(ScopeFlag_ContextDefined))}
			}
			global_group_check_edge(ctx, e)
			sync.atomic_store(&e.parent_proc_decl, c.curr_proc_decl)
			sync.atomic_store(&e.state, EntityState_InProgress)
			track_cycle_path := false
			#partial switch e.kind {
			case Entity_Variable, Entity_Constant, Entity_TypeName:
				track_cycle_path = true
			}
			if track_cycle_path {
				check_type_path_push(&c, e)
			}
			defer if track_cycle_path {
				check_type_path_pop(&c)
			}
			#partial switch e.kind {
			case Entity_Variable:
				check_global_variable_decl(&c, e, d.type_expr, d.init_expr)
			case Entity_Constant:
				check_const_decl(&c, e, d.type_expr, d.init_expr, named_type)
			case Entity_TypeName:
				check_type_decl(&c, e, d.init_expr, named_type)
			case Entity_Procedure:
				check_proc_decl(&c, e, d)
			case Entity_ProcGroup:
				if e.ProcGroup.is_asm_group {
					check_asm_group_decl(&c, e, d)
				} else {
					check_proc_group_decl(&c, e, d)
				}
			case Entity_AsmTemplate:
				check_asm_template_from_entity(&c, e, d)
			}
			sync.atomic_store(&e.state, EntityState_Resolved)
			add_deps_from_child_to_parent(d)
		}
	}
	global_entity_timing_end(timing_frame, e)
	// NOTE(bill): Add it to the list of checked entities
	if is_lazy {
		mutex_lock(&ctx.info.lazy_mutex)
		append(&ctx.info.entities, e)
		mutex_unlock(&ctx.info.lazy_mutex)
	}
	sync.atomic_store(&e.checking_thread, 0)
	futex_broadcast(&e.checking_thread)
}

// An entity in progress on another thread is waited for, unless that thread waits for this one
wait_for_entity :: proc(e: ^Entity) {
	owner := sync.atomic_load(&e.checking_thread)
	if owner != 0 {
		thread_wait_for_owner(&e.checking_thread, owner, owner)
	}
}

check_proc_body :: proc(
	ctx_: ^CheckerContext,
	token: Token,
	decl: ^DeclInfo,
	type: ^Type,
	body: ^Ast,
) -> bool {
	if body == nil {
		return false
	}
	assert(body.kind == Ast_BlockStmt)
	proc_name: string
	if token.kind == Token_Ident {
		proc_name = token.string
	} else {
		// TODO(bill): Better name
		proc_name = "(anonymous-procedure)"
	}
	new_ctx := ctx_^
	ctx := &new_ctx
	assert(type.kind == Type_Proc)
	ctx.scope = decl.scope
	ctx.decl = decl
	ctx.proc_name = proc_name
	ctx.curr_proc_decl = decl
	ctx.curr_proc_sig = type
	ctx.curr_proc_calling_convention = type.Proc.calling_convention
	if decl.parent != nil &&
	   sync.atomic_load(&decl.entity) != nil &&
	   sync.atomic_load(&decl.parent.entity) != nil {
		sync.atomic_store(
			&sync.atomic_load(&decl.entity).parent_proc_decl,
			decl.parent,
		)
	}
	if ctx.pkg.name != "runtime" {
		#partial switch type.Proc.calling_convention {
		case ProcCC_None:
			error(
				body,
				"Procedures with the calling convention \"none\" are not allowed a body",
			)
		}
	}
	fmt.assertf(
		body.kind == Ast_BlockStmt,
		"expected '%s' got '%s'",
		ast_strings[Ast_BlockStmt],
		ast_strings[body.kind],
	)
	bs := &body.BlockStmt
	using_entities := make([dynamic]ProcUsingVar, 0, temporary_allocator())
	defer delete(using_entities)
	{
		if type.Proc.param_count > 0 {
			params := &type.Proc.params.Tuple
			for e in params.variables {
				if e.kind != Entity_Variable {
					continue
				}
				if is_type_polymorphic(e.type) &&
				   is_type_polymorphic_record_unspecialized(e.type) {
					s := type_to_string(e.type)
					msg: cstring = "Unspecialized polymorphic types are not allowed in procedure parameters, got %s"
					if e.Variable.type_expr != nil {
						error(e.Variable.type_expr, msg, strings.to_string(s))
					} else {
						error(e.token, msg, strings.to_string(s))
					}
					gb_string_free(s)
				}
				if (sync.atomic_load(&e.flags) & EntityFlag_Using) == 0 {
					continue
				}
				if is_blank_ident(e.token) {
					error(
						e.token,
						"'using' a procedure parameter requires a non blank identifier",
					)
					break
				}
				is_value :=
					(sync.atomic_load(&e.flags) & EntityFlag_Value) != 0 &&
					!is_type_pointer(e.type) &&
					!is_type_soa_pointer(e.type)
				name := e.token.string
				_ = name
				t := base_type(type_deref(e.type))
				if t.kind == Type_Struct {
					scope := t.Struct.scope
					assert(scope != nil)
					rw_mutex_lock(&scope.mutex)
					it := scope_map_begin(&scope.elements)
					end := scope_map_end(&scope.elements)
					for !ScopeMapIterator_operator_equal(&it, end) {
						entry := ScopeMapIterator_operator_cast(&it)
						f := entry[0].value
						if f.kind == Entity_Variable {
							uvar := alloc_entity_using_variable(e, f.token, f.type, nil)
							if is_value {
								sync.atomic_or(&uvar.flags, EntityFlag_Value)}
							puv := ProcUsingVar{e, uvar}
							append(&using_entities, puv)
						}
						ScopeMapIterator_operator_increment(&it)
					}
					rw_mutex_unlock(&scope.mutex)
				} else {
					error(
						e.token,
						"'using' can only be applied to variables of type struct",
					)
					break
				}
			}
		}
	}
	rw_mutex_lock(&ctx.scope.mutex)
	for entry in using_entities {
		e := entry.e
		uvar := entry.uvar
		prev := scope_insert_no_mutex(ctx.scope, uvar)
		if prev != nil {
			begin_error_block()
			defer end_error_block()
			error(
				e.token,
				"Namespace collision while 'using' procedure argument '%s' of: %s",
				e.token.string,
				prev.token.string,
			)
			error_line("%s != %s\n", uvar.token.string, prev.token.string)
			break
		}
	}
	rw_mutex_unlock(&ctx.scope.mutex)
	where_clause_ok := evaluate_where_clauses(
		ctx,
		nil,
		decl.scope,
		&decl.proc_lit.ProcLit.where_clauses,
		!sync.atomic_load_explicit(&decl.where_clauses_evaluated, .Relaxed),
	)
	if !where_clause_ok {
		// NOTE(bill, 2019-08-31): Don't check the body as the where clauses failed
		return false
	}
	ctx.asm_templates_to_check = &decl.proc_.asm_templates_to_check
	check_open_scope(ctx, body)
	{
		ctx.scope.decl_info = decl
		for entry in using_entities {
			uvar := entry.uvar
			prev := scope_insert(ctx.scope, uvar)
			_ = prev
			// NOTE(bill): Don't err here
		}
		assert(
			sync.atomic_load(&decl.proc_.proc_checked_state) !=
			ProcCheckedState_Checked,
		)
		if sync.atomic_load_explicit(&decl.proc_.defer_use_checked, .Relaxed) {
			assert(is_type_polymorphic(type, true))
			error(
				token,
				"Defer Use Checked: %s",
				sync.atomic_load(&decl.entity).token.string,
			)
			assert(
				sync.atomic_load_explicit(&decl.proc_.defer_use_checked, .Relaxed) ==
				false,
			)
		}
		check_stmt_list(ctx, bs.stmts, Stmt_CheckScopeDecls)
		sync.atomic_store_explicit(&decl.proc_.defer_use_checked, true, .Relaxed)
		for stmt in bs.stmts {
			if stmt.kind == Ast_ValueDecl {
				fmt.assertf(
					stmt.kind == Ast_ValueDecl,
					"expected '%s' got '%s'",
					ast_strings[Ast_ValueDecl],
					ast_strings[stmt.kind],
				)
				vd := &stmt.ValueDecl
				for name in vd.names {
					if !is_blank_ident(name) {
						if name.kind == Ast_Ident {
							assert(sync.atomic_load(&name.Ident.entity) != nil)
						}
					}
				}
			}
		}
		if type.Proc.result_count > 0 {
			if !check_is_terminating(body, "") {
				if token.kind == Token_Ident {
					error(
						bs.close,
						"Missing return statement at the end of the procedure '%s'",
						token.string,
					)
				} else {
					// NOTE(bill): Anonymous procedure (lambda)
					error(
						bs.close,
						"Missing return statement at the end of the procedure",
					)
				}
			}
		} else if type.Proc.diverging {
			if !check_is_terminating(body, "") {
				if token.kind == Token_Ident {
					error(
						bs.close,
						"Missing diverging call at the end of the procedure '%s'",
						token.string,
					)
				} else {
					// NOTE(bill): Anonymous procedure (lambda)
					error(bs.close, "Missing diverging call at the end of the procedure")
				}
			}
		}
	}
	check_close_scope(ctx)
	// NOTE(bill): with every name in the body now known, see `check_asm_template_body_later`
	ctx.asm_templates_to_check = nil
	for e in decl.proc_.asm_templates_to_check {
		check_asm_template_body_from_entity(ctx, e)
	}
	clear(&decl.proc_.asm_templates_to_check)
	check_scope_usage(ctx.checker, ctx.scope, check_vet_flags(body))
	add_deps_from_child_to_parent(decl)
	for vr in decl.proc_.variadic_reuses {
		assert(vr.slice_type.kind == Type_Slice)
		elem := vr.slice_type.Slice.elem
		size := type_size_of(elem)
		align := type_align_of(elem)
		decl.proc_.variadic_reuse_max_bytes = max(
			decl.proc_.variadic_reuse_max_bytes,
			size * vr.max_count,
		)
		decl.proc_.variadic_reuse_max_align = max(
			decl.proc_.variadic_reuse_max_align,
			align,
		)
	}
	return true
}
