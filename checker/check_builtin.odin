package checker

import "base:runtime"
import "core:fmt"
import "core:hash"
import "core:math"
import "core:math/bits"
import odin_tokenizer "../vendored/odin/tokenizer"
import "core:slice"
import "core:strings"
import "core:sync"
builtin_type_is_procs: [BuiltinProc__type_simple_boolean_end -
BuiltinProc__type_simple_boolean_begin]BuiltinTypeIsProc = {
	nil, // BuiltinProc__type_simple_boolean_begin
	is_type_boolean,
	is_type_bit_field,
	is_type_integer,
	is_type_rune,
	is_type_float,
	is_type_complex,
	is_type_quaternion,
	is_type_string,
	is_type_string16,
	is_type_cstring,
	is_type_cstring16,
	is_type_typeid,
	is_type_any,
	is_type_endian_platform,
	is_type_endian_little,
	is_type_endian_big,
	is_type_unsigned,
	is_type_numeric,
	is_type_ordered,
	is_type_ordered_numeric,
	is_type_indexable,
	is_type_sliceable,
	is_type_comparable,
	is_type_simple_compare, // easily compared using memcmp
	is_type_nearly_simple_compare, // easily compared using memcmp (including floats)
	is_type_dereferenceable,
	is_type_valid_for_keys,
	is_type_valid_for_matrix_elems,
	is_type_named,
	is_type_pointer,
	is_type_multi_pointer,
	is_type_array,
	is_type_enumerated_array,
	is_type_slice,
	is_type_dynamic_array,
	is_type_map,
	is_type_struct,
	is_type_union,
	is_type_enum,
	is_type_proc,
	is_type_bit_set,
	is_type_simd_vector,
	is_type_matrix,
	is_type_raw_union,
	is_type_fixed_capacity_dynamic_array,
	is_type_internally_pointer_like,
	is_type_polymorphic_record_specialized,
	is_type_polymorphic_record_unspecialized,
	type_has_nil,
}

enum_constant_entity_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	ea := (cast(^^Entity)a)^
	eb := (cast(^^Entity)b)^
	assert(ea.kind == Entity_Constant && eb.kind == Entity_Constant)
	assert(
		ea.Constant.value.kind == ExactValue_Integer &&
		eb.Constant.value.kind == ExactValue_Integer,
	)
	return i32(
		big_int_cmp(
			&ea.Constant.value.value_integer,
			&eb.Constant.value.value_integer,
		),
	)
}

check_or_else_right_type :: proc(
	c: ^CheckerContext,
	expr: ^Ast,
	name: string,
	right_type: ^Type,
) {
	if right_type == nil {
		return
	}
	if !is_type_boolean(right_type) && !type_has_nil(right_type) {
		str := type_to_string(right_type)
		error(
			expr,
			"'%s' expects an \"optional ok\" like value, or an n-valued expression where the last value is either a boolean or can be compared against 'nil', got %s",
			name,
			strings.to_string(str),
		)
		gb_string_free(str)
	}
}

check_or_else_split_types :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	name: string,
	left_type_: ^^Type,
	right_type_: ^^Type,
) {
	left_type: ^Type
	right_type: ^Type
	if x.type.kind == Type_Tuple {
		vars := x.type.Tuple.variables
		lhs := vars[:len(vars) - 1]
		rhs := vars[len(vars) - 1]
		if len(lhs) == 1 {
			left_type = lhs[0].type
		} else if len(lhs) != 0 {
			left_type = alloc_type_tuple()
			left_type.Tuple.variables = lhs
		}

		right_type = rhs.type
	} else {
		check_promote_optional_ok(c, x, &left_type, &right_type)
	}

	if left_type_ != nil {left_type_^ = left_type}
	if right_type_ != nil {right_type_^ = right_type}

	check_or_else_right_type(c, x.expr, name, right_type)
}

check_or_else_expr_no_value_error :: proc(
	c: ^CheckerContext,
	name: string,
	x: Operand,
	type_hint: ^Type,
) {
	begin_error_block()
	defer end_error_block()
	t := type_to_string(x.type)
	error(
		x.expr,
		"'%s' does not return a value, value is of type %s",
		name,
		strings.to_string(t),
	)
	if is_type_union(type_deref(x.type)) {
		bsrc := base_type(type_deref(x.type))
		th: gbString
		if type_hint != nil {
			assert(bsrc.kind == Type_Union)
			for vt in bsrc.Union.variants {
				if are_types_identical(vt, type_hint) {
					th = type_to_string(type_hint)
					break
				}
			}
		}
		expr_str := expr_to_string(x.expr)
		if raw_data(th.buf) != nil {
			error_line(
				"\tSuggestion: was a type assertion such as %s.(%s) or %s.? wanted?\n",
				strings.to_string(expr_str),
				strings.to_string(th),
				strings.to_string(expr_str),
			)
		} else {
			error_line(
				"\tSuggestion: was a type assertion such as %s.(T) or %s.? wanted?\n",
				strings.to_string(expr_str),
				strings.to_string(expr_str),
			)
		}
		gb_string_free(th)
		gb_string_free(expr_str)
	}
	gb_string_free(t)
}

check_or_return_split_types :: proc(
	c: ^CheckerContext,
	x: ^Operand,
	name: string,
	left_type_: ^^Type,
	right_type_: ^^Type,
) {
	left_type: ^Type
	right_type: ^Type
	if x.type.kind == Type_Tuple {
		vars := x.type.Tuple.variables
		lhs := vars[:len(vars) - 1]
		rhs := vars[len(vars) - 1]
		if len(lhs) == 1 {
			left_type = lhs[0].type
		} else if len(lhs) != 0 {
			left_type = alloc_type_tuple()
			left_type.Tuple.variables = lhs
		}

		right_type = rhs.type
	} else {
		check_promote_optional_ok(c, x, &left_type, &right_type)
	}

	if left_type_ != nil {left_type_^ = left_type}
	if right_type_ != nil {right_type_^ = right_type}

	check_or_else_right_type(c, x.expr, name, right_type)
}

does_require_msgSend_stret :: proc(return_type: ^Type) -> bool {
	if return_type == nil {
		return false
	}

	if build_context.metrics.os != TargetOs_darwin {
		return false
	}

	if build_context.metrics.arch == TargetArch_i386 ||
	   build_context.metrics.arch == TargetArch_amd64 {
		struct_limit := type_size_of(t_uintptr) << 1
		return type_size_of(return_type) > struct_limit
	}
	if build_context.metrics.arch == TargetArch_arm64 {
		return false
	}

	// No objc here so this doesn't matter, right?
	if build_context.metrics.arch == TargetArch_riscv64 {
		return false
	}

	// if (build_context.metrics.arch == TargetArch_arm32) {
	// 	i64 struct_limit = type_size_of(t_uintptr);
	// 	// NOTE(bill): This is technically wrong
	// 	return is_type_struct(return_type) && !is_type_raw_union(return_type) && type_size_of(return_type) > struct_limit;
	// }
	panic("unsupported architecture")
}

get_objc_proc_kind :: proc(return_type: ^Type) -> ObjcMsgKind {
	if return_type == nil {
		return ObjcMsg_normal
	}

	if build_context.metrics.arch == TargetArch_i386 ||
	   build_context.metrics.arch == TargetArch_amd64 {
		if is_type_float(return_type) {
			return ObjcMsg_fpret
		}
		if build_context.metrics.arch == TargetArch_amd64 {
			if is_type_complex(return_type) {
				// URL: https://github.com/opensource-apple/objc4/blob/cd5e62a5597ea7a31dccef089317abb3a661c154/runtime/message.h#L143-L159
				return ObjcMsg_fpret
			}
		}
	}
	if build_context.metrics.arch != TargetArch_arm64 {
		if does_require_msgSend_stret(return_type) {
			return ObjcMsg_stret
		}
	}
	return ObjcMsg_normal
}

add_objc_proc_type :: proc(
	c: ^CheckerContext,
	call: ^Ast,
	return_type: ^Type,
	param_types: []^Type,
) {
	kind := get_objc_proc_kind(return_type)

	scope := create_scope(c.info, nil)

	// NOTE(bill, 2022-02-08): the backend's ABI handling should handle this correctly, I hope
	params := alloc_type_tuple()
	{
		variables := make(
			[dynamic]^Entity,
			0,
			len(param_types),
			permanent_allocator(),
		)

		for type in param_types {
			param := alloc_entity_param(scope, blank_token, type, false, true)
			append(&variables, param)
		}
		params.Tuple.variables = variables[:]
	}

	results := alloc_type_tuple()
	if return_type != nil {
		variables := permanent_slice_make(^Entity, 1)
		results.Tuple.variables = variables
		param := alloc_entity_param(scope, blank_token, return_type, false, true)
		results.Tuple.variables[0] = param
	}

	data: ObjcMsgData
	data.kind = kind
	data.proc_type = alloc_type_proc(
		scope,
		params,
		len(param_types),
		results,
		len(results.Tuple.variables),
		false,
		ProcCC_CDecl,
	)

	sync.mutex_lock(&c.info.objc_objc_msgSend_mutex)
	map_set(&c.info.objc_msgSend_types, call, data)
	sync.mutex_unlock(&c.info.objc_objc_msgSend_mutex)

	// the Objective-C setup looks up the receiver's class and the selector of every message
	try_to_add_package_dependency(c, "runtime", "objc_lookUpClass")
	try_to_add_package_dependency(c, "runtime", "sel_registerName")
	try_to_add_package_dependency(c, "runtime", "objc_msgSend")
	try_to_add_package_dependency(c, "runtime", "objc_msgSend_fpret")
	try_to_add_package_dependency(c, "runtime", "objc_msgSend_fp2ret")
	try_to_add_package_dependency(c, "runtime", "objc_msgSend_stret")

	args := call.CallExpr.args
	if len(args) > 0 &&
	   args[0].kind == Ast_CallExpr &&
	   args[0].CallExpr.objc_super_target != nil {
		try_to_add_package_dependency(c, "runtime", "objc_msgSendSuper2")
		try_to_add_package_dependency(c, "runtime", "objc_msgSendSuper2_stret")
	}
}

is_constant_string :: proc(
	c: ^CheckerContext,
	builtin_name: string,
	expr: ^Ast,
	name_: ^string,
) -> bool {
	op: Operand
	check_expr(c, &op, expr)
	if op.mode == Addressing_Constant && op.value.kind == ExactValue_String {
		if name_ != nil {name_^ = op.value.value_string}
		return true
	}
	e := expr_to_string(op.expr)
	t := type_to_string(op.type)
	error(
		op.expr,
		"'%s' expected a constant string value, got %s of type %s",
		builtin_name,
		strings.to_string(e),
		strings.to_string(t),
	)
	gb_string_free(t)
	gb_string_free(e)
	return false
}

check_builtin_objc_procedure :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	id: i32,
	type_hint: ^Type,
) -> bool {
	builtin_name := builtin_procs[id].name

	if build_context.metrics.os != TargetOs_darwin {
		// allow on doc generation (e.g. Metal stuff)
		if build_context.command_kind != Command_doc &&
		   build_context.command_kind != Command_check {
			error(call, "'%s' only works on darwin", builtin_name)
		}
	}

	if call.kind != Ast_CallExpr {
		fmt.assertf(
			call.kind == Ast_CallExpr,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}
	ce := &call.CallExpr
	#partial switch BuiltinProcId(id) {
	case:
		fmt.panicf("Implement objective built-in procedure: %s", builtin_name)

	case BuiltinProc_objc_send:
		return_type: ^Type

		rt: Operand
		check_expr_or_type(c, &rt, ce.args[0], nil)
		if rt.mode == Addressing_Type {
			return_type = rt.type
		} else if is_operand_nil(rt) {
			return_type = nil
		} else {
			e := expr_to_string(rt.expr)
			error(
				rt.expr,
				"'%s' expected a type or nil to define the return type of the Objective-C call, got %s",
				builtin_name,
				strings.to_string(e),
			)
			gb_string_free(e)
			return false
		}

		operand.type = return_type
		operand.mode = return_type != nil ? Addressing_Value : Addressing_NoValue

		class_name: string
		sel_name: string

		sel_type := t_objc_SEL
		self: Operand
		check_expr_or_type(c, &self, ce.args[1], nil)
		if self.mode == Addressing_Type {
			if !is_type_objc_object(self.type) {
				t := type_to_string(self.type)
				error(
					self.expr,
					"'%s' expected a type or value derived from intrinsics.objc_object, got type %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}
			if !has_type_got_objc_class_attribute(self.type) {
				t := type_to_string(self.type)
				error(
					self.expr,
					"'%s' expected a named type with the attribute @(obj_class=<string>) , got type %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}

			sel_type = t_objc_Class
		} else if !is_operand_value(self) ||
		   !check_is_assignable_to(c, &self, t_objc_id) {
			e := expr_to_string(self.expr)
			t := type_to_string(self.type)
			error(
				self.expr,
				"'%s' expected a type or value derived from intrinsics.objc_object, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		} else if !is_type_pointer(self.type) {
			e := expr_to_string(self.expr)
			t := type_to_string(self.type)
			error(
				self.expr,
				"'%s' expected a pointer of a value derived from intrinsics.objc_object, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		} else {
			type := type_deref(self.type)
			if !(type.kind == Type_Named &&
				   type.Named.type_name != nil &&
				   type.Named.type_name.TypeName.objc_class_name != "") {
				t := type_to_string(type)
				error(
					self.expr,
					"'%s' expected a named type with the attribute @(obj_class=<string>) , got type %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}
		}

		if !is_constant_string(c, builtin_name, ce.args[2], &sel_name) {
			return false
		}

		arg_offset := 1
		param_types := permanent_slice_make(^Type, len(ce.args) - arg_offset)
		param_types[0] = t_objc_id
		param_types[1] = sel_type

		for i := 2 + arg_offset; i < len(ce.args); i += 1 {
			x: Operand
			check_expr(c, &x, ce.args[i])
			if is_type_untyped(x.type) {
				e := expr_to_string(x.expr)
				t := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expects typed parameters, got %s of type %s",
					builtin_name,
					strings.to_string(e),
					strings.to_string(t),
				)
				gb_string_free(t)
				gb_string_free(e)
			}
			param_types[i - arg_offset] = x.type
		}

		add_objc_proc_type(c, call, return_type, param_types)

		return true

	case BuiltinProc_objc_find_selector,
	     BuiltinProc_objc_find_class,
	     BuiltinProc_objc_register_selector,
	     BuiltinProc_objc_register_class:
		sel_name: string
		if !is_constant_string(c, builtin_name, ce.args[0], &sel_name) {
			return false
		}

		#partial switch BuiltinProcId(id) {
		case BuiltinProc_objc_find_selector, BuiltinProc_objc_register_selector:
			operand.type = t_objc_SEL
		case BuiltinProc_objc_find_class, BuiltinProc_objc_register_class:
			operand.type = t_objc_Class

		}
		operand.mode = Addressing_Value

		try_to_add_package_dependency(c, "runtime", "objc_lookUpClass")
		try_to_add_package_dependency(c, "runtime", "sel_registerName")
		try_to_add_package_dependency(c, "runtime", "objc_allocateClassPair")
		return true

	case BuiltinProc_objc_ivar_get:
		self_type: ^Type

		self: Operand
		check_expr_or_type(c, &self, ce.args[0], nil)

		if !is_operand_value(self) ||
		   !check_is_assignable_to(c, &self, t_objc_id) {
			e := expr_to_string(self.expr)
			t := type_to_string(self.type)
			error(
				self.expr,
				"'%s' expected a type or value derived from intrinsics.objc_object, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		} else if !is_type_pointer(self.type) {
			e := expr_to_string(self.expr)
			t := type_to_string(self.type)
			error(
				self.expr,
				"'%s' expected a pointer of a value derived from intrinsics.objc_object, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		self_type = type_deref(self.type)

		if !(self_type.kind == Type_Named &&
			   self_type.Named.type_name != nil &&
			   self_type.Named.type_name.TypeName.objc_class_name != "") {
			t := type_to_string(self_type)
			error(
				self.expr,
				"'%s' expected a named type with the attribute @(objc_class=<string>) , got type %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		ivar_type := self_type.Named.type_name.TypeName.objc_ivar
		if ivar_type == nil {
			t := type_to_string(self_type)
			error(
				self.expr,
				"'%s' requires that type %s have the attribute @(objc_ivar=<ivar_type_name>).",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		if type_hint != nil &&
		   type_hint.kind == Type_Pointer &&
		   type_hint.Pointer.elem == ivar_type {
			operand.type = type_hint
		} else {
			operand.type = alloc_type_pointer(ivar_type)
		}

		operand.mode = Addressing_Value
		return true

	case BuiltinProc_objc_block:
		// NOTE(harold): The last argument specified in the call is the handler proc,
		//               any other arguments before it are capture by-copy arguments.
		param_operands := permanent_slice_make(Operand, len(ce.args))

		capture_arg_count := len(ce.args) - 1

		// NOTE(harold): The first argument is already checked at check_builtin_procedure().
		// Checking again would invalidate the Entity -> Value map for direct arguments if it's the handler proc.
		param_operands[0] = operand^

		for i := 0; i < len(ce.args) - 1; i += 1 {
			x: Operand
			check_expr(c, &x, ce.args[i])

			#partial switch x.mode {
			case Addressing_Value,
			     Addressing_Context,
			     Addressing_Variable,
			     Addressing_Constant:
				param_operands[i] = x

			case:
				e := expr_to_string(x.expr)
				t := type_to_string(x.type)
				error(
					x.expr,
					"'%s' capture arguments must be values, but got %s of type %s",
					builtin_name,
					strings.to_string(e),
					strings.to_string(t),
				)
				gb_string_free(t)
				gb_string_free(e)
				return false
			}
		}

		// Validate handler proc
		handler: Operand

		if capture_arg_count == 0 {
			// It's already been checked and assigned
			handler = param_operands[0]
		} else {
			check_expr_or_type(c, &handler, ce.args[capture_arg_count], nil)
			param_operands[capture_arg_count] = handler
		}

		if !is_operand_value(handler) || handler.type.kind != Type_Proc {
			e := expr_to_string(handler.expr)
			t := type_to_string(handler.type)
			error(
				handler.expr,
				"'%s' expected a procedure, but got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		handler_node := unparen_expr(handler.expr)

		// Only direct reference to procs are allowed
		#partial switch handler_node.kind {
		case Ast_ProcLit: // ok
		case Ast_Ident:
			ident := &handler_node.Ident

			if sync.atomic_load(&ident.entity) == nil {
				error(
					handler.expr,
					"'%s' failed to resolve entity from expression",
					builtin_name,
				)
				return false
			}

			if sync.atomic_load(&ident.entity).kind != Entity_Procedure {
				e := expr_to_string(handler_node)

				begin_error_block()
				defer end_error_block()
				error(
					handler.expr,
					"'%s' expected a direct reference to a procedure",
					builtin_name,
				)
				if sync.atomic_load(&ident.entity).kind == Entity_Variable {
					error_line(
						"\tSuggestion: Variables referencing a procedure are not allowed, they are not a direct procedure reference.",
					)
				} else {
					error_line(
						"\tSuggestion: Ensure '%s' is not a runtime-evaluated expression.",
						strings.to_string(e),
					) // NOTE(harold): Is this case possible to hit?
				}
				error_line(
					"\n\t            Refer to a procedure directly by its name or declare it anonymously: %s(proc(){})",
					builtin_name,
				)

				gb_string_free(e)
				return false
			}

		case:
			{
				e := expr_to_string(handler_node)
				begin_error_block()
				defer end_error_block()
				error(
					handler.expr,
					"'%s' expected a direct reference to a procedure",
					builtin_name,
				)
				if handler_node.kind == Ast_CallExpr {
					error_line(
						"\tSuggestion: Do not use a procedure returned from another procedure.",
					)
				} else {
					error_line(
						"\tSuggestion: Ensure '%s' is not a runtime-evaluated expression.",
						strings.to_string(e),
					)
				}
				error_line(
					"\n\t            Refer to a procedure directly by its name or declare it anonymously: %s(proc(){})",
					builtin_name,
				)

				gb_string_free(e)
			}
			return false
		} // End switch

		handler_type_proc := &handler.type.Proc

		if capture_arg_count > int(handler_type_proc.param_count) {
			error(
				handler.expr,
				"'%s' captured arguments exceeded the handler's parameter count",
				builtin_name,
			)
			return false
		}

		// If the handler proc is odin calling convention, but there must be a context defined in this scope.
		if handler_type_proc.calling_convention == ProcCC_Odin {
			if (sync.atomic_load(&c.scope.flags) & ScopeFlag_ContextDefined) == 0 {
				begin_error_block()
				defer end_error_block()
				error(
					handler.expr,
					"The handler procedure for '%s' requires a context, but no context is defined in the current scope",
					builtin_name,
				)
				error_line(
					"\tSuggestion: 'context = runtime.default_context()', or use the \"c\" calling convention for the handler procedure",
				)
				return false
			}
		}

		// At most a single return value is supported
		if handler_type_proc.result_count > 1 {
			error(
				handler_type_proc.node.ProcType.results,
				"Handler procedures for '%s' cannot have multiple return values",
				builtin_name,
			)
			return false
		}

		// Ensure that captured args are assignable to the handler's corresponding capture params
		if handler_type_proc.param_count > 0 {
			handler_param_types := &handler.type.Proc.params.Tuple.variables
			handler_capture_param_types := handler_param_types^[len(
				handler_param_types^,
			) -
			capture_arg_count:]

			for i := 0; i < capture_arg_count; i += 1 {
				op := param_operands[i]
				if !check_is_assignable_to(
					c,
					&op,
					handler_capture_param_types[i].type,
				) {
					e := expr_to_string(op.expr)
					src := type_to_string(op.type)
					dst := type_to_string(handler_capture_param_types[i].type)
					error(
						op.expr,
						"'%s' captured value '%s' of type '%s' is not assignable to type '%s'",
						builtin_name,
						strings.to_string(e),
						strings.to_string(src),
						strings.to_string(dst),
					)
					gb_string_free(e)
					gb_string_free(src)
					gb_string_free(dst)
					return false
				}
			}
		}

		cc := handler_type_proc.calling_convention
		#partial switch cc {
		case ProcCC_Odin, ProcCC_Contextless, ProcCC_CDecl: // ok
		case:
			begin_error_block()
			defer end_error_block()

			error(
				handler.expr,
				"'%s' Invalid calling convention for block procedure.",
				builtin_name,
			)
			error_line(
				"\tSuggestion: Do not specify a calling convention ot else use \"c\" or \"cotextless\"",
			)
			return false
		}

		if handler_type_proc.is_polymorphic {
			error(
				handler.expr,
				"'%s' Unspecialized polymorphic procedures are not allowed.",
				builtin_name,
			)
			return false
		}

		// Create the specialized Objc_Block type that this intrinsic will return
		ident: Token
		ident.kind = Token_Ident
		ident.string = "Objc_Block"
		ident.pos = ast_token(call).pos
		ident.flags = u8(TokenFlag_Synthesized)

		l_paren: Token
		l_paren.kind = Token_OpenParen
		l_paren.string = "("
		l_paren.pos = ident.pos
		l_paren.flags = u8(TokenFlag_Synthesized)

		r_paren: Token
		r_paren.kind = Token_CloseParen
		r_paren.string = ")"
		r_paren.pos = ident.pos
		r_paren.flags = u8(TokenFlag_Synthesized)

		// Remove the capture args from the resulting Objc_Block type signature
		handler_proc_type_copy := clone_ast(handler_type_proc.node)
		list := &handler_proc_type_copy.ProcType.params.FieldList.list
		#no_bounds_check {
			list^ = list^[:len(list^) - capture_arg_count]
		}

		// Make sure the Objc_Block's specialized proc is always "c" calling conv,
		// even if we have a context, as the invoker is always "c".
		// This allows us to have compatibility with the target block types with either calling convention used.
		handler_proc_type_copy.ProcType.calling_convention = ProcCC_CDecl

		poly_args := make([dynamic]^Ast, 1, 1, permanent_allocator())
		poly_args[0] = handler_proc_type_copy

		t_Objc_Block := find_core_type(c.checker, "Objc_Block")
		poly_op: Operand
		poly_op.type = t_Objc_Block
		poly_op.mode = Addressing_Type

		poly_call := ast_call_expr(
			nil,
			ast_ident(nil, ident),
			poly_args,
			l_paren,
			r_paren,
			Token{},
		)

		err := check_polymorphic_record_type(c, &poly_op, poly_call)

		if err != CallArgumentError_None {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			error(
				handler.expr,
				"'%s' failed to determine resulting Objc_Block handler procedure",
				builtin_name,
			)
			return false
		}

		assert(poly_op.type != t_Objc_Block)
		assert(poly_op.mode == Addressing_Type)

		is_global_block :=
			capture_arg_count == 0 &&
			handler_type_proc.calling_convention != ProcCC_Odin
		if is_global_block {
			try_to_add_package_dependency(c, "runtime", "_NSConcreteGlobalBlock")
		} else {
			try_to_add_package_dependency(c, "runtime", "_NSConcreteStackBlock")
		}
		for i := 0; i < capture_arg_count; i += 1 {
			t := param_operands[i].type
			if is_type_pointer(t) && is_type_objc_object(t) {
				try_to_add_package_dependency(c, "runtime", "_Block_object_assign")
				try_to_add_package_dependency(c, "runtime", "_Block_object_dispose")
				break
			}
		}

		operand^ = poly_op
		operand.type = alloc_type_pointer(operand.type)
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_objc_super:
		// Must be a pointer to an Objective-C object.
		objc_obj := operand.type
		if !is_type_objc_ptr_to_object(objc_obj) {
			e := expr_to_string(operand.expr)
			t := type_to_string(objc_obj)
			error(
				operand.expr,
				"'%s' expected a pointer to an Objective-C object, but got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		if operand.mode != Addressing_Value &&
		   operand.mode != Addressing_Variable {
			e := expr_to_string(operand.expr)
			t := type_to_string(operand.type)
			error(
				operand.expr,
				"'%s' expression '%s', of type %s, must be a value or variable.",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		obj_type := type_deref(objc_obj)
		assert(obj_type.kind == Type_Named)

		// NOTE(harold) Track original type before transforming it to the superclass.
		//              This is needed because objc_msgSendSuper2 must start its search on the subclass, not the superclass.
		call.CallExpr.objc_super_target = obj_type

		// The superclass type must be known at compile time. We require this so that the selector method expressions
		// methods are resolved to the superclass's methods instead of the subclass's.
		superclass := obj_type.Named.type_name.TypeName.objc_superclass
		if superclass == nil {
			t := type_to_string(obj_type)
			error(
				operand.expr,
				"'%s' target object '%s' does not have an Objective-C superclass. One must be set via the @(objc_superclass) attribute",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		assert(len(superclass.Named.type_name.TypeName.objc_class_name) > 0)

		operand.type = alloc_type_pointer(superclass)
		return true
	}
}

check_builtin_c_procedure :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	id: i32,
	type_hint: ^Type,
) -> bool {
	builtin_name := builtin_procs[id].name

	if call.kind != Ast_CallExpr {
		fmt.assertf(
			call.kind == Ast_CallExpr,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}
	ce := &call.CallExpr
	#partial switch BuiltinProcId(id) {
	case:
		fmt.panicf("Implement objective built-in procedure: %s", builtin_name)

	case BuiltinProc_c_va_start:
		list: Operand
		check_expr(c, &list, ce.args[0])
		if list.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(list.type, t_c_va_list_ptr) {
			lpt := type_to_string(t_c_va_list_ptr)
			t := type_to_string(list.type)
			error(
				list.expr,
				"'%s' expected a value of type %s, got type %s",
				builtin_name,
				strings.to_string(lpt),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(lpt)
			return false
		}

		c.allow_c_vararg_param = true
		args: Operand
		check_expr(c, &args, ce.args[1])
		c.allow_c_vararg_param = false
		if args.mode == Addressing_Invalid {
			return false
		}
		e := entity_of_node(args.expr)
		if e == nil || (sync.atomic_load(&e.flags) & EntityFlag_CVarArg) == 0 {
			error(args.expr, "'%s' expected a `#c_vararg` parameter", builtin_name)
		}

		operand.mode = Addressing_NoValue
		operand.type = nil
		return true

	case BuiltinProc_c_va_end:
		list: Operand
		check_expr(c, &list, ce.args[0])
		if list.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(list.type, t_c_va_list_ptr) {
			lpt := type_to_string(t_c_va_list_ptr)
			t := type_to_string(list.type)
			error(
				list.expr,
				"'%s' expected a value of type %s, got type %s",
				builtin_name,
				strings.to_string(lpt),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(lpt)
			return false
		}

		operand.mode = Addressing_NoValue
		operand.type = nil
		return true

	case BuiltinProc_c_va_copy:
		dst: Operand
		check_expr(c, &dst, ce.args[0])
		if dst.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(dst.type, t_c_va_list_ptr) {
			lpt := type_to_string(t_c_va_list_ptr)
			t := type_to_string(dst.type)
			error(
				dst.expr,
				"'%s' expected a value of type %s, got type %s",
				builtin_name,
				strings.to_string(lpt),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(lpt)
			return false
		}

		src: Operand
		check_expr(c, &src, ce.args[1])
		if src.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(src.type, t_c_va_list_ptr) {
			lpt := type_to_string(t_c_va_list_ptr)
			t := type_to_string(src.type)
			error(
				src.expr,
				"'%s' expected a value of type %s, got type %s",
				builtin_name,
				strings.to_string(lpt),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(lpt)
			return false
		}

		operand.mode = Addressing_NoValue
		operand.type = nil
		return true

	case BuiltinProc_c_va_arg:
		list: Operand
		check_expr(c, &list, ce.args[0])
		if list.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(list.type, t_c_va_list_ptr) {
			lpt := type_to_string(t_c_va_list_ptr)
			t := type_to_string(list.type)
			error(
				list.expr,
				"'%s' expected a value of type %s, got type %s",
				builtin_name,
				strings.to_string(lpt),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(lpt)
			return false
		}

		type := check_type(c, ce.args[1])
		if type == nil || type == t_invalid {
			error(
				ce.args[1],
				"'%s' expected a type as the second parameter",
				builtin_name,
			)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = type
		return true
	}
}

check_atomic_memory_order_argument :: proc(
	c: ^CheckerContext,
	expr: ^Ast,
	builtin_name: string,
	memory_order_: ^OdinAtomicMemoryOrder,
	extra_message: cstring = nil,
) -> bool {
	x: Operand
	check_expr_with_type_hint(c, &x, expr, t_atomic_memory_order)
	if x.mode == Addressing_Invalid {
		return false
	}
	if !are_types_identical(x.type, t_atomic_memory_order) ||
	   x.mode != Addressing_Constant {
		str := type_to_string(x.type)
		if extra_message != nil {
			error(
				x.expr,
				"Expected a constant Atomic_Memory_Order value for the %s of '%s', got %s",
				extra_message,
				builtin_name,
				strings.to_string(str),
			)
		} else {
			error(
				x.expr,
				"Expected a constant Atomic_Memory_Order value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
		}
		gb_string_free(str)
		return false
	}
	value := exact_value_to_i64(x.value)
	if value < 0 || value >= i64(OdinAtomicMemoryOrder_COUNT) {
		error(x.expr, "Illegal Atomic_Memory_Order value, got %d", value)
		return false
	}
	if memory_order_ != nil {
		memory_order_^ = OdinAtomicMemoryOrder(value)
	}

	return true
}

check_builtin_simd_operation :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	id: i32,
	type_hint: ^Type,
) -> bool {
	ce := &call.CallExpr
	if call.kind != Ast_CallExpr {
		fmt.assertf(
			false,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}

	id := BuiltinProcId(id)
	builtin_name := builtin_procs[id].name
	#partial switch id {
	// Any numeric
	case BuiltinProc_simd_add,
	     BuiltinProc_simd_sub,
	     BuiltinProc_simd_mul,
	     BuiltinProc_simd_div,
	     BuiltinProc_simd_min,
	     BuiltinProc_simd_max,
	     BuiltinProc_simd_pairwise_add,
	     BuiltinProc_simd_pairwise_sub:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_integer(elem) && !is_type_float(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer or floating point element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		if id == BuiltinProc_simd_div && is_type_integer(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' is not supported for integer elements, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			// don't return
		}

		if id == BuiltinProc_simd_pairwise_add ||
		   id == BuiltinProc_simd_pairwise_sub {
			lanes: i64 = get_array_type_count(x.type)
			if lanes % 2 != 0 {
				xs := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expected a #simd type with an even lane count, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	// Integer only
	case BuiltinProc_simd_saturating_add,
	     BuiltinProc_simd_saturating_sub,
	     BuiltinProc_simd_bit_and,
	     BuiltinProc_simd_bit_or,
	     BuiltinProc_simd_bit_xor,
	     BuiltinProc_simd_bit_and_not:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}
		elem := base_array_type(x.type)

		#partial switch id {
		case BuiltinProc_simd_saturating_add, BuiltinProc_simd_saturating_sub:
			if !is_type_integer(elem) {
				xs := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expected a #simd type with an integer element, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
		case:
			if !is_type_integer(elem) && !is_type_boolean(elem) {
				xs := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expected a #simd type with an integer or boolean element, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_shl, // Odin-like
	     BuiltinProc_simd_shr, // Odin-like
	     BuiltinProc_simd_shl_masked, // C-like
	     BuiltinProc_simd_shr_masked:
		// C-like
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			if is_type_untyped(y.type) || is_type_unsigned(y.type) {
				rhs_type := type_unsigned_equivalent(x.type)
				convert_to_typed(c, &y, rhs_type)
				if y.mode == Addressing_Invalid {
					return false
				}
			} else {
				convert_to_typed(c, &y, x.type)
				if y.mode == Addressing_Invalid {
					return false
				}
			}
		}

		if !is_type_simd_vector(y.type) {
			s := type_to_string(y.type)
			error(
				y.expr,
				"'%s' expected a simd vector type or unsigned integer, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		assert(x.type.kind == Type_SimdVector)
		assert(y.type.kind == Type_SimdVector)
		xt := x.type
		yt := y.type

		if xt.SimdVector.count != yt.SimdVector.count {
			error(
				x.expr,
				"'%s' mismatched simd vector lengths, got '%d' vs '%d'",
				builtin_name,
				xt.SimdVector.count,
				yt.SimdVector.count,
			)
			return false
		}
		if !is_type_integer(base_array_type(x.type)) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}
		if !is_type_unsigned(base_array_type(y.type)) {
			ys := type_to_string(y.type)
			error(
				y.expr,
				"'%s' expected a #simd type with an unsigned integer element as the shifting operand, got '%s'",
				builtin_name,
				strings.to_string(ys),
			)
			gb_string_free(ys)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	// Unary
	case BuiltinProc_simd_neg, BuiltinProc_simd_abs:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_integer(elem) && !is_type_float(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer or floating point element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}
		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	// Return integer masks
	case BuiltinProc_simd_lanes_eq,
	     BuiltinProc_simd_lanes_ne,
	     BuiltinProc_simd_lanes_lt,
	     BuiltinProc_simd_lanes_le,
	     BuiltinProc_simd_lanes_gt,
	     BuiltinProc_simd_lanes_ge:
		// op(#simd[N]T, #simd[N]T) -> #simd[N]V
		// where `V` is an integer, `size_of(T) == size_of(V)`
		// `V` will all 0s if false and all 1s if true (e.g. 0x00 and 0xff for false and true, respectively)

		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		#partial switch id {
		case BuiltinProc_simd_lanes_eq, BuiltinProc_simd_lanes_ne:
			if !is_type_integer(elem) &&
			   !is_type_float(elem) &&
			   !is_type_boolean(elem) {
				xs := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expected a #simd type with an integer, floating point, or boolean element, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
		case:
			if !is_type_integer(elem) && !is_type_float(elem) {
				xs := type_to_string(x.type)
				error(
					x.expr,
					"'%s' expected a #simd type with an integer or floating point element, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
		}

		if !are_types_identical(x.type, y.type) {
			tx := type_to_string(x.type)
			ty := type_to_string(y.type)
			error(
				call,
				"Mismatched types to '%s', '%s' vs '%s'",
				builtin_name,
				strings.to_string(tx),
				strings.to_string(ty),
			)
			gb_string_free(ty)
			gb_string_free(tx)
		}

		vt := base_type(x.type)
		assert(vt.kind == Type_SimdVector)
		count: i64 = vt.SimdVector.count

		sz: i64 = type_size_of(elem)
		new_elem: ^Type

		switch sz {
		case 1:
			new_elem = t_u8
		case 2:
			new_elem = t_u16
		case 4:
			new_elem = t_u32
		case 8:
			new_elem = t_u64
		case 16:
			error(
				x.expr,
				"'%s' not supported 128-bit integer backed simd vector types",
				builtin_name,
			)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = alloc_type_simd_vector(count, new_elem)
		return true

	case BuiltinProc_simd_gather,
	     BuiltinProc_simd_scatter,
	     BuiltinProc_simd_masked_load,
	     BuiltinProc_simd_masked_store,
	     BuiltinProc_simd_masked_expand_load,
	     BuiltinProc_simd_masked_compress_store:
		// gather (ptr: #simd[N]rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool) -> #simd[N]T
		// scatter(ptr: #simd[N]rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool)

		// masked_load (ptr: rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool) -> #simd[N]T
		// masked_store(ptr: rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool)
		// masked_expand_load   (ptr: rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool) -> #simd[N]T
		// masked_compress_store(ptr: rawptr, values: #simd[N]T, mask: #simd[N]int_or_bool)

		ptr: Operand
		values: Operand
		mask: Operand
		check_expr(c, &ptr, ce.args[0])
		if ptr.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &values, ce.args[1])
		if values.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &mask, ce.args[2])
		if mask.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(
			values.type,
		) {error(values.expr, "'%s' expected a simd vector type", builtin_name); {
				return false
			}}
		if !is_type_simd_vector(
			mask.type,
		) {error(mask.expr, "'%s' expected a simd vector type", builtin_name); {
				return false
			}}

		if id == BuiltinProc_simd_gather || id == BuiltinProc_simd_scatter {
			if !is_type_simd_vector(
				ptr.type,
			) {error(ptr.expr, "'%s' expected a simd vector type", builtin_name); {
					return false
				}}
			ptr_elem := base_array_type(ptr.type)
			if !is_type_rawptr(ptr_elem) {
				s := type_to_string(ptr.type)
				error(
					ptr.expr,
					"Expected a simd vector of 'rawptr' for the addresses, got %s",
					strings.to_string(s),
				)
				gb_string_free(s)
				return false
			}
		} else {
			if !is_type_pointer(ptr.type) {
				s := type_to_string(ptr.type)
				error(
					ptr.expr,
					"Expected a pointer type for the address, got %s",
					strings.to_string(s),
				)
				gb_string_free(s)
				return false
			}
		}
		mask_elem := base_array_type(mask.type)

		if !is_type_integer(mask_elem) && !is_type_boolean(mask_elem) {
			s := type_to_string(mask.type)
			error(
				mask.expr,
				"Expected a simd vector of integers or booleans for the mask, got %s",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if id == BuiltinProc_simd_gather || id == BuiltinProc_simd_scatter {
			ptr_count: i64 = get_array_type_count(ptr.type)
			values_count: i64 = get_array_type_count(values.type)
			mask_count: i64 = get_array_type_count(mask.type)
			if ptr_count != values_count ||
			   values_count != mask_count ||
			   mask_count != ptr_count {
				s := type_to_string(mask.type)
				error(
					mask.expr,
					"All simd vectors must be of the same length, got %d vs %d vs %d",
					ptr_count,
					values_count,
					mask_count,
				)
				gb_string_free(s)
				return false
			}
		} else {
			values_count: i64 = get_array_type_count(values.type)
			mask_count: i64 = get_array_type_count(mask.type)
			if values_count != mask_count {
				s := type_to_string(mask.type)
				error(
					mask.expr,
					"All simd vectors must be of the same length, got %d vs %d",
					values_count,
					mask_count,
				)
				gb_string_free(s)
				return false
			}
		}

		if id == BuiltinProc_simd_gather ||
		   id == BuiltinProc_simd_masked_load ||
		   id == BuiltinProc_simd_masked_expand_load {
			operand.mode = Addressing_Value
			operand.type = values.type
		} else {
			operand.mode = Addressing_NoValue
			operand.type = nil
		}
		return true

	case BuiltinProc_simd_indices:
		x: Operand
		check_expr_or_type(c, &x, ce.args[0], nil)
		if x.mode == Addressing_Invalid {
			return false
		}
		if x.mode != Addressing_Type {
			s := expr_to_string(x.expr)
			error(
				x.expr,
				"'%s' expected a simd vector type, got '%s'",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		if !is_type_simd_vector(x.type) {
			s := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a simd vector type, got '%s'",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		elem := base_array_type(x.type)
		if !is_type_numeric(elem) {
			s := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a simd vector type with a numeric element type, got '%s'",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_extract:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		max_count: i64 = x.type.SimdVector.count
		value: i64 = -1
		if !check_index_value(
			c,
			&x,
			x.type,
			false,
			ce.args[1],
			max_count,
			&value,
		) {
			return false
		}

		operand.mode = Addressing_Value
		operand.type = elem
		return true
	case BuiltinProc_simd_replace:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		max_count: i64 = x.type.SimdVector.count
		value: i64 = -1
		if !check_index_value(
			c,
			&x,
			x.type,
			false,
			ce.args[1],
			max_count,
			&value,
		) {
			return false
		}

		y: Operand
		check_expr_with_type_hint(c, &y, ce.args[2], elem)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, elem)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(y.type, elem) {
			et := type_to_string(elem)
			yt := type_to_string(y.type)
			error(
				y.expr,
				"'%s' expected a type of '%s' to insert, got '%s'",
				builtin_name,
				strings.to_string(et),
				strings.to_string(yt),
			)
			gb_string_free(yt)
			gb_string_free(et)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_reduce_add_bisect,
	     BuiltinProc_simd_reduce_mul_bisect,
	     BuiltinProc_simd_reduce_add_ordered,
	     BuiltinProc_simd_reduce_mul_ordered,
	     BuiltinProc_simd_reduce_add_pairs,
	     BuiltinProc_simd_reduce_mul_pairs,
	     BuiltinProc_simd_reduce_min,
	     BuiltinProc_simd_reduce_max:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_integer(elem) && !is_type_float(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer or floating point element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = base_array_type(x.type)
		return true

	case BuiltinProc_simd_reduce_and,
	     BuiltinProc_simd_reduce_or,
	     BuiltinProc_simd_reduce_xor:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_integer(elem) && !is_type_boolean(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer or boolean element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = base_array_type(x.type)
		return true

	case BuiltinProc_simd_reduce_any, BuiltinProc_simd_reduce_all:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_boolean(elem) && !is_type_integer(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with a boolean or an integer element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_untyped_bool
		return true

	case BuiltinProc_simd_extract_lsbs, BuiltinProc_simd_extract_msbs:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a simd vector type, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		elem := base_array_type(x.type)
		if !is_type_integer_like(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with integer or boolean elements, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		num_elems: i64 = get_array_type_count(x.type)
		// the range is taken from the lane count; it has to meet the same limit a written bit_set does
		if num_elems > 128 {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' would produce a bit_set of %d bits, exceeding the maximum of 128, got '%s'",
				builtin_name,
				num_elems,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		result_type := alloc_type_bit_set()
		result_type.BitSet.elem = t_int
		result_type.BitSet.lower = 0
		result_type.BitSet.upper = num_elems - 1

		operand.mode = Addressing_Value
		operand.type = result_type
		return true

	case BuiltinProc_simd_shuffle:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}
		elem := base_array_type(x.type)

		max_count: i64 = x.type.SimdVector.count + y.type.SimdVector.count

		arg_count: i64 = 0
		for i in 0 ..< len(ce.args) {
			if i < 2 {
				continue
			}
			arg := ce.args[i]
			op: Operand
			check_expr(c, &op, arg)
			if op.mode == Addressing_Invalid {
				return false
			}
			arg_type := base_type(op.type)
			if !is_type_integer(arg_type) || op.mode != Addressing_Constant {
				error(
					op.expr,
					"Indices to '%s' must be constant integers",
					builtin_name,
				)
				return false
			}

			if big_int_is_neg(&op.value.value_integer) {
				error(op.expr, "Negative '%s' index", builtin_name)
				return false
			}

			mc: BigInt
			big_int_from_i64(&mc, max_count)
			if big_int_cmp(&mc, &op.value.value_integer) <= 0 {
				error(op.expr, "'%s' index exceeds length", builtin_name)
				return false
			}

			arg_count += 1
		}

		if !is_power_of_two(arg_count) {
			error(
				call,
				"'%s' must have a power of two index arguments, got %d",
				builtin_name,
				arg_count,
			)
			return false
		}

		// the result is as wide as the index list, which may be wider than both operands together
		if arg_count > SIMD_ELEMENT_COUNT_MAX {
			error(
				call,
				"'%s' constructs a #simd vector beyond the maximum element count of %d, got %d",
				builtin_name,
				SIMD_ELEMENT_COUNT_MAX,
				arg_count,
			)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = alloc_type_simd_vector(arg_count, elem)
		return true

	case BuiltinProc_simd_odd_even:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_select:
		cond: Operand
		check_expr(c, &cond, ce.args[0])
		if cond.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(cond.type) {
			error(
				cond.expr,
				"'%s' expected a simd vector boolean type",
				builtin_name,
			)
			return false
		}
		cond_elem := base_array_type(cond.type)
		if !is_type_boolean(cond_elem) && !is_type_integer(cond_elem) {
			cond_str := type_to_string(cond.type)
			error(
				cond.expr,
				"'%s' expected a simd vector boolean or integer type, got '%s'",
				builtin_name,
				strings.to_string(cond_str),
			)
			gb_string_free(cond_str)
			return false
		}

		x: Operand
		y: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], type_hint)
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[2], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 results of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}

		if cond.type.SimdVector.count != x.type.SimdVector.count {
			error(
				x.expr,
				"'%s' expected condition vector to match the length of the result lengths, got '%d' vs '%d'",
				builtin_name,
				cond.type.SimdVector.count,
				x.type.SimdVector.count,
			)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_runtime_swizzle:
		if len(ce.args) != 2 {
			error(
				call,
				"'%s' expected 2 arguments, got %d",
				builtin_name,
				len(ce.args),
			)
			return false
		}

		src: Operand
		indices: Operand
		check_expr(c, &src, ce.args[0])
		if src.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &indices, ce.args[1], src.type)
		if indices.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(src.type) {
			error(
				src.expr,
				"'%s' expected first argument to be a simd vector",
				builtin_name,
			)
			return false
		}
		if !is_type_simd_vector(indices.type) {
			error(
				indices.expr,
				"'%s' expected second argument (indices) to be a simd vector",
				builtin_name,
			)
			return false
		}

		src_elem := base_array_type(src.type)
		indices_elem := base_array_type(indices.type)

		if !is_type_integer(src_elem) {
			src_str := type_to_string(src.type)
			error(
				src.expr,
				"'%s' expected first argument to be a simd vector of integers, got '%s'",
				builtin_name,
				strings.to_string(src_str),
			)
			gb_string_free(src_str)
			return false
		}

		if !is_type_integer(indices_elem) {
			indices_str := type_to_string(indices.type)
			error(
				indices.expr,
				"'%s' expected indices to be a simd vector of integers, got '%s'",
				builtin_name,
				strings.to_string(indices_str),
			)
			gb_string_free(indices_str)
			return false
		}

		if !are_types_identical(src.type, indices.type) {
			src_str := type_to_string(src.type)
			indices_str := type_to_string(indices.type)
			error(
				indices.expr,
				"'%s' expected both arguments to have the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(src_str),
				strings.to_string(indices_str),
			)
			gb_string_free(indices_str)
			gb_string_free(src_str)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = src.type
		return true

	case BuiltinProc_simd_sums_of_n:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		bt := base_type(x.type)
		max_count: u64 = u64(bt.SimdVector.count)
		elem := bt.SimdVector.elem

		n: u64 = 0

		y: Operand
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		{
			arg_type := base_type(y.type)
			if !is_type_integer(arg_type) || y.mode != Addressing_Constant {
				error(
					y.expr,
					"Indices to '%s' must be constant integers",
					builtin_name,
				)
				return false
			}

			if big_int_is_neg(&y.value.value_integer) {
				error(y.expr, "Negative '%s' index", builtin_name)
				return false
			}

			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &y, t_int)
			if y.mode == Addressing_Invalid {
				return false
			}
			n = exact_value_to_u64(y.value)
		}

		if !(is_power_of_two_u64(n) && n >= 2) {
			error(
				y.expr,
				"'%s' requires a power of two 'n' parameter >= 2, got %d",
				builtin_name,
				n,
			)
			return false
		}

		if n > max_count {
			error(
				y.expr,
				"'%s' requires that the 'n' parameter is <= than the #simd length, got %d vs %d",
				builtin_name,
				n,
				max_count,
			)
			return false
		}

		if max_count % n != 0 {
			error(
				y.expr,
				"'%s' requires the #simd length to be a multiple of the 'n' parameter, got #simd length=%d, n=%d",
				builtin_name,
				max_count,
				n,
			)
			return false
		}

		operand.mode = Addressing_Value

		result_count: u64 = max_count / n
		if result_count == 1 {
			operand.type = elem
		} else {
			operand.type = alloc_type_simd_vector(i64(result_count), elem)
		}
		return true

	case BuiltinProc_simd_ceil,
	     BuiltinProc_simd_floor,
	     BuiltinProc_simd_trunc,
	     BuiltinProc_simd_nearest,
	     BuiltinProc_simd_approx_recip,
	     BuiltinProc_simd_approx_recip_sqrt:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_float(elem) {
			x_str := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a simd vector floating point type, got '%s'",
				builtin_name,
				strings.to_string(x_str),
			)
			gb_string_free(x_str)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_lanes_reverse:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		operand.type = x.type
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_lanes_rotate_left,
	     BuiltinProc_simd_lanes_rotate_right,
	     BuiltinProc_simd_lanes_shift_left,
	     BuiltinProc_simd_lanes_shift_right:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		offset: Operand
		check_expr(c, &offset, ce.args[1])
		if offset.mode == Addressing_Invalid {
			return false
		}
		// `base:intrinsics` declares the offset as `int` and does not mark it #any_int
		convert_to_typed(c, &offset, t_int)
		if !is_type_integer(offset.type) || offset.mode != Addressing_Constant {
			error(
				offset.expr,
				"'%s' expected a constant integer offset",
				builtin_name,
			)
			return false
		}
		check_assignment(c, &offset, t_int, builtin_name)

		is_shift :=
			id == BuiltinProc_simd_lanes_shift_left ||
			id == BuiltinProc_simd_lanes_shift_right
		if is_shift && offset.mode == Addressing_Constant {
			value := exact_value_to_integer(offset.value)
			if value.kind == ExactValue_Integer &&
			   big_int_is_neg(&value.value_integer) {
				str := expr_to_string(offset.expr)
				error(
					offset.expr,
					"'%s' expected a non-negative offset, got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
				return false
			}
		}

		operand.type = x.type
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_clamp:
		x: Operand
		y: Operand
		z: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &y, ce.args[1], x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &z, ce.args[2], x.type)
		if z.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &z, x.type)
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(y.type) {
			error(y.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !is_type_simd_vector(z.type) {
			error(z.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xs := type_to_string(x.type)
			ys := type_to_string(y.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(ys),
			)
			gb_string_free(ys)
			gb_string_free(xs)
			return false
		}
		if !are_types_identical(x.type, z.type) {
			xs := type_to_string(x.type)
			zs := type_to_string(z.type)
			error(
				x.expr,
				"'%s' expected 2 arguments of the same type, got '%s' vs '%s'",
				builtin_name,
				strings.to_string(xs),
				strings.to_string(zs),
			)
			gb_string_free(zs)
			gb_string_free(xs)
			return false
		}
		elem := base_array_type(x.type)
		if !is_type_integer(elem) && !is_type_float(elem) {
			xs := type_to_string(x.type)
			error(
				x.expr,
				"'%s' expected a #simd type with an integer or floating point element, got '%s'",
				builtin_name,
				strings.to_string(xs),
			)
			gb_string_free(xs)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		return true

	case BuiltinProc_simd_to_bits:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		count: i64 = get_array_type_count(x.type)
		bit_elem := type_unsigned_equivalent(elem)

		operand.type = alloc_type_simd_vector(count, bit_elem)
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_to_bits_signed:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}
		elem := base_array_type(x.type)
		count: i64 = get_array_type_count(x.type)
		bit_elem := type_signed_equivalent(elem)

		operand.type = alloc_type_simd_vector(count, bit_elem)
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_interleave:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}

		for i in 1 ..< len(ce.args) {
			y: Operand
			check_expr_with_type_hint(c, &y, ce.args[i], x.type)
			if y.mode == Addressing_Invalid {
				return false
			}
			if !is_type_simd_vector(y.type) {
				error(y.expr, "'%s' expected a simd vector type", builtin_name)
				return false
			}
			if !are_types_identical(x.type, y.type) {
				a := type_to_string(x.type)
				b := type_to_string(y.type)
				error(
					y.expr,
					"'%s' all argument types must match, expected %s, got %s",
					builtin_name,
					strings.to_string(a),
					strings.to_string(b),
				)
				gb_string_free(b)
				gb_string_free(a)
				return false
			}
		}

		elem := base_array_type(x.type)
		base_count: i64 = get_array_type_count(x.type)
		count: i64 = base_count * i64(len(ce.args))

		max_count: i64 = SIMD_ELEMENT_COUNT_MAX
		if count > max_count {
			error(
				ce.proc_,
				"'%s' exceeds the maximum #simd count %d, got %d",
				builtin_name,
				max_count,
				count,
			)
			return false
		}
		// the lane count is the operand width times the argument count, so it is a power
		// of two only when the argument count is
		if !is_power_of_two(count) {
			error(
				ce.proc_,
				"'%s' must produce a power of two #simd count, got %d",
				builtin_name,
				count,
			)
			return false
		}

		operand.type = alloc_type_simd_vector(count, elem)
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_deinterleave:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_type_simd_vector(x.type) {
			error(x.expr, "'%s' expected a simd vector type", builtin_name)
			return false
		}

		elem := base_array_type(x.type)
		max_count: i64 = get_array_type_count(x.type)

		n: Operand
		check_expr(c, &n, ce.args[1])
		if n.mode == Addressing_Invalid {
			return false
		}
		if n.mode != Addressing_Constant {
			error(
				n.expr,
				"'%s' expected a constant integer divisible by the count of the #simd vector",
				builtin_name,
			)
			return false
		}
		if n.value.kind != ExactValue_Integer {
			error(
				n.expr,
				"'%s' expected a constant integer divisible by the count of the #simd vector",
				builtin_name,
			)
			return false
		}
		// convert constant from BigInt to a type before `exact_value_to_i64`; here it also sets the return arity
		convert_to_typed(c, &n, t_int)
		if n.mode == Addressing_Invalid {
			return false
		}
		divisor: i64 = exact_value_to_i64(n.value)
		if divisor < 1 || divisor > max_count || (max_count % divisor != 0) {
			error(
				n.expr,
				"'%s' expected a constant integer divisible by the count of the #simd vector , got %d, which must have been divisible by %d",
				builtin_name,
				divisor,
				max_count,
			)
			return false
		}

		base_vector := alloc_type_simd_vector(max_count / divisor, elem)

		field_types := temporary_alloc_array(^Type, int(divisor))
		for i in 0 ..< divisor {
			field_types[i] = base_vector
		}

		operand.type = alloc_type_tuple_from_field_types(
			cast(^^Type)field_types,
			int(divisor),
			false,
			false,
		)
		operand.mode = Addressing_Value
		return true

	case BuiltinProc_simd_x86__MM_SHUFFLE:
		x: [4]Operand
		for i in 0 ..< u32(4) {
			check_expr(c, &x[i], ce.args[i])
			if x[i].mode == Addressing_Invalid {
				return false
			}
		}

		offsets := [4]u32{6, 4, 2, 0}
		result: u32 = 0
		for i in 0 ..< u32(4) {
			if !is_type_integer(x[i].type) || x[i].mode != Addressing_Constant {
				xs := type_to_string(x[i].type)
				error(
					x[i].expr,
					"'%s' expected a constant integer, got '%s'",
					builtin_name,
					strings.to_string(xs),
				)
				gb_string_free(xs)
				return false
			}
			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &x[i], t_int)
			if x[i].mode == Addressing_Invalid {
				return false
			}
			val: i64 = exact_value_to_i64(x[i].value)
			if val < 0 || val > 3 {
				error(
					x[i].expr,
					"'%s' expected a constant integer in the range 0..<4, got %d",
					builtin_name,
					val,
				)
				return false
			}
			result |= u32(val) << offsets[i]
		}

		operand.type = t_untyped_integer
		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(i64(result))
		return true
	case:
		fmt.panicf("Unhandled simd intrinsic: %s", builtin_name)
	}

	return false
}

// NOTE(bill): `info->load_file_mutex` must be held
// NOTE(bill): `info->load_file_mutex` must be held
load_file_cache_find_or_add :: proc(
	info: ^CheckerInfo,
	key: StringHashKey,
) -> ^LoadFileCache {
	cache_ptr := string_map_get(&info.load_file_cache, key)
	if cache_ptr != nil {
		return cache_ptr^
	}
	cache := permanent_alloc_item(LoadFileCache)
	// Directory listings release their path strings after prefetch.
	path, err := strings.clone(key.string, permanent_allocator())
	shim_alloc_assert(err)
	cache.path = path
	string_map_set(&info.load_file_cache, path, cache)
	return cache
}

load_file_cache_load :: proc(cache: ^LoadFileCache, tier: LoadFileTier) {
	path := cache.path
	mutex_lock(&cache.mutex)
	defer mutex_unlock(&cache.mutex)
	if tier > cache.tier {
		cache.tier = tier

		h := CONFINE_NO_HANDLE
		is_dir := false
		r := confine_open(path, CONFINE_ANY, &h, &is_dir)
		defer confine_close(h)
		cache.outside = false
		switch r {
		case Confine_Ok:
			cache.file_error = gbFileError_None
		case Confine_NotExists:
			cache.file_error = gbFileError_NotExists
		case Confine_Permission:
			cache.file_error = gbFileError_Permission
		case Confine_Invalid:
			cache.file_error = gbFileError_Invalid
		case Confine_Outside:
			cache.file_error = gbFileError_Invalid
			cache.outside = true
		}
		cache.is_dir = is_dir

		if cache.file_error == gbFileError_None {
			cache.exists = true

			#partial switch tier {
			case LoadFileTier_Exists:
			// Nothing to do.
			case LoadFileTier_Contents:
				if cache.is_dir {
					break
				}
				file_size := confine_size(h)
				if file_size > 0 && (size_of(int) >= 8 || file_size < i64(max(i32))) {
					ptr := permanent_alloc_array(u8, int(file_size) + 1)
					got: int
					confine_read(h, ptr, int(file_size), &got)
					ptr[got] = 0
					cache.data = string(ptr[:got])
				}
			case:
				panic("Unhandled LoadFileTier")
			}
		}
	}
}

// NOTE(bill, 2026-10-02) The cache entry of `path` loaded to at least `tier`.
load_file_cache_entry :: proc(
	info: ^CheckerInfo,
	path: string,
	tier: LoadFileTier,
) -> ^LoadFileCache {
	key := string_hash_string(path)
	mutex_lock(&info.load_file_mutex)
	cache := load_file_cache_find_or_add(info, key)
	mutex_unlock(&info.load_file_mutex)

	load_file_cache_load(cache, tier)
	return cache
}

cache_load_file_directive :: proc(
	c: ^CheckerContext,
	call: ^Ast,
	original_string: string,
	err_on_not_found: bool,
	cache_: ^^LoadFileCache,
	tier: LoadFileTier,
) -> bool {
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	assert(ce.proc_.kind == Ast_BasicDirective)
	bd := &ce.proc_.BasicDirective
	builtin_name := bd.name.string

	path: string
	{
		base_dir := dir_from_path(get_file_path_string(call.file_id))
		ok := determine_path_from_string(
			true,
			call,
			base_dir,
			original_string,
			&path,
		)
		if !ok {
			if err_on_not_found {
				error(
					ce.proc_,
					"Failed to `#%s` file: %s; invalid file or cannot be found",
					builtin_name,
					original_string,
				)
			}
			call.state_flags |= StateFlag_DirectiveWasFalse
			return false
		}
	}

	cache := load_file_cache_entry(c.info, path, tier)
	if cache_ != nil {cache_^ = cache}

	mutex_lock(&cache.mutex)
	file_error := cache.file_error
	is_dir := cache.is_dir
	outside := cache.outside
	mutex_unlock(&cache.mutex)

	if outside {
		if err_on_not_found {
			error(
				ce.proc_,
				"Failed to `#%s` file: %s; it resolves outside the project root and every collection",
				builtin_name,
				path,
			)
		}
		call.state_flags |= StateFlag_DirectiveWasFalse
		return false
	}
	if is_dir && tier == LoadFileTier_Contents {
		if err_on_not_found {
			if builtin_name == "load" {
				error(
					ce.proc_,
					"Failed to `#%s` file: %s; it is a directory, use `#load_directory` instead",
					builtin_name,
					path,
				)
			} else {
				error(
					ce.proc_,
					"Failed to `#%s` file: %s; it is a directory",
					builtin_name,
					path,
				)
			}
		}
		call.state_flags |= StateFlag_DirectiveWasFalse
		return false
	}
	#partial switch file_error {
	case gbFileError_NotExists:
		if err_on_not_found {
			error(
				ce.proc_,
				"Failed to `#%s` file: %s; file cannot be found",
				builtin_name,
				path,
			)
		}
		call.state_flags |= StateFlag_DirectiveWasFalse
		return false
	case gbFileError_Permission:
		if err_on_not_found {
			error(
				ce.proc_,
				"Failed to `#%s` file: %s; file permissions problem",
				builtin_name,
				path,
			)
		}
		call.state_flags |= StateFlag_DirectiveWasFalse
		return false
	case gbFileError_None:
	// Okay
	case:
		if err_on_not_found {
			error(
				ce.proc_,
				"Failed to `#%s` file: %s; invalid file or cannot be found",
				builtin_name,
				path,
			)
		}
		call.state_flags |= StateFlag_DirectiveWasFalse
		return false
	}
	return true
}

is_valid_type_for_load :: proc(type: ^Type) -> bool {
	if type == t_invalid {
		return false
	} else if is_type_string(type) {
		return true
	} else if is_type_slice(
		type,
	)  /*|| is_type_array(type) || is_type_enumerated_array(type)*/{
		elem: ^Type
		bt := base_type(type)
		if bt.kind == Type_Slice {
			elem = bt.Slice.elem
		} else if bt.kind == Type_Array {
			elem = bt.Array.elem
		} else if bt.kind == Type_EnumeratedArray {
			elem = bt.EnumeratedArray.elem
		}
		assert(elem != nil)
		return is_type_load_safe(elem)
	}
	return false
}

// the `&x` an atomic operation's pointer is, through any conversions of it, unless it is a pointer from elsewhere
check_atomic_address_of :: proc(ptr: ^Ast) -> ^Ast {
	ptr := unparen_expr(ptr)
	for {
		if ptr.kind == Ast_CallExpr &&
		   ptr.CallExpr.proc_.tav.mode == Addressing_Type &&
		   len(ptr.CallExpr.args) == 1 {
			ptr = unparen_expr(ptr.CallExpr.args[0])
		} else if ptr.kind == Ast_TypeCast {
			ptr = unparen_expr(ptr.TypeCast.expr)
		} else if ptr.kind == Ast_AutoCast {
			ptr = unparen_expr(ptr.AutoCast.expr)
		} else {
			break
		}
	}
	if ptr.kind != Ast_UnaryExpr || ptr.UnaryExpr.op.kind != Token_And {
		return nil
	}
	return ptr
}

check_atomic_address_alignment :: proc(x: ^Ast) -> i64 {
	x := unparen_expr(x)
	#partial switch x.kind {
	case Ast_Ident:
		e := entity_of_node(x)
		if e != nil && e.kind == Entity_Variable {
			return max(type_align_of(e.type), e.Variable.custom_align)
		}
	case Ast_SelectorExpr:
		se := &x.SelectorExpr
		pkg := entity_of_node(se.expr)
		if pkg != nil && pkg.kind == Entity_ImportName {
			return check_atomic_address_alignment(se.selector)
		}
		if se.swizzle_count > 0 || se.is_bit_field {
			break
		}
		t := type_deref(se.expr.tav.type)
		sel := lookup_field(t, se.selector.Ident.interned, false)
		if sel.entity == nil || sel.indirect {
			break
		}
		align := type_align_of(t)
		if !is_type_pointer(se.expr.tav.type) {
			align = check_atomic_address_alignment(se.expr)
		}
		offset := type_offset_of_from_selection(t, sel)
		if offset != 0 {
			align = min(align, offset & -offset)
		}
		return align
	case Ast_IndexExpr:
		ie := &x.IndexExpr
		t := base_type(ie.expr.tav.type)
		if t == nil || t.kind != Type_Array {
			break
		}
		align := check_atomic_address_alignment(ie.expr)
		offset := type_size_of(t.Array.elem)
		if ie.index.tav.mode == Addressing_Constant {
			offset *= exact_value_to_i64(AstTypeAndValue_value(&ie.index.tav)^)
		}
		if offset != 0 {
			align = min(align, offset & -offset)
		}
		return align
	}
	return type_align_of(x.tav.type)
}

check_atomic_ptr_argument :: proc(
	operand: ^Operand,
	builtin_name: string,
	elem: ^Type,
	writes: bool,
) -> bool {
	if !is_type_valid_atomic_type(elem) {
		error(
			operand.expr,
			"Only an integer, floating-point, boolean, or pointer can be used as an atomic for '%s'",
			builtin_name,
		)
		return false
	}
	if !target_atomics_are_plain() && !is_type_lock_free(elem) {
		begin_error_block()
		defer end_error_block()
		str := type_to_string(elem)
		error(
			operand.expr,
			"'%s' cannot be used as an atomic for '%s' on this target, as it is not lock-free",
			strings.to_string(str),
			builtin_name,
		)
		gb_string_free(str)
		if build_context.metrics.arch == TargetArch_amd64 &&
		   type_size_of(elem) == 16 {
			error_line(
				"\tSuggestion: A 16 byte atomic needs 'cx16', e.g. with -microarch:x86-64-v2 or later\n",
			)
		}
		return false
	}
	ptr := check_atomic_address_of(operand.expr)
	if ptr == nil {
		return true
	}

	// what is within a #packed struct may be at any address, where an atomic access faults on some targets
	x := unparen_expr(ptr.UnaryExpr.expr)
	for {
		base: ^Ast
		if x.kind == Ast_SelectorExpr {
			base = x.SelectorExpr.expr
		} else if x.kind == Ast_IndexExpr &&
		   is_type_array_like(x.IndexExpr.expr.tav.type) {
			base = x.IndexExpr.expr
		} else {
			break
		}
		t := base_type(type_deref(base.tav.type))
		if t != nil && t.kind == Type_Struct && t.Struct.is_packed {
			str := expr_to_string(ptr.UnaryExpr.expr)
			error(
				operand.expr,
				"'%s' may be misaligned for '%s', as it is within a #packed struct",
				strings.to_string(str),
				builtin_name,
			)
			gb_string_free(str)
			return false
		}
		if is_type_pointer(base.tav.type) {
			break
		}
		x = unparen_expr(base)
	}

	// e.g. a `u32` converted to a `^u64`, which an atomic access faults on, or splits, when misaligned
	align := check_atomic_address_alignment(ptr.UnaryExpr.expr)
	if align < type_size_of(elem) {
		str := expr_to_string(ptr.UnaryExpr.expr)
		type_str := type_to_string(elem)
		error(
			operand.expr,
			"'%s' may be misaligned for '%s' of '%s', as it is only known to be %d byte aligned",
			strings.to_string(str),
			builtin_name,
			strings.to_string(type_str),
			align,
		)
		gb_string_free(type_str)
		gb_string_free(str)
		return false
	}

	// what is within @(rodata) faults when written, which a compare-exchange does even when it fails
	if writes {
		x := unparen_expr(ptr.UnaryExpr.expr)
		for {
			if x.kind == Ast_SelectorExpr {
				pkg := entity_of_node(x.SelectorExpr.expr)
				if pkg != nil && pkg.kind == Entity_ImportName {
					x = x.SelectorExpr.selector
					break
				}
				if is_type_pointer(x.SelectorExpr.expr.tav.type) {
					break
				}
				x = unparen_expr(x.SelectorExpr.expr)
			} else if x.kind == Ast_IndexExpr &&
			   is_type_array_like(x.IndexExpr.expr.tav.type) {
				x = unparen_expr(x.IndexExpr.expr)
			} else {
				break
			}
		}
		e: ^Entity
		if x.kind == Ast_Ident {
			e = entity_of_node(x)
		}
		if e != nil && e.kind == Entity_Variable && e.Variable.is_rodata {
			str := expr_to_string(ptr.UnaryExpr.expr)
			if x == unparen_expr(ptr.UnaryExpr.expr) {
				error(
					operand.expr,
					"'%s' is @(rodata), which faults when written, as '%s' does",
					strings.to_string(str),
					builtin_name,
				)
			} else {
				error(
					operand.expr,
					"'%s' is within @(rodata) '%s', which faults when written, as '%s' does",
					strings.to_string(str),
					e.token.string,
					builtin_name,
				)
			}
			gb_string_free(str)
			return false
		}
	}
	return true
}

check_load_directive :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	type_hint: ^Type,
	err_on_not_found: bool,
) -> LoadDirectiveResult {
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	assert(ce.proc_.kind == Ast_BasicDirective)
	bd := &ce.proc_.BasicDirective
	name := bd.name.string
	assert(name == "load")
	if len(ce.args) != 1 && len(ce.args) != 2 {
		if len(ce.args) == 0 {
			error(ce.close, "'#%s' expects 1 or 2 arguments, got 0", name)
		} else {
			error(
				ce.args[0],
				"'#%s' expects 1 or 2 arguments, got %d",
				name,
				len(ce.args),
			)
		}
		return LoadDirective_Error
	}
	arg := ce.args[0]
	o: Operand
	check_expr(c, &o, arg)
	if o.mode != Addressing_Constant {
		error(arg, "'#%s' expected a constant string argument", name)
		return LoadDirective_Error
	}
	if !is_type_string(o.type) {
		str := type_to_string(o.type)
		error(
			arg,
			"'#%s' expected a constant string, got %s",
			name,
			strings.to_string(str),
		)
		gb_string_free(str)
		return LoadDirective_Error
	}
	original_string: string
	if !exact_value_to_path_string(o.value, &original_string) {
		error(arg, "'#%s' expected a constant string argument", name)
		return LoadDirective_Error
	}
	operand.type = t_u8_slice
	if len(ce.args) == 1 {
		if type_hint != nil && is_valid_type_for_load(type_hint) {
			operand.type = type_hint
		}
	} else if len(ce.args) == 2 {
		arg_type := ce.args[1]
		type_ := check_type(c, arg_type)
		if type_ != nil {
			if is_valid_type_for_load(type_) {
				operand.type = type_
			} else {
				type_str := type_to_string(type_)
				error(
					arg_type,
					"'#%s' invalid type, expected a string, or slice of simple types, got %s",
					name,
					strings.to_string(type_str),
				)
				gb_string_free(type_str)
			}
		}
	} else {
		panic("unreachable")
	}
	operand.mode = Addressing_Constant
	cache: ^LoadFileCache
	if cache_load_file_directive(
		c,
		call,
		original_string,
		err_on_not_found,
		&cache,
		LoadFileTier_Contents,
	) {
		operand.value = exact_value_string(cache.data)
		return LoadDirective_Success
	}
	return LoadDirective_NotFound
}

file_cache_sort_cmp :: proc(x: rawptr, y: rawptr) -> i32 {
	a := (cast(^^LoadFileCache)x)^
	b := (cast(^^LoadFileCache)y)^
	if a == b {
		return 0
	}
	return string_compare(a.path, b.path)
}

load_directory_prefetch_run :: proc(job: ^LoadDirectoryPrefetch) {
	for i := sync.atomic_add(&job.next, 1);
	    i < len(job.files);
	    i = sync.atomic_add(&job.next, 1) {
		load_file_cache_load(job.files[i], LoadFileTier_Contents)
		sync.atomic_add(&job.done, 1)
	}
	if sync.atomic_sub(&job.refs, 1) == 1 {
		delete(job.files)
		free(job, heap_allocator())
	}
}

// NOTE(bill): a directory may hold thousands of files, which are read one at a time otherwise.
// This thread and a few helper tasks take them in turn and this thread only waits for the ones a running helper has taken,
// and the job is freed by whichever of them finishes with it last.
load_directory_prefetch_worker :: proc(data: rawptr) -> i32 {
	load_directory_prefetch_run(cast(^LoadDirectoryPrefetch)data)
	return 0
}

load_directory_prefetch :: proc(info: ^CheckerInfo, list: []FileInfo) {
	FILES_PER_HELPER :: 64
	job := new(LoadDirectoryPrefetch, heap_allocator())
	job.files = make([dynamic]^LoadFileCache, 0, len(list), heap_allocator())
	mutex_lock(&info.load_file_mutex)
	for fi in list {
		if !fi.is_dir {
			append(
				&job.files,
				load_file_cache_find_or_add(info, string_hash_string(fi.fullpath)),
			)
		}
	}
	mutex_unlock(&info.load_file_mutex)
	count := len(job.files)
	helpers := min(
		thread_pool_thread_count(&global_thread_pool) - 1,
		count / FILES_PER_HELPER,
	)
	sync.atomic_store(&job.refs, i32(helpers + 1))
	for i := 0; i < helpers; i += 1 {
		thread_pool_add_task(proc(data: rawptr) -> int {
				return int(load_directory_prefetch_worker(data))
			}, job)
	}
	sync.atomic_add(&job.refs, 1) // NOTE(bill): kept until every file is done
	load_directory_prefetch_run(job)
	for sync.atomic_load(&job.done) < count {
		sync.cpu_relax()
	}
	if sync.atomic_sub(&job.refs, 1) == 1 {
		delete(job.files)
		free(job, heap_allocator())
	}
}

check_load_directory_directive :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	type_hint: ^Type,
	err_on_not_found: bool,
) -> LoadDirectiveResult {
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	assert(ce.proc_.kind == Ast_BasicDirective)
	bd := &ce.proc_.BasicDirective
	name := bd.name.string
	assert(name == "load_directory")

	if len(ce.args) == 0 {
		error(ce.close, "'#%s' expects 1 argument, got 0", name)
		return LoadDirective_Error
	} else if len(ce.args) != 1 {
		error(ce.args[0], "'#%s' expects 1 argument, got %d", name, len(ce.args))
		return LoadDirective_Error
	}
	arg := ce.args[0]
	o: Operand
	check_expr(c, &o, arg)
	if o.mode != Addressing_Constant {
		error(arg, "'#%s' expected a constant string argument", name)
		return LoadDirective_Error
	}
	if !is_type_string(o.type) {
		str := type_to_string(o.type)
		error(
			arg,
			"'#%s' expected a constant string, got %s",
			name,
			strings.to_string(str),
		)
		gb_string_free(str)
		return LoadDirective_Error
	}
	original_string: string
	if !exact_value_to_path_string(o.value, &original_string) {
		error(arg, "'#%s' expected a constant string", name)
		return LoadDirective_Error
	}
	init_core_load_directory_file(c.checker)
	operand.type = t_load_directory_file_slice
	operand.mode = Addressing_Value

	path: string
	base_dir := dir_from_path(get_file_path_string(call.file_id))
	if !determine_path_from_string(
		true,
		call,
		base_dir,
		original_string,
		&path,
	) {
		return LoadDirective_Error
	}
	// NOTE(bill): the map is only locked to find or add the directory's entry which is loaded under its own mutex
	cache: ^LoadDirectoryCache
	mutex_lock(&c.info.load_directory_mutex)
	cache_ptr := string_map_get(&c.info.load_directory_cache, path)
	if cache_ptr != nil {
		cache = cache_ptr^
	} else {
		cache = permanent_alloc_item(LoadDirectoryCache)
		cache.path = path
		string_map_set(&c.info.load_directory_cache, path, cache)
	}
	map_set(&c.info.load_directory_map, call, cache)
	mutex_unlock(&c.info.load_directory_mutex)

	mutex_lock(&cache.mutex)
	defer mutex_unlock(&cache.mutex)
	result := LoadDirective_Success
	if !cache.loaded {
		cache.loaded = true
		list: [dynamic]FileInfo
		rd_err := confine_read_directory(path, &list)
		defer confine_free_directory(&list)
		if len(list) == 1 {
			assert(path != list[0].fullpath)
		}
		#partial switch rd_err {
		case ReadDirectory_InvalidPath:
			error(call, "%s error - invalid path: %s", name, original_string)
			return LoadDirective_NotFound
		case ReadDirectory_NotExists:
			error(call, "%s error - path does not exist: %s", name, original_string)
			return LoadDirective_NotFound
		case ReadDirectory_Permission:
			error(
				call,
				"%s error - unknown error whilst reading path, %s",
				name,
				original_string,
			)
			return LoadDirective_Error
		case ReadDirectory_NotDir:
			error(
				call,
				"%s error - expected a directory, got a file: %s",
				name,
				original_string,
			)
			return LoadDirective_Error
		case ReadDirectory_Empty:
			error(call, "%s error - empty directory: %s", name, original_string)
			return LoadDirective_NotFound
		case ReadDirectory_Unknown:
			error(
				call,
				"%s error - unknown error whilst reading path %s",
				name,
				original_string,
			)
			return LoadDirective_Error
		case ReadDirectory_Outside:
			error(
				call,
				"%s error - path resolves outside the project root and every collection: %s",
				name,
				original_string,
			)
			return LoadDirective_Error
		}
		load_directory_prefetch(c.info, list[:])
		files_to_reserve := len(list) + 1 // always reserve 1
		cache.files = make(
			[dynamic]^LoadFileCache,
			0,
			files_to_reserve,
			heap_allocator(),
		)
		for fi in list {
			file_cache: ^LoadFileCache
			if fi.is_dir {
				continue
			}
			if cache_load_file_directive(
				c,
				call,
				fi.fullpath,
				err_on_not_found,
				&file_cache,
				LoadFileTier_Contents,
			) {
				append(&cache.files, file_cache)
			} else {
				result = LoadDirective_Error
			}
		}
		if result == LoadDirective_Success && len(cache.files) == 0 {
			warning(
				call,
				"%s - directory holds only subdirectories, which are not loaded, so the result is empty: %s",
				name,
				original_string,
			)
		}
		gb_sort(
			raw_data(cache.files),
			len(cache.files),
			size_of(^LoadFileCache),
			file_cache_sort_cmp,
		)
	}
	return result
}

check_hash_kind :: proc(
	c: ^CheckerContext,
	call: ^Ast,
	hash_kind: string,
	data: ^u8,
	data_size: int,
	hash_value: ^u64,
) -> bool {
	assert(call.kind == Ast_CallExpr)
	ce := &call.CallExpr
	assert(ce.proc_.kind == Ast_BasicDirective)
	bd := &ce.proc_.BasicDirective
	name := bd.name.string
	assert(name == "load_hash" || name == "hash")

	supported_hashes := [?]string {
		"adler32",
		"crc32",
		"crc64",
		"fnv32",
		"fnv64",
		"fnv32a",
		"fnv64a",
		"murmur32",
		"murmur64",
	}
	hash_found := false
	for i := 0; i < len(supported_hashes); i += 1 {
		if supported_hashes[i] == hash_kind {
			hash_found = true
			break
		}
	}
	if !hash_found {
		begin_error_block()
		defer end_error_block()
		error(
			ce.proc_,
			"Invalid hash kind passed to `#%s`, got: %s",
			name,
			hash_kind,
		)
		error_line("\tAvailable hash kinds:\n")
		for i := 0; i < len(supported_hashes); i += 1 {
			error_line("\t%s\n", supported_hashes[i])
		}
		return false
	}
	bytes := ([^]u8)(data)[:data_size]
	if hash_kind == "adler32" {
		hash_value^ = u64(hash.adler32(bytes))
	} else if hash_kind == "crc32" {
		hash_value^ = u64(hash.crc32(bytes))
	} else if hash_kind == "crc64" {
		result := ~u64(0)
		for b in bytes {
			entry := u64((result ~ u64(b)) & 0xff) << 56
			for _ in 0 ..< 8 {
				entry =
					(entry << 1) ~ (0x42f0e1eba9ea3693 if (entry >> 63) != 0 else 0)
			}
			result = (result >> 8) ~ entry
		}
		hash_value^ = ~result
	} else if hash_kind == "fnv32" {
		hash_value^ = u64(hash.fnv32(bytes))
	} else if hash_kind == "fnv64" {
		hash_value^ = hash.fnv64(bytes)
	} else if hash_kind == "fnv32a" {
		hash_value^ = u64(hash.fnv32a(bytes))
	} else if hash_kind == "fnv64a" {
		hash_value^ = hash.fnv64a(bytes)
	} else if hash_kind == "murmur32" {
		hash_value^ = u64(hash.murmur32(bytes))
	} else if hash_kind == "murmur64" {
		hash_value^ = hash.murmur64a(bytes)
	} else {
		compiler_error("unhandled hash kind: %s", hash_kind)
	}
	return true
}

define_text_to_number :: proc(text: string, is_float_: ^bool) -> ExactValue {
	s := text
	negative := false
	if len(s) > 0 && (s[0] == '+' || s[0] == '-') {
		negative = s[0] == '-'
		s = s[1:]
	}
	if len(s) == 0 {
		return ExactValue{kind = ExactValue_Invalid}
	}
	t: odin_tokenizer.Tokenizer
	odin_tokenizer.init(&t, s, "-define", nil)
	token := odin_tokenizer.scan(&t)
	if t.error_count != 0 || len(token.text) != len(s) {
		return ExactValue{kind = ExactValue_Invalid}
	}
	if token.kind != .Integer && token.kind != .Float {
		return ExactValue{kind = ExactValue_Invalid}
	}
	kind := Token_Integer
	if token.kind == .Float {
		kind = Token_Float
	}
	v := exact_value_from_basic_literal(kind, token.text)
	if negative {
		v = exact_unary_operator_value(Token_Sub, v, 0, false)
	}
	is_float_^ = token.kind == .Float
	return v
}

check_config_define_value :: proc(
	o: ^Operand,
	arg: ^Ast,
	name: string,
	text: string,
	type: ^Type,
) -> bool {
	o.mode = Addressing_Constant
	o.expr = arg
	o.value = {}

	if is_type_enum(type) {
		enum_type := base_type(type)
		enum_value: ^Entity
		if len(text) > 0 {
			enum_value = scope_lookup_current(
				enum_type.Enum.scope,
				string_interner_insert(text),
			)
		}
		if enum_value == nil ||
		   enum_value.kind != Entity_Constant ||
		   !are_types_identical(enum_value.type, type) {
			begin_error_block()
			defer end_error_block()
			type_str := type_to_string(type)
			error(
				arg,
				"-define:%s=%s does not name a field of '%s' for '#config'",
				name,
				text,
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			check_did_you_mean_type(text, &enum_type.Enum.fields)
			return false
		}
		o.type = enum_value.type
		o.value = enum_value.Constant.value
		return true
	}

	if is_type_string(type) {
		o.type = t_untyped_string
		o.value = exact_value_string(text)
		return true
	}

	if is_type_boolean(type) {
		if text == "true" || text == "false" {
			o.type = t_untyped_bool
			o.value = exact_value_bool(text == "true")
			return true
		}
		type_str := type_to_string(type)
		error(
			arg,
			"-define:%s=%s is not a valid '%s' for '#config', expected 'true' or 'false'",
			name,
			text,
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		return false
	}

	if is_type_numeric(type) {
		is_float := false
		o.value = define_text_to_number(text, &is_float)
		if o.value.kind != ExactValue_Invalid {
			o.type = is_float ? t_untyped_float : t_untyped_integer
			return true
		}
		type_str := type_to_string(type)
		error(
			arg,
			"-define:%s=%s is not a valid '%s' for '#config', expected a number literal",
			name,
			text,
			strings.to_string(type_str),
		)
		gb_string_free(type_str)
		return false
	}

	type_str := type_to_string(type)
	error(
		arg,
		"-define:%s cannot set a '#config' of type '%s', only strings, booleans, numbers and enums can be set",
		name,
		strings.to_string(type_str),
	)
	gb_string_free(type_str)
	return false
}

check_builtin_procedure_directive :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	type_hint: ^Type,
) -> bool {
	if call.kind != Ast_CallExpr {
		fmt.assertf(
			call.kind == Ast_CallExpr,
			"expected '%s' got '%s'",
			ast_strings[Ast_CallExpr],
			ast_strings[call.kind],
		)
	}
	ce := &call.CallExpr
	if ce.proc_.kind != Ast_BasicDirective {
		fmt.assertf(
			ce.proc_.kind == Ast_BasicDirective,
			"expected '%s' got '%s'",
			ast_strings[Ast_BasicDirective],
			ast_strings[ce.proc_.kind],
		)
	}
	bd := &ce.proc_.BasicDirective
	name := bd.name.string
	if name == "location" {
		if len(ce.args) > 1 {
			error(
				ce.args[0],
				"'#location' expects either 0 or 1 arguments, got %d",
				len(ce.args),
			)
		}
		if len(ce.args) > 0 {
			arg := ce.args[0]
			e: ^Entity
			o: Operand
			if arg.kind == Ast_Ident {
				e = check_ident(c, &o, arg, nil, nil, true)
			} else if arg.kind == Ast_SelectorExpr {
				e = check_selector(c, &o, arg, nil)
			}
			if e == nil {
				error(ce.args[0], "'#location' expected a valid entity name")
			}
		}
		init_core_source_code_location(c.checker)
		operand.type = t_source_code_location
		operand.mode = Addressing_Value
	} else if name == "caller_expression" {
		if len(ce.args) > 1 {
			error(
				ce.args[0],
				"'#caller_expression' expects either 0 or 1 arguments, got %d",
				len(ce.args),
			)
		}
		if len(ce.args) > 0 {
			arg := ce.args[0]
			if arg.kind != Ast_Ident {
				error(arg, "'#caller_expression' expected an identifier")
			} else {
				o: Operand
				e := check_ident(c, &o, arg, nil, nil, true)
				if e == nil ||
				   (e.kind != Entity_Procedure && (sync.atomic_load(&e.flags) & EntityFlag_Param) == 0) {
					error(
						arg,
						"'#caller_expression' expected a valid earlier parameter name",
					)
				}
				sync.atomic_store(&arg.Ident.entity, e)
			}
		}
		operand.type = t_string
		operand.mode = Addressing_Value
	} else if name == "exists" {
		if len(ce.args) != 1 {
			error(ce.close, "'#exists' expects 1 argument, got %d", len(ce.args))
			return false
		}
		o: Operand
		check_expr(c, &o, ce.args[0])
		if o.mode != Addressing_Constant || !is_type_string(o.type) {
			error(ce.args[0], "'#exists' expected a constant string argument")
			return false
		}
		operand.type = t_untyped_bool
		operand.mode = Addressing_Constant
		original_string: string
		if !exact_value_to_path_string(o.value, &original_string) {
			error(ce.args[0], "'#exists' expected a constant string argument")
			return false
		}
		cache: ^LoadFileCache
		if cache_load_file_directive(
			c,
			call,
			original_string,
			/* err_on_not_found=*/
			false,
			&cache,
			LoadFileTier_Exists,
		) {
			operand.value = exact_value_bool(cache.exists)
		} else {
			operand.value = exact_value_bool(false)
		}
	} else if name == "load" {
		return(
			check_load_directive(c, operand, call, type_hint, true) ==
			LoadDirective_Success \
		)
	} else if name == "load_directory" {
		return(
			check_load_directory_directive(c, operand, call, type_hint, true) ==
			LoadDirective_Success \
		)
	} else if name == "load_hash" {
		if len(ce.args) != 2 {
			if len(ce.args) == 0 {
				error(ce.close, "'#load_hash' expects 2 argument, got 0")
			} else {
				error(
					ce.args[0],
					"'#load_hash' expects 2 argument, got %d",
					len(ce.args),
				)
			}
			return false
		}
		arg0 := ce.args[0]
		arg1 := ce.args[1]
		o: Operand
		check_expr(c, &o, arg0)
		if o.mode != Addressing_Constant {
			error(arg0, "'#load_hash' expected a constant string argument")
			return false
		}
		if !is_type_string(o.type) {
			str := type_to_string(o.type)
			error(
				arg0,
				"'#load_hash' expected a constant string, got %s",
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		o_hash: Operand
		check_expr(c, &o_hash, arg1)
		if o_hash.mode != Addressing_Constant {
			error(arg1, "'#load_hash' expected a constant string argument")
			return false
		}
		if !is_type_string(o_hash.type) {
			str := type_to_string(o.type)
			error(
				arg1,
				"'#load_hash' expected a constant string, got %s",
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		a := heap_allocator()
		_ = a
		original_string, hash_kind: string
		if !exact_value_to_path_string(o.value, &original_string) {
			error(arg0, "'#load_hash' expected a constant string argument")
			return false
		}
		if !exact_value_to_path_string(o_hash.value, &hash_kind) {
			error(arg1, "'#load_hash' expected a constant string argument")
			return false
		}
		cache: ^LoadFileCache
		if cache_load_file_directive(
			c,
			call,
			original_string,
			true,
			&cache,
			LoadFileTier_Contents,
		) {
			sync.mutex_lock(&cache.mutex)
			defer sync.mutex_unlock(&cache.mutex)
			// TODO(bill): make these procedures fast :P
			hash_value: u64
			hash_value_ptr := string_map_get(&cache.hashes, hash_kind)
			if hash_value_ptr != nil {
				hash_value = hash_value_ptr^
			} else {
				data := raw_data(cache.data)
				file_size := len(cache.data)
				if !check_hash_kind(c, call, hash_kind, data, file_size, &hash_value) {
					return false
				}
				string_map_set(&cache.hashes, hash_kind, hash_value)
			}
			operand.type = t_untyped_integer
			operand.mode = Addressing_Constant
			operand.value = exact_value_u64(hash_value)
			return true
		}
		return false
	} else if name == "hash" {
		if len(ce.args) != 2 {
			if len(ce.args) == 0 {
				error(ce.close, "'#hash' expects 2 argument, got 0")
			} else {
				error(ce.args[0], "'#hash' expects 2 argument, got %d", len(ce.args))
			}
			return false
		}
		arg0 := ce.args[0]
		arg1 := ce.args[1]
		o: Operand
		check_expr(c, &o, arg0)
		if o.mode != Addressing_Constant {
			error(arg0, "'#hash' expected a constant string argument")
			return false
		}
		if !is_type_string(o.type) {
			str := type_to_string(o.type)
			error(
				arg0,
				"'#hash' expected a constant string, got %s",
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		o_hash: Operand
		check_expr(c, &o_hash, arg1)
		if o_hash.mode != Addressing_Constant {
			error(arg1, "'#hash' expected a constant string argument")
			return false
		}
		if !is_type_string(o_hash.type) {
			str := type_to_string(o.type)
			error(
				arg1,
				"'#hash' expected a constant string, got %s",
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		a := heap_allocator()
		_ = a
		original_string, hash_kind: string
		if !exact_value_to_path_string(o.value, &original_string) {
			error(arg0, "'#hash' expected a constant string argument")
			return false
		}
		if !exact_value_to_path_string(o_hash.value, &hash_kind) {
			error(arg1, "'#hash' expected a constant string argument")
			return false
		}
		// TODO: Cache hash values based off of string constant and hash kind?
		hash_value: u64
		if check_hash_kind(
			c,
			call,
			hash_kind,
			raw_data(original_string),
			len(original_string),
			&hash_value,
		) {
			operand.type = t_untyped_integer
			operand.mode = Addressing_Constant
			operand.value = exact_value_u64(hash_value)
			return true
		}
		return false
	} else if name == "assert" {
		if len(ce.args) != 1 && len(ce.args) != 2 {
			error(
				call,
				"'#assert' expects either 1 or 2 arguments, got %d",
				len(ce.args),
			)
			return false
		}
		// operand->type can be nil if the condition is a procedure, for example: #assert(assert())
		// So let's check it before we use it, so we get the same error as if we wrote `#exists(assert())
		if operand.type == nil ||
		   !is_type_boolean(operand.type) ||
		   operand.mode != Addressing_Constant {
			str := expr_to_string(ce.args[0])
			error(call, "'%s' is not a constant boolean", strings.to_string(str))
			gb_string_free(str)
			return false
		}
		if len(ce.args) == 2 {
			arg := unparen_expr(ce.args[1])
			if arg == nil ||
			   arg.kind != Ast_BasicLit ||
			   arg.BasicLit.token.kind != Token_String {
				str := expr_to_string(arg)
				error(call, "'%s' is not a constant string", strings.to_string(str))
				gb_string_free(str)
				return false
			}
		}
		if !operand.value.value_bool {
			begin_error_block()
			defer end_error_block()
			arg1 := expr_to_string(ce.args[0])
			arg2: gbString
			if len(ce.args) == 1 {
				error(call, "Compile time assertion: %s", strings.to_string(arg1))
			} else {
				arg2 = expr_to_string_exact(ce.args[1])
				error(
					call,
					"Compile time assertion: %s (%s)",
					strings.to_string(arg1),
					strings.to_string(arg2),
				)
			}
			if c.proc_name != "" {
				str := type_to_string(c.curr_proc_sig)
				error_line(
					"\tCalled within '%s' :: %s\n",
					c.proc_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
			gb_string_free(arg1)
			if len(ce.args) == 2 {
				gb_string_free(arg2)
			}
		}
		operand.type = t_untyped_bool
		operand.mode = Addressing_Constant
	} else if name == "panic" {
		begin_error_block()
		defer end_error_block()
		if len(ce.args) != 1 {
			error(call, "'#panic' expects 1 argument, got %d", len(ce.args))
			return false
		}
		if !is_type_string(operand.type) || operand.mode != Addressing_Constant {
			str := expr_to_string(ce.args[0])
			error(call, "'%s' is not a constant string", strings.to_string(str))
			gb_string_free(str)
			return false
		}
		if !build_context.ignore_panic {
			error(call, "Compile time panic: %s", operand.value.value_string)
			if c.proc_name != "" {
				str := type_to_string(c.curr_proc_sig)
				error_line(
					"\tCalled within '%s' :: %s\n",
					c.proc_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}
		operand.type = t_invalid
		operand.mode = Addressing_NoValue
	} else if name == "defined" {
		if len(ce.args) != 1 {
			error(call, "'#defined' expects 1 argument, got %d", len(ce.args))
			return false
		}
		arg := unparen_expr(ce.args[0])
		if arg == nil || (arg.kind != Ast_Ident && arg.kind != Ast_SelectorExpr) {
			error(
				call,
				"'#defined' expects an identifier or selector expression, got %s",
				ast_strings[arg.kind],
			)
			return false
		}
		if c.curr_proc_decl == nil {
			error(
				call,
				"'#defined' is only allowed within a procedure, prefer the replacement '#config(NAME, default_value)'",
			)
			return false
		}
		is_defined := check_identifier_exists(c.scope, arg)
		// gb_unused(is_defined);
		operand.type = t_untyped_bool
		operand.mode = Addressing_Constant
		operand.value = exact_value_bool(is_defined)
		// If the arg is a selector expression we don't add it, `-define` only allows identifiers.
		if arg.kind == Ast_Ident {
			defineable: Defineable
			defineable.docs = nil
			defineable.name = arg.Ident.token.string
			defineable.default_value = exact_value_bool(false)
			defineable.pos = arg.Ident.token.pos
			sync.mutex_lock(&c.info.defineables_mutex)
			defer sync.mutex_unlock(&c.info.defineables_mutex)
			append(&c.info.defineables, defineable)
		}
	} else if name == "config" {
		if len(ce.args) != 2 {
			error(call, "'#config' expects 2 arguments, got %d", len(ce.args))
			return false
		}
		arg := unparen_expr(ce.args[0])
		if arg == nil || arg.kind != Ast_Ident {
			error(
				call,
				"'#config' expects an identifier, got %s",
				ast_strings[arg.kind],
			)
			return false
		}
		def_arg := unparen_expr(ce.args[1])
		def: Operand
		check_expr(c, &def, def_arg)
		if def.mode != Addressing_Constant {
			error(def_arg, "'#config' default value must be a constant")
			return false
		}
		name := arg.Ident.token.string
		interned := arg.Ident.interned
		operand.type = def.type
		operand.mode = def.mode
		operand.value = def.value
		text := map_get(
			&build_context.defined_values,
			string_interner_load(interned),
		)
		if text != nil {
			config_value: Operand
			if check_config_define_value(&config_value, arg, name, text^, def.type) {
				label := gb_string_make(heap_allocator(), "")
				label = gb_string_append_fmt(label, "from -define:%s=%s", name, text^)
				set_caret_label(cstring(raw_data(label.buf)))
				check_assignment(c, &config_value, def.type, "#config")
				set_caret_label(nil)
				gb_string_free(label)
				if config_value.mode != Addressing_Invalid {
					operand.type = config_value.type
					operand.mode = config_value.mode
					operand.value = config_value.value
				}
			}
		}
		defineable: Defineable
		defineable.docs = nil
		defineable.name = name
		defineable.default_value = def.value
		defineable.pos = arg.Ident.token.pos
		if c.decl != nil {
			defineable.docs = c.decl.docs
		}
		poly_dep_capture_unreplayable(c)
		sync.mutex_lock(&c.info.defineables_mutex)
		defer sync.mutex_unlock(&c.info.defineables_mutex)
		append(&c.info.defineables, defineable)
	} else {
		error(call, "Unknown directive call: #%s", name)
	}
	return true
}

check_builtin_procedure :: proc(
	c: ^CheckerContext,
	operand: ^Operand,
	call: ^Ast,
	id: i32,
	type_hint: ^Type,
) -> bool {
	ce := &call.CallExpr
	fmt.assertf(
		call.kind == Ast_CallExpr,
		"expected '%s' got '%s'",
		ast_strings[Ast_CallExpr],
		ast_strings[call.kind],
	)
	if ce.inlining != ProcInlining_none {
		error(call, "Inlining operators are not allowed on built-in procedures")
	}

	bp := &builtin_procs[id]
	{
		err: cstring
		if len(ce.args) < bp.arg_count {
			err = "Too few"
		} else if len(ce.args) > bp.arg_count && !bp.variadic {
			err = "Too many"
		}

		if err != nil {
			expr := expr_to_string(ce.proc_)
			error(
				ce.close,
				"%s arguments for '%s', expected %d, got %d",
				err,
				strings.to_string(expr),
				bp.arg_count,
				len(ce.args),
			)
			gb_string_free(expr)
			return false
		}
	}

	#partial switch BuiltinProcId(id) {
	case BuiltinProc_size_of,
	     BuiltinProc_align_of,
	     BuiltinProc_offset_of,
	     BuiltinProc_offset_of_by_string,
	     BuiltinProc_type_info_of,
	     BuiltinProc_typeid_of,
	     BuiltinProc_len,
	     BuiltinProc_cap,
	     BuiltinProc_min,
	     BuiltinProc_max,
	     BuiltinProc_clamp,
	     BuiltinProc_type_is_subtype_of,
	     BuiltinProc_type_is_superset_of,
	     BuiltinProc_objc_send,
	     BuiltinProc_objc_find_selector,
	     BuiltinProc_objc_find_class,
	     BuiltinProc_objc_register_selector,
	     BuiltinProc_objc_register_class,
	     BuiltinProc_atomic_type_is_lock_free,
	     BuiltinProc_has_target_feature,
	     BuiltinProc_procedure_of,
	     BuiltinProc_simd_indices:
	// NOTE(bill): The first arg may be a Type, this will be checked case by case

	case BuiltinProc_atomic_thread_fence, BuiltinProc_atomic_signal_fence:
	// NOTE(bill): first type will require a type hint

	case BuiltinProc_DIRECTIVE:
		bd := &ce.proc_.BasicDirective
		fmt.assertf(
			ce.proc_.kind == Ast_BasicDirective,
			"expected '%s' got '%s'",
			ast_strings[Ast_BasicDirective],
			ast_strings[ce.proc_.kind],
		)
		name := bd.name.string
		if name == "defined" {
			break
		}
		if name == "config" {
			break
		}
		/*fallthrough*/
		fallthrough
	case:
		if i32(BuiltinProc__type_begin) < id && id < i32(BuiltinProc__type_end) {
			check_expr_or_type(c, operand, ce.args[0], nil)
		} else if len(ce.args) > 0 {
			check_multi_expr(c, operand, ce.args[0])
		}
	}

	builtin_name := builtin_procs[id].name

	if len(ce.args) > 0 {
		if ce.args[0].kind == Ast_FieldValue {
			#partial switch BuiltinProcId(id) {
			case BuiltinProc_soa_zip, BuiltinProc_quaternion:
			// okay
			case:
				error(
					call,
					"'field = value' calling is not allowed on built-in procedures",
				)
				return false
			}
		}
	}

	if i32(BuiltinProc__simd_begin) < id && id < i32(BuiltinProc__simd_end) {
		ok := check_builtin_simd_operation(c, operand, call, id, type_hint)
		if !ok {
			operand.type = t_invalid
			operand.mode = Addressing_Value
			operand.value = {}
		}
		operand.expr = call
		return ok
	}

	if i32(BuiltinProc__atomic_begin) < id && id < i32(BuiltinProc__atomic_end) {
		if build_context.metrics.arch == TargetArch_riscv64 {
			if !check_target_feature_is_enabled("a", nil) {
				error(
					call,
					"missing required target feature \"a\" for atomics, enable it by setting a different -microarch or explicitly adding it through -target-features",
				)
			}
		}
	}

	#partial switch BuiltinProcId(id) {
	case:
		fmt.panicf("Implement built-in procedure: %s", builtin_name)

	case BuiltinProc_objc_send,
	     BuiltinProc_objc_find_selector,
	     BuiltinProc_objc_find_class,
	     BuiltinProc_objc_register_selector,
	     BuiltinProc_objc_register_class,
	     BuiltinProc_objc_ivar_get,
	     BuiltinProc_objc_block,
	     BuiltinProc_objc_super:
		return check_builtin_objc_procedure(c, operand, call, id, type_hint)

	case BuiltinProc_c_va_start,
	     BuiltinProc_c_va_end,
	     BuiltinProc_c_va_copy,
	     BuiltinProc_c_va_arg:
		return check_builtin_c_procedure(c, operand, call, id, type_hint)

	case BuiltinProc___entry_point:
		operand.mode = Addressing_NoValue
		operand.type = nil
		mpsc_enqueue(&c.info.intrinsics_entry_point_usage, call)

	case BuiltinProc_DIRECTIVE:
		return check_builtin_procedure_directive(c, operand, call, type_hint)

	case BuiltinProc_len, BuiltinProc_cap:
		// len :: proc(Type) -> int
		// cap :: proc(Type) -> int
		check_expr_or_type(c, operand, ce.args[0], nil)
		if operand.mode == Addressing_Invalid {
			return false
		}

		op_type := type_deref(operand.type)
		type := t_int
		if type_hint != nil {
			bt := type_hint
			// bt = base_type(bt);
			if bt == t_int {
				type = type_hint
			} else if bt == t_uint {
				type = type_hint
			}
		}

		mode := Addressing_Invalid
		value: ExactValue
		if is_type_string(op_type) && BuiltinProcId(id) == BuiltinProc_len {
			if operand.mode == Addressing_Constant {
				mode = Addressing_Constant

				if operand.value.kind == ExactValue_String {
					str := operand.value.value_string
					value = exact_value_i64(i64(len(str)))
				} else if operand.value.kind == ExactValue_String16 {
					str := operand.value.value_string16
					value = exact_value_i64(i64(str.len))
				} else {
					fmt.panicf("Unhandled value kind: %d", i32(operand.value.kind))
				}
				type = t_untyped_integer
			} else {
				mode = Addressing_Value
				if is_type_cstring(op_type) {
					add_package_dependency(c, "runtime", "cstring_len")
				} else if is_type_cstring16(op_type) {
					add_package_dependency(c, "runtime", "cstring16_len")
				}
			}
		} else if is_type_array(op_type) {
			at := core_type(op_type)
			mode = Addressing_Constant
			value = exact_value_i64(at.Array.count)
			type = t_untyped_integer
		} else if is_type_fixed_capacity_dynamic_array(op_type) {
			at := core_type(op_type)
			if BuiltinProcId(id) == BuiltinProc_cap {
				mode = Addressing_Constant
				value = exact_value_i64(at.FixedCapacityDynamicArray.capacity)
				type = t_untyped_integer
			} else {
				assert(BuiltinProcId(id) == BuiltinProc_len)
				mode = Addressing_Value
			}
		} else if is_type_enumerated_array(op_type) &&
		   BuiltinProcId(id) == BuiltinProc_len {
			at := core_type(op_type)
			mode = Addressing_Constant
			value = exact_value_i64(at.EnumeratedArray.count)
			type = t_untyped_integer
		} else if is_type_slice(op_type) && BuiltinProcId(id) == BuiltinProc_len {
			mode = Addressing_Value
		} else if is_type_dynamic_array(op_type) {
			mode = Addressing_Value
		} else if is_type_map(op_type) {
			mode = Addressing_Value
		} else if operand.mode == Addressing_Type && is_type_enum(op_type) {
			bt := base_type(op_type)
			mode = Addressing_Constant
			type = t_untyped_integer
			if BuiltinProcId(id) == BuiltinProc_len {
				value = exact_value_i64(i64(len(bt.Enum.fields)))
			} else {
				assert(BuiltinProcId(id) == BuiltinProc_cap)
				value = exact_value_sub(bt.Enum.max_value^, bt.Enum.min_value^)
				value = exact_value_increment_one(value)
			}
		} else if is_type_struct(op_type) {
			bt := base_type(op_type)
			constant_cap :=
				bt.Struct.soa_kind == StructSoa_FixedCapacityDynamic &&
				BuiltinProcId(id) == BuiltinProc_cap
			if bt.Struct.soa_kind == StructSoa_Fixed || constant_cap {
				mode = Addressing_Constant
				value = exact_value_i64(i64(bt.Struct.soa_count))
				type = t_untyped_integer
			} else if (bt.Struct.soa_kind == StructSoa_Slice &&
				   BuiltinProcId(id) == BuiltinProc_len) ||
			   bt.Struct.soa_kind == StructSoa_Dynamic ||
			   bt.Struct.soa_kind == StructSoa_FixedCapacityDynamic {
				mode = Addressing_Value
			}
		} else if is_type_simd_vector(op_type) {
			bt := base_type(op_type)
			mode = Addressing_Constant
			value = exact_value_i64(bt.SimdVector.count)
			type = t_untyped_integer
		}
		if operand.mode == Addressing_Type && mode != Addressing_Constant {
			mode = Addressing_Invalid
		}

		if mode == Addressing_Invalid {
			t := type_to_string(operand.type)
			if is_type_bit_set(op_type) && BuiltinProcId(id) == BuiltinProc_len {
				error(
					call,
					"'%s' is not supported for '%s', did you mean 'card'?",
					builtin_name,
					strings.to_string(t),
				)
			} else {
				error(
					call,
					"'%s' is not supported for '%s'",
					builtin_name,
					strings.to_string(t),
				)
			}
			return false
		}

		operand.mode = mode
		operand.value = value
		operand.type = type

	case BuiltinProc_size_of:
		// size_of :: proc(Type or expr) -> untyped int
		if ce.args[0].kind == Ast_UnaryExpr {
			arg := &ce.args[0].UnaryExpr
			fmt.assertf(
				ce.args[0].kind == Ast_UnaryExpr,
				"expected '%s' got '%s'",
				ast_strings[Ast_UnaryExpr],
				ast_strings[ce.args[0].kind],
			)
			if arg.op.kind == Token_And {
				begin_error_block()
				defer end_error_block()

				warning(
					ce.args[0],
					"'size_of(&x)' returns the size of a pointer, not the size of x",
				)
				error_line(
					"\tSuggestion: Use 'size_of(rawptr)' if you want the size of the pointer",
				)
			}
		}

		o: Operand
		check_expr_or_type(c, &o, ce.args[0], nil)
		if o.mode == Addressing_Invalid {
			return false
		}
		t := o.type
		if t == nil || t == t_invalid {
			error(ce.args[0], "Invalid argument for 'size_of'")
			return false
		}
		t = default_type(t)

		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(type_size_of(t))
		operand.type = t_untyped_integer

	case BuiltinProc_align_of:
		// align_of :: proc(Type or expr) -> untyped int
		o: Operand
		check_expr_or_type(c, &o, ce.args[0], nil)
		if o.mode == Addressing_Invalid {
			return false
		}
		t := o.type
		if t == nil || t == t_invalid {
			error(ce.args[0], "Invalid argument for 'align_of'")
			return false
		}
		t = default_type(t)

		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(type_align_of(t))
		operand.type = t_untyped_integer

	case BuiltinProc_offset_of:
		// offset_of :: proc(value.field) -> uintptr
		// offset_of :: proc(Type, field) -> uintptr

		type: ^Type
		field_arg: ^Ast

		if len(ce.args) == 1 {
			arg0 := unparen_expr(ce.args[0])
			if arg0.kind != Ast_SelectorExpr {
				x := expr_to_string(arg0)
				error(
					ce.args[0],
					"Invalid expression for '%s', '%s' is not a selector expression",
					builtin_name,
					strings.to_string(x),
				)
				gb_string_free(x)
				return false
			}

			se := &arg0.SelectorExpr
			fmt.assertf(
				arg0.kind == Ast_SelectorExpr,
				"expected '%s' got '%s'",
				ast_strings[Ast_SelectorExpr],
				ast_strings[arg0.kind],
			)
			if unparen_expr(se.expr).kind == Ast_SelectorExpr {
				x := expr_to_string(arg0)
				error(
					ce.args[0],
					"Chained expressions are not allowed for '%s', got '%s' ",
					builtin_name,
					strings.to_string(x),
				)
				gb_string_free(x)
				return false

			}

			x: Operand
			check_expr(c, &x, se.expr)
			if x.mode == Addressing_Invalid {
				return false
			}
			type = type_deref(x.type)

			bt := base_type(type)
			if bt == nil || bt == t_invalid {
				error(ce.args[0], "Expected a type for '%s'", builtin_name)
				return false
			}

			field_arg = unparen_expr(se.selector)
		} else if len(ce.args) == 2 {
			type = check_type(c, ce.args[0])
			bt := base_type(type)
			if bt == nil || bt == t_invalid {
				error(ce.args[0], "Expected a type for '%s'", builtin_name)
				return false
			}

			field_arg = unparen_expr(ce.args[1])
		} else {
			error(
				ce.args[0],
				"Expected either 1 or 2 arguments to '%s', in the format of '%s(Type, field)', '%s(value.field)'",
				builtin_name,
				builtin_name,
				builtin_name,
			)
			return false
		}
		assert(type != nil)

		field_name: InternedString

		if field_arg == nil {
			error(call, "Expected an identifier for field argument")
			return false
		}

		if field_arg.kind == Ast_Ident {
			field_name = field_arg.Ident.interned
		}
		if field_name.value == 0 {
			error(field_arg, "Expected an identifier for field argument")
			return false
		}

		if is_type_array(type) || is_type_bit_field(type) {
			t := type_to_string(type)
			error(
				field_arg,
				"Expected a struct type for '%s', got '%s'",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		bt := base_type(type)
		if bt.kind == Type_Struct && bt.Struct.scope != nil {
			if is_type_polymorphic(bt) {
				t := type_to_string(type)
				error(
					field_arg,
					"Cannot use '%s' on an unspecialized polymorphic struct type, got '%s'",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			} else if len(bt.Struct.fields) == 0 && bt.Struct.node == nil {
				t := type_to_string(type)
				error(
					field_arg,
					"Cannot use '%s' on incomplete struct declaration, got '%s'",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}
		}

		sel := lookup_field(type, field_name, false)
		if sel.entity == nil {
			begin_error_block()
			defer end_error_block()
			type_str := type_to_string_shorthand(type)
			error(
				ce.args[0],
				"'%s' has no field named '%s'",
				strings.to_string(type_str),
				string_interner_load_cstring(field_name),
			)
			gb_string_free(type_str)

			bt := base_type(type)
			if bt.kind == Type_Struct {
				check_did_you_mean_type(
					string_interner_load(field_name),
					bt.Struct.fields,
				)
			}
			return false
		}
		if sel.indirect {
			type_str := type_to_string_shorthand(type)
			error(
				ce.args[0],
				"Field '%s' is embedded via a pointer in '%s'",
				string_interner_load_cstring(field_name),
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}
		add_semantic_ident(c.info, field_arg, sel.entity, false)

		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(type_offset_of_from_selection(type, sel))
		operand.type = t_uintptr

	case BuiltinProc_offset_of_by_string:
		// offset_of_by_string :: proc(Type, string) -> uintptr

		type: ^Type
		field_arg: ^Ast

		if len(ce.args) == 2 {
			type = check_type(c, ce.args[0])
			bt := base_type(type)
			if bt == nil || bt == t_invalid {
				error(ce.args[0], "Expected a type for '%s'", builtin_name)
				return false
			}

			field_arg = unparen_expr(ce.args[1])
		} else {
			error(
				ce.args[0],
				"Expected either 2 arguments to '%s', in the format of '%s(Type, field)'",
				builtin_name,
				builtin_name,
			)
			return false
		}
		assert(type != nil)

		field_name: InternedString

		if field_arg == nil {
			error(call, "Expected a constant (not-empty) string for field argument")
			return false
		}

		x: Operand
		check_expr(c, &x, field_arg)
		if x.mode == Addressing_Constant && x.value.kind == ExactValue_String {
			field_name = string_interner_insert(x.value.value_string)
		}
		if field_name.value == 0 {
			error(
				field_arg,
				"Expected a constant (non-empty) string for field argument",
			)
			return false
		}

		if is_type_array(type) {
			t := type_to_string(type)
			error(
				field_arg,
				"Invalid a struct type for '%s', got '%s'",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		sel := lookup_field(type, field_name, false)
		if sel.entity == nil {
			begin_error_block()
			defer end_error_block()
			type_str := type_to_string_shorthand(type)
			error(
				ce.args[0],
				"'%s' has no field named '%s'",
				strings.to_string(type_str),
				string_interner_load_cstring(field_name),
			)
			gb_string_free(type_str)

			bt := base_type(type)
			if bt.kind == Type_Struct {
				check_did_you_mean_type(
					string_interner_load(field_name),
					bt.Struct.fields,
				)
			}
			return false
		}
		if sel.indirect {
			type_str := type_to_string_shorthand(type)
			error(
				ce.args[0],
				"Field '%s' is embedded via a pointer in '%s'",
				string_interner_load(field_name),
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(type_offset_of_from_selection(type, sel))
		operand.type = t_uintptr

	case BuiltinProc_type_of:
		// type_of :: proc(val: Type) -> type(Type)
		expr := ce.args[0]
		o: Operand
		check_expr_or_type(c, &o, expr, nil)

		// check_assignment(c, operand, nullptr, str_lit("argument of 'type_of'"));
		if o.mode == Addressing_Builtin {
			error(o.expr, "'type_of' of a built-in procedure cannot be determined")
			return false
		}
		if o.mode == Addressing_Invalid {
			e := entity_of_node(expr)
			if e != nil &&
			   sync.atomic_load(&e.state) == EntityState_InProgress &&
			   e.type == nil {
				s := expr_to_string(expr)
				error(
					expr,
					"Invalid cyclic type usage from 'type_of', got '%s'",
					strings.to_string(s),
				)
				gb_string_free(s)
			}
			return false
		}
		if o.type == nil || o.type == t_invalid || is_type_asm_proc(o.type) {
			error(o.expr, "Invalid argument to 'type_of'")
			return false
		}

		if is_type_untyped(o.type) {
			t := type_to_string(o.type)
			error(
				o.expr,
				"'type_of' of %s cannot be determined",
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		// NOTE(bill): Prevent type cycles for procedure declarations
		if c.curr_proc_sig == o.type {
			s := expr_to_string(o.expr)
			error(
				o.expr,
				"Invalid cyclic type usage from 'type_of', got '%s'",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if is_type_polymorphic(o.type) {
			error(o.expr, "'type_of' of polymorphic type cannot be determined")
			return false
		}
		operand.mode = Addressing_Type
		operand.type = o.type

	case BuiltinProc_type_info_of:
		// type_info_of :: proc(Type) -> ^Type_Info
		if sync.atomic_load(&c.scope.flags) & ScopeFlag_Global != 0 {
			compiler_error(
				"'type_info_of' Cannot be declared within the runtime package due to how the internals of the compiler works",
			)
		}
		if build_context.no_rtti {
			error(call, "'%s' has been disallowed", builtin_name)
			return false
		}

		// NOTE(bill): The type information may not be setup yet
		init_core_type_info(c.checker)
		expr := ce.args[0]
		o: Operand
		check_expr_or_type(c, &o, expr, nil)
		if o.mode == Addressing_Invalid {
			return false
		}
		t := o.type
		if t == nil ||
		   t == t_invalid ||
		   is_type_asm_proc(o.type) ||
		   is_type_polymorphic(t) {
			if is_type_polymorphic(t) {
				error(
					ce.args[0],
					"Invalid argument for '%s', unspecialized polymorphic type",
					builtin_name,
				)
			} else {
				error(ce.args[0], "Invalid argument for '%s'", builtin_name)
			}
			return false
		}
		t = default_type(t)

		add_type_info_type(c, t)
		assert(t_type_info_ptr != nil)
		add_type_info_type(c, t_type_info_ptr)

		if is_operand_value(o) && is_type_typeid(t) {
			add_package_dependency(c, "runtime", "__type_info_of")
		} else if o.mode != Addressing_Type {
			error(expr, "Expected a type or typeid for '%s'", builtin_name)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_type_info_ptr

	case BuiltinProc_typeid_of:
		// typeid_of :: proc(Type) -> typeid
		if sync.atomic_load(&c.scope.flags) & ScopeFlag_Global != 0 {
			compiler_error(
				"'typeid_of' Cannot be declared within the runtime package due to how the internals of the compiler works",
			)
		}
		if build_context.no_rtti {
			error(call, "'%s' has been disallowed", builtin_name)
			return false
		}

		// NOTE(bill): The type information may not be setup yet
		init_core_type_info(c.checker)
		expr := ce.args[0]
		o: Operand
		check_expr_or_type(c, &o, expr, nil)
		if o.mode == Addressing_Invalid {
			return false
		}
		t := o.type
		if t == nil ||
		   t == t_invalid ||
		   is_type_asm_proc(t) ||
		   is_type_polymorphic(t) {
			error(ce.args[0], "Invalid argument for '%s'", builtin_name)
			return false
		}
		t = default_type(t)

		add_type_info_type(c, t)

		if o.mode != Addressing_Type {
			error(expr, "Expected a type for '%s'", builtin_name)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_typeid
		operand.value = exact_value_typeid(t)

	case BuiltinProc_swizzle:
		// swizzle :: proc(v: [N]T, ..int) -> [M]T
		if operand.type == nil {
			return false
		}

		original_type := operand.type
		type := base_type(original_type)
		max_count: i64
		elem_type: ^Type

		if !is_type_array(type) && !is_type_simd_vector(type) {
			type_str := type_to_string(operand.type)
			error(
				call,
				"'swizzle' is only allowed on an array or #simd vector, got '%s'",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}
		if type.kind == Type_Array {
			max_count = type.Array.count
			elem_type = type.Array.elem
		} else if type.kind == Type_SimdVector {
			max_count = type.SimdVector.count
			elem_type = type.SimdVector.elem
		}

		arg_count: i64
		for i in 0 ..< len(ce.args) {
			if i == 0 {
				continue
			}
			arg := ce.args[i]
			op: Operand
			check_expr(c, &op, arg)
			if op.mode == Addressing_Invalid {
				return false
			}
			arg_type := base_type(op.type)
			if !is_type_integer(arg_type) || op.mode != Addressing_Constant {
				error(op.expr, "Indices to 'swizzle' must be constant integers")
				return false
			}

			if big_int_is_neg(&op.value.value_integer) {
				error(op.expr, "Negative 'swizzle' index")
				return false
			}

			mc: BigInt
			big_int_from_i64(&mc, max_count)
			if big_int_cmp(&mc, &op.value.value_integer) <= 0 {
				error(op.expr, "'swizzle' index exceeds length")
				return false
			}

			arg_count += 1
		}

		// No upper bound on the index count
		if arg_count < 2 {
			error(call, "Not enough 'swizzle' indices, %d < 2", arg_count)
			return false
		}

		if type.kind == Type_Array {
			if operand.mode == Addressing_Variable {
				operand.mode = Addressing_SwizzleVariable
			} else {
				operand.mode = Addressing_SwizzleValue
			}
		} else {
			operand.mode = Addressing_Value
		}

		if is_type_simd_vector(type) && !bits.is_power_of_two(arg_count) {
			error(
				call,
				"'swizzle' with a #simd vector must have a power of two arguments, got %d",
				arg_count,
			)
			return false
		}

		if is_type_simd_vector(type) && arg_count > SIMD_ELEMENT_COUNT_MAX {
			error(
				call,
				"'swizzle' constructs a #simd vector beyond the maximum element count of %d, got %d",
				SIMD_ELEMENT_COUNT_MAX,
				arg_count,
			)
			return false
		}

		operand.type = determine_swizzle_array_type(
			original_type,
			type_hint,
			int(arg_count),
		)

	case BuiltinProc_complex:
		// complex :: proc(real, imag: float_type) -> complex_type
		x := operand^
		y: Operand

		// NOTE(bill): Invalid will be the default till fixed
		operand.type = t_invalid
		operand.mode = Addressing_Invalid

		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}

		convert_to_typed(c, &x, y.type)
		if x.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
			x.value = exact_value_to_float(x.value)
			y.value = exact_value_to_float(y.value)
			if is_type_numeric(x.type) && x.value.kind == ExactValue_Float {
				x.type = t_untyped_float
			}
			if is_type_numeric(y.type) && y.value.kind == ExactValue_Float {
				y.type = t_untyped_float
			}
		}

		if !are_types_identical(x.type, y.type) {
			tx := type_to_string(x.type)
			ty := type_to_string(y.type)
			error(
				call,
				"Mismatched types to 'complex', '%s' vs '%s'",
				strings.to_string(tx),
				strings.to_string(ty),
			)
			gb_string_free(ty)
			gb_string_free(tx)
			return false
		}

		if !is_type_float(x.type) {
			s := type_to_string(x.type)
			error(
				call,
				"Arguments have type '%s', expected a floating point",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		if is_type_endian_specific(x.type) {
			s := type_to_string(x.type)
			error(
				call,
				"Arguments with a specified endian are not allow, expected a normal floating point, got '%s'",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if x.mode == Addressing_Constant && y.mode == Addressing_Constant {
			r := exact_value_to_float(x.value).value_float
			i := exact_value_to_float(y.value).value_float
			operand.value = exact_value_complex(r, i)
			operand.mode = Addressing_Constant
		} else {
			operand.mode = Addressing_Value
		}

		kind := core_type(x.type).Basic.kind
		#partial switch kind {
		case Basic_f16:
			operand.type = t_complex32
		case Basic_f32:
			operand.type = t_complex64
		case Basic_f64:
			operand.type = t_complex128
		case Basic_UntypedFloat:
			operand.type = t_untyped_complex
		case:
			panic("Invalid type")
		}

		// Only a complex hint of the same element type, or context-typing an untyped constant.
		// Castability is the rule for a conversion the programmer wrote; used here it adopted any
		// castable hint, which silently narrowed f64 to f32 and left the value with no element type
		// at all when the hint was `any` or a union
		if type_hint != nil &&
		   is_type_complex(type_hint) &&
		   (is_type_untyped(operand.type) ||
				   are_types_identical(
					   core_type(operand.type),
					   core_type(type_hint),
				   )) {
			operand.type = type_hint
		}

	case BuiltinProc_quaternion:
		first_is_field_value := ce.args[0].kind == Ast_FieldValue

		fail := false
		for arg in ce.args {
			mix := false
			if first_is_field_value {
				mix = arg.kind != Ast_FieldValue
			} else {
				mix = arg.kind == Ast_FieldValue
			}
			if mix {
				error(
					arg,
					"Mixture of 'field = value' and value elements in the procedure call '%s' is not allowed",
					builtin_name,
				)
				fail = true
				break
			}
		}

		if fail {
			operand.type = t_untyped_quaternion
			operand.mode = Addressing_Constant
			operand.value = exact_value_quaternion(0.0, 0.0, 0.0, 0.0)
			break
		}

		// quaternion :: proc(imag, jmag, kmag, real: float_type) -> complex_type
		xyzw: [4]Operand

		// NOTE(bill): Invalid will be the default till fixed
		operand.type = t_invalid
		operand.mode = Addressing_Invalid

		if first_is_field_value {
			fields_set: [4]u32 // 0 unset, 1 xyzw, 2 real/etc

			refs := [4]^Operand{&xyzw[0], &xyzw[1], &xyzw[2], &xyzw[3]}

			for i: i32 = 0; i < 4; i += 1 {
				index: i32 = -1
				o: Operand
				ok := check_field(c, &o, ce.args[i], &index, &fields_set, builtin_name)
				if !ok || index < 0 {
					return false
				}
				refs[index]^ = o
			}

			for i: i32 = 0; i < 4; i += 1 {
				assert(fields_set[i] != 0)
			}
			for i: i32 = 1; i < 4; i += 1 {
				if fields_set[i] != fields_set[i - 1] {
					error(
						call,
						"Mixture of xyzw and real/etc is not allowed with '%s'",
						builtin_name,
					)
					break
				}
			}

			check_field :: proc(
				c: ^CheckerContext,
				o: ^Operand,
				arg: ^Ast,
				index: ^i32,
				fields_set: ^[4]u32,
				builtin_name: string,
			) -> bool {
				index^ = -1

				field := &arg.FieldValue
				fmt.assertf(
					arg.kind == Ast_FieldValue,
					"expected '%s' got '%s'",
					ast_strings[Ast_FieldValue],
					ast_strings[arg.kind],
				)
				name: string
				if field.field.kind == Ast_Ident {
					name = field.field.Ident.token.string
				} else {
					error(field.field, "Expected an identifier for field argument")
					return false
				}

				style: u32

				if name == "x" {
					index^ = 0
					style = 1
				} else if name == "y" {
					index^ = 1
					style = 1
				} else if name == "z" {
					index^ = 2
					style = 1
				} else if name == "w" {
					index^ = 3
					style = 1
				} else if name == "imag" {
					index^ = 0
					style = 2
				} else if name == "jmag" {
					index^ = 1
					style = 2
				} else if name == "kmag" {
					index^ = 2
					style = 2
				} else if name == "real" {
					index^ = 3
					style = 2
				} else {
					error(
						field.field,
						"Unknown name for '%s', expected (w, x, y, z; or real, imag, jmag, kmag), got '%s'",
						builtin_name,
						name,
					)
					return false
				}

				if fields_set[index^] != 0 {
					error(field.field, "Previously assigned field: '%s'", name)
					return false
				}
				fields_set[index^] = style

				check_expr(c, o, field.value)
				return o.mode != Addressing_Invalid
			}
		} else {
			error(
				call,
				"'%s' requires that all arguments are named (w, x, y, z; or real, imag, jmag, kmag)",
				builtin_name,
			)

			for i: i32 = 0; i < 4; i += 1 {
				check_expr(c, &xyzw[i], ce.args[i])
				if xyzw[i].mode == Addressing_Invalid {
					return false
				}
			}
		}

		// The first typed value found, if any exist, will dictate the type for all untyped values.
		for i: u32 = 0; i < 4; i += 1 {
			if is_type_typed(xyzw[i].type) {
				for j: u32 = 0; j < 4; j += 1 {
					// `convert_to_typed` should check if it is typed already.
					convert_to_typed(c, &xyzw[j], xyzw[i].type)
					if xyzw[j].mode == Addressing_Invalid {
						return false
					}
				}
				break
			}
		}
		if xyzw[0].mode == Addressing_Constant &&
		   xyzw[1].mode == Addressing_Constant &&
		   xyzw[2].mode == Addressing_Constant &&
		   xyzw[3].mode == Addressing_Constant {
			for i: i32 = 0; i < 4; i += 1 {
				xyzw[i].value = exact_value_to_float(xyzw[i].value)
			}
			for i: i32 = 0; i < 4; i += 1 {
				if is_type_numeric(xyzw[i].type) &&
				   xyzw[i].value.kind == ExactValue_Float {
					xyzw[i].type = t_untyped_float
				}
			}
		}

		if !(are_types_identical(xyzw[0].type, xyzw[1].type) &&
			   are_types_identical(xyzw[0].type, xyzw[2].type) &&
			   are_types_identical(xyzw[0].type, xyzw[3].type)) {
			tx := type_to_string(xyzw[0].type)
			ty := type_to_string(xyzw[1].type)
			tz := type_to_string(xyzw[2].type)
			tw := type_to_string(xyzw[3].type)
			error(
				call,
				"Mismatched types to 'quaternion', 'w=%s' vs 'x=%s' vs 'y=%s' vs 'z=%s'",
				strings.to_string(tw),
				strings.to_string(tx),
				strings.to_string(ty),
				strings.to_string(tz),
			)
			gb_string_free(tw)
			gb_string_free(tz)
			gb_string_free(ty)
			gb_string_free(tx)
			return false
		}

		if !is_type_float(xyzw[0].type) {
			s := type_to_string(xyzw[0].type)
			error(
				call,
				"Arguments have type '%s', expected a floating point",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		if is_type_endian_specific(xyzw[0].type) {
			s := type_to_string(xyzw[0].type)
			error(
				call,
				"Arguments with a specified endian are not allow, expected a normal floating point, got '%s'",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		operand.mode = Addressing_Value

		if xyzw[0].mode == Addressing_Constant &&
		   xyzw[1].mode == Addressing_Constant &&
		   xyzw[2].mode == Addressing_Constant &&
		   xyzw[3].mode == Addressing_Constant {
			r := exact_value_to_float(xyzw[3].value).value_float
			i := exact_value_to_float(xyzw[0].value).value_float
			j := exact_value_to_float(xyzw[1].value).value_float
			k := exact_value_to_float(xyzw[2].value).value_float
			operand.value = exact_value_quaternion(r, i, j, k)
			operand.mode = Addressing_Constant
		}

		kind := core_type(xyzw[0].type).Basic.kind
		#partial switch kind {
		case Basic_f16:
			operand.type = t_quaternion64
		case Basic_f32:
			operand.type = t_quaternion128
		case Basic_f64:
			operand.type = t_quaternion256
		case Basic_UntypedFloat:
			operand.type = t_untyped_quaternion
		case:
			panic("Invalid type")
		}

		// see the note in BuiltinProc_complex
		if type_hint != nil &&
		   is_type_quaternion(type_hint) &&
		   (is_type_untyped(operand.type) ||
				   are_types_identical(
					   core_type(operand.type),
					   core_type(type_hint),
				   )) {
			operand.type = type_hint
		}

	case BuiltinProc_real, BuiltinProc_imag:
		// real :: proc(x: type) -> float_type
		// imag :: proc(x: type) -> float_type

		x := operand
		if x.type == nil {
			return false
		}

		if is_type_untyped(x.type) {
			if x.mode == Addressing_Constant {
				if is_type_numeric(x.type) {
					x.type = t_untyped_complex
				}
			} else if is_type_quaternion(x.type) {
				convert_to_typed(c, x, t_quaternion256)
				if x.mode == Addressing_Invalid {
					return false
				}
			} else {
				convert_to_typed(c, x, t_complex128)
				if x.mode == Addressing_Invalid {
					return false
				}
			}
		}

		if !is_type_complex(x.type) && !is_type_quaternion(x.type) {
			s := type_to_string(x.type)
			error(
				call,
				"Argument has type '%s', expected a complex or quaternion type",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if x.mode == Addressing_Constant {
			#partial switch BuiltinProcId(id) {
			case BuiltinProc_real:
				x.value = exact_value_real(x.value)
			case BuiltinProc_imag:
				x.value = exact_value_imag(x.value)
			}
		} else {
			x.mode = Addressing_Value
		}

		kind := core_type(x.type).Basic.kind
		#partial switch kind {
		case Basic_complex32:
			x.type = t_f16
		case Basic_complex64:
			x.type = t_f32
		case Basic_complex128:
			x.type = t_f64
		case Basic_quaternion64:
			x.type = t_f16
		case Basic_quaternion128:
			x.type = t_f32
		case Basic_quaternion256:
			x.type = t_f64
		case Basic_UntypedComplex:
			x.type = t_untyped_float
		case Basic_UntypedQuaternion:
			x.type = t_untyped_float
		case:
			panic("Invalid type")
		}

	case BuiltinProc_jmag, BuiltinProc_kmag:
		// jmag :: proc(x: type) -> float_type
		// kmag :: proc(x: type) -> float_type

		x := operand
		if x.type == nil {
			return false
		}

		if is_type_untyped(x.type) {
			if x.mode == Addressing_Constant {
				if is_type_numeric(x.type) {
					x.type = t_untyped_quaternion
				}
			} else {
				convert_to_typed(c, x, t_quaternion256)
				if x.mode == Addressing_Invalid {
					return false
				}
			}
		}

		if !is_type_quaternion(x.type) {
			s := type_to_string(x.type)
			error(
				call,
				"Argument has type '%s', expected a quaternion type",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if x.mode == Addressing_Constant {
			#partial switch BuiltinProcId(id) {
			case BuiltinProc_jmag:
				x.value = exact_value_jmag(x.value)
			case BuiltinProc_kmag:
				x.value = exact_value_kmag(x.value)
			}
		} else {
			x.mode = Addressing_Value
		}

		kind := core_type(x.type).Basic.kind
		#partial switch kind {
		case Basic_quaternion64:
			x.type = t_f16
		case Basic_quaternion128:
			x.type = t_f32
		case Basic_quaternion256:
			x.type = t_f64
		case Basic_UntypedComplex:
			x.type = t_untyped_float
		case Basic_UntypedQuaternion:
			x.type = t_untyped_float
		case:
			panic("Invalid type")
		}

	case BuiltinProc_conj:
		// conj :: proc(x: type) -> type
		x := operand
		if x.type == nil {
			return false
		}

		t := x.type
		elem := core_array_type(t)

		if is_type_complex(t) {
			if x.mode == Addressing_Constant {
				// Keep the conjugate exact: negate the imaginary component(s) as ExactValues.
				v := exact_value_to_complex(x.value)
				r := v.value_complex.real
				i := exact_unary_operator_value(
					Token_Sub,
					v.value_complex.imag,
					0,
					false,
				)
				x.value = exact_value_complex_ev(r, i)
				x.mode = Addressing_Constant
			} else {
				x.mode = Addressing_Value
			}
		} else if is_type_quaternion(t) {
			if x.mode == Addressing_Constant {
				v := exact_value_to_quaternion(x.value)
				r := v.value_quaternion.real
				i := exact_unary_operator_value(
					Token_Sub,
					v.value_quaternion.imag,
					0,
					false,
				)
				j := exact_unary_operator_value(
					Token_Sub,
					v.value_quaternion.jmag,
					0,
					false,
				)
				k := exact_unary_operator_value(
					Token_Sub,
					v.value_quaternion.kmag,
					0,
					false,
				)
				x.value = exact_value_quaternion_ev(r, i, j, k)
				x.mode = Addressing_Constant
			} else {
				x.mode = Addressing_Value
			}
		} else if is_type_array_like(t) &&
		   (is_type_complex(elem) || is_type_quaternion(elem)) {
			x.mode = Addressing_Value
		} else if is_type_matrix(t) &&
		   (is_type_complex(elem) || is_type_quaternion(elem)) {
			x.mode = Addressing_Value
		} else {
			s := type_to_string(x.type)
			error(
				call,
				"Expected a complex or quaternion, got '%s'",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

	case BuiltinProc_expand_values:
		if operand.type == nil {
			return false
		}

		type := base_type(operand.type)
		if !is_type_struct(type) && !is_type_array(type) {
			type_str := type_to_string(operand.type)
			error(
				call,
				"Expected a struct or array type to 'expand_values', got '%s'",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		tuple := alloc_type_tuple()

		if is_type_struct(type) {
			variable_count := len(type.Struct.fields)
			tuple.Tuple.variables = permanent_slice_make(^Entity, variable_count)
			// NOTE(bill): don't copy the entities, this should be good enough
			copy(tuple.Tuple.variables, type.Struct.fields)
		} else if is_type_array(type) {
			variable_count := int(type.Array.count)
			tuple.Tuple.variables = permanent_slice_make(^Entity, variable_count)
			for i in 0 ..< variable_count {
				tuple.Tuple.variables[i] = alloc_entity_array_elem(
					nil,
					blank_token,
					type.Array.elem,
					i32(i),
				)
			}
		}
		operand.type = tuple
		operand.mode = Addressing_Value

		if len(tuple.Tuple.variables) == 1 {
			operand.type = tuple.Tuple.variables[0].type
		}

	case BuiltinProc_compress_values:
		ops := temporary_alloc_array(Operand, len(ce.args))

		value_count: int

		for i in 0 ..< len(ce.args) {
			arg := ce.args[i]
			op := &ops[i]
			check_multi_expr(c, op, arg)
			if op.mode == Addressing_Invalid {
				return false
			}

			if op.type == nil || op.type == t_invalid {
				s := expr_to_string(op.expr)
				error(
					op.expr,
					"Invalid expression to '%s', got %s",
					builtin_name,
					strings.to_string(s),
				)
				gb_string_free(s)
			}
			if is_type_tuple(op.type) {
				value_count += len(op.type.Tuple.variables)
			} else {
				value_count += 1
			}
		}

		assert(value_count >= 1)

		if value_count == 1 {
			operand^ = ops[0]
			break
		}

		if type_hint != nil {
			th := base_type(type_hint)
			if th.kind == Type_Struct {
				if value_count == len(th.Struct.fields) {
					index: int
					for i in 0 ..< len(ce.args) {
						op := &ops[i]
						if is_type_tuple(op.type) {
							for v in op.type.Tuple.variables {
								x: Operand
								x.mode = Addressing_Value
								x.type = v.type
								field_type := th.Struct.fields[index].type
								index += 1
								check_assignment(c, &x, field_type, builtin_name)
								if x.mode == Addressing_Invalid {
									return false
								}
							}
						} else {
							field_type := th.Struct.fields[index].type
							index += 1
							check_assignment(c, op, field_type, builtin_name)
							if op.mode == Addressing_Invalid {
								return false
							}
						}
					}

					operand.type = type_hint
					operand.mode = Addressing_Value
					break
				}
			} else if is_type_array_like(th) {
				if i64(value_count) == get_array_type_count(th) {
					elem := base_array_type(th)
					for i in 0 ..< len(ce.args) {
						op := &ops[i]
						if is_type_tuple(op.type) {
							for v in op.type.Tuple.variables {
								x: Operand
								x.mode = Addressing_Value
								x.type = v.type
								check_assignment(c, &x, elem, builtin_name)
								if x.mode == Addressing_Invalid {
									return false
								}
							}
						} else {
							check_assignment(c, op, elem, builtin_name)
							if op.mode == Addressing_Invalid {
								return false
							}
						}
					}

					operand.type = type_hint
					operand.mode = Addressing_Value
					break
				}
			}
		}

		all_types_the_same := true
		last_type: ^Type
		for i in 0 ..< len(ce.args) {
			op := &ops[i]
			if is_type_tuple(op.type) {
				if last_type == nil {
					_ = size_of(op.type.Tuple.variables[0].type)
				}
				for v in op.type.Tuple.variables {
					if !are_types_identical(last_type, v.type) {
						all_types_the_same = false
						break
					}
					last_type = v.type
				}
			} else {
				if last_type == nil {
					last_type = op.type
				} else {
					if !are_types_identical(last_type, op.type) {
						all_types_the_same = false
						break
					}
					last_type = op.type
				}
			}
		}

		if all_types_the_same {
			elem_type := default_type(last_type)
			if is_type_untyped(elem_type) {
				s := expr_to_string(call)
				error(
					call,
					"Invalid use of '%s' in '%s'",
					strings.to_string(s),
					builtin_name,
				)
				gb_string_free(s)
				return false
			}

			operand.type = alloc_type_array(elem_type, i64(value_count))
			operand.mode = Addressing_Value
		} else {
			st := alloc_type_struct_complete()
			st.Struct.fields = permanent_slice_make(^Entity, value_count)
			st.Struct.tags = permanent_alloc_array(string, value_count)
			st.Struct.offsets = permanent_alloc_array(i64, value_count)

			scope := create_scope(c.info, nil)

			token: Token
			token.kind = Token_Ident
			token.pos = ast_token(call).pos
			token.flags = u8(TokenFlag_Synthesized)

			index: int
			for i in 0 ..< len(ce.args) {
				op := &ops[i]
				if is_type_tuple(op.type) {
					for v in op.type.Tuple.variables {
						t := default_type(v.type)
						if is_type_untyped(t) {
							s := expr_to_string(op.expr)
							error(
								op.expr,
								"Invalid use of '%s' in '%s'",
								strings.to_string(s),
								builtin_name,
							)
							gb_string_free(s)
							return false
						}

						s := gb_string_make_reserve(permanent_allocator(), 32)
						s = gb_string_append_fmt(s, "v%d", i64(index))
						token.string = make_string_c(s)
						e := alloc_entity_field(
							scope,
							token,
							t,
							false,
							i32(index),
							EntityState_Resolved,
						)
						old_index := index
						index += 1
						st.Struct.fields[old_index] = e
					}
				} else {
					t := default_type(op.type)
					if is_type_untyped(t) {
						s := expr_to_string(op.expr)
						error(
							op.expr,
							"Invalid use of '%s' in '%s'",
							strings.to_string(s),
							builtin_name,
						)
						gb_string_free(s)
						return false
					}

					s := gb_string_make_reserve(permanent_allocator(), 32)
					s = gb_string_append_fmt(s, "v%d", i64(index))
					token.string = make_string_c(s)
					e := alloc_entity_field(
						scope,
						token,
						t,
						false,
						i32(index),
						EntityState_Resolved,
					)
					old_index := index
					index += 1
					st.Struct.fields[old_index] = e
				}
			}

			_ = size_of(type_size_of(st))

			operand.type = st
			operand.mode = Addressing_Value
		}

	case BuiltinProc_min:
		// min :: proc($T: typeid) -> ordered
		// min :: proc(a: ..ordered) -> ordered

		first := first_non_deferrable_arg(ce.args)
		if arg_is_deferrable_untyped_expr(ce.args[first]) {
			check_expr_with_type_hint(c, operand, ce.args[first], type_hint)
		} else {
			check_multi_expr_or_type(c, operand, ce.args[first])
		}

		if operand.type == nil {
			return false
		}

		original_type := operand.type
		type := base_type(operand.type)

		if operand.mode == Addressing_Type && is_type_enumerated_array(type) {
			// Okay
		} else if !is_type_ordered(type) ||
		   !(is_type_numeric(type) || is_type_string(type)) {
			type_str := type_to_string(original_type)
			error(
				call,
				"Expected an ordered numeric type to 'min', got '%s'",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		if operand.mode == Addressing_Type {
			if len(ce.args) != 1 {
				error(
					call,
					"If 'min' gets a type, only 1 arguments is allowed, got %d",
					len(ce.args),
				)
				return false
			}

			if is_type_boolean(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				operand.value = exact_value_bool(false)
				return true
			} else if is_type_integer(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				if is_type_unsigned(type) {
					operand.value = exact_value_u64(0)
					return true
				} else {
					sz := 8 * type_size_of(type)
					a := exact_value_i64(1)
					b := exact_value_i64(sz - 1)
					v := exact_binary_operator_value(Token_Shl, a, b)
					v = exact_unary_operator_value(Token_Sub, v, i32(sz), false)
					operand.value = v
					return true
				}
			} else if is_type_float(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				switch type_size_of(type) {
				case 2:
					operand.value = exact_value_float(-65504.0)
				case 4:
					operand.value = exact_value_float(-f64(max(f32)))
				case 8:
					operand.value = exact_value_float(-max(f64))
				case:
					panic("Unhandled float type")
				}
				return true
			} else if is_type_enum(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				operand.value = type.Enum.min_value^
				return true
			} else if is_type_enumerated_array(type) {
				bt := base_type(type)
				assert(bt.kind == Type_EnumeratedArray)
				operand.mode = Addressing_Constant
				operand.type = bt.EnumeratedArray.index
				operand.value = bt.EnumeratedArray.min_value^
				return true
			}
			type_str := type_to_string(original_type)
			error(
				call,
				"Invalid type for 'min', got %s",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		if len(ce.args) <= 1 {
			error(call, "Too few arguments for 'min', two or more are required")
			return false
		}

		all_constant := operand.mode == Addressing_Constant

		operands := make(
			[dynamic]Operand,
			len(ce.args),
			len(ce.args),
			heap_allocator(),
		)
		defer delete(operands)

		operands[first] = operand^

		arg_hint := type_hint
		if is_type_typed(operand.type) {
			arg_hint = operand.type
		}

		for k in 1 ..< len(ce.args) {
			i := (first + k) % len(ce.args)
			other_arg := ce.args[i]
			b: Operand
			if arg_is_deferrable_untyped_expr(other_arg) {
				check_expr_with_type_hint(c, &b, other_arg, arg_hint)
			} else {
				check_expr(c, &b, other_arg)
			}

			if b.mode == Addressing_Invalid {
				return false
			}

			if !is_type_ordered(b.type) ||
			   !(is_type_numeric(b.type) || is_type_string(b.type)) {
				type_str := type_to_string(b.type)
				error(
					call,
					"Expected an ordered numeric type to 'min', got '%s'",
					strings.to_string(type_str),
				)
				gb_string_free(type_str)
				return false
			}

			operands[i] = b

			if all_constant {
				all_constant = b.mode == Addressing_Constant
			}
		}

		for i in 0 ..< len(operands) {
			a := &operands[i]
			for j in 0 ..< len(operands) {
				if i == j {
					continue
				}
				b := &operands[j]

				convert_to_typed(c, a, b.type)
				if a.mode == Addressing_Invalid {
					return false
				}
				convert_to_typed(c, b, a.type)
				if b.mode == Addressing_Invalid {
					return false
				}
			}
		}

		for i in 0 ..< len(operands) - 1 {
			a := &operands[i]
			b := &operands[i + 1]

			if !are_types_identical(a.type, b.type) {
				type_a := type_to_string(a.type)
				type_b := type_to_string(b.type)
				error(
					a.expr,
					"Mismatched types to 'min', '%s' vs '%s'",
					strings.to_string(type_a),
					strings.to_string(type_b),
				)
				gb_string_free(type_b)
				gb_string_free(type_a)
				return false
			}
		}

		if all_constant {
			value := operands[0].value
			for i in 1 ..< len(operands) {
				y := operands[i]
				if compare_exact_values(Token_Lt, value, y.value) {
					// okay
				} else {
					value = y.value
				}
			}
			operand.value = value
		} else {
			operand.mode = Addressing_Value
		}
		operand.type = operands[0].type

	case BuiltinProc_max:
		// max :: proc($T: typeid) -> ordered
		// max :: proc(a: ..ordered) -> ordered

		first := first_non_deferrable_arg(ce.args)
		if arg_is_deferrable_untyped_expr(ce.args[first]) {
			check_expr_with_type_hint(c, operand, ce.args[first], type_hint)
		} else {
			check_multi_expr_or_type(c, operand, ce.args[first])
		}

		if operand.type == nil {
			return false
		}

		original_type := operand.type
		type := base_type(operand.type)

		if operand.mode == Addressing_Type && is_type_enumerated_array(type) {
			// Okay
		} else if !is_type_ordered(type) ||
		   !(is_type_numeric(type) || is_type_string(type)) {
			type_str := type_to_string(original_type)
			error(
				call,
				"Expected an ordered numeric type to 'max', got '%s'",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		if operand.mode == Addressing_Type {
			if len(ce.args) != 1 {
				error(
					call,
					"If 'max' gets a type, only 1 arguments is allowed, got %d",
					len(ce.args),
				)
				return false
			}

			if is_type_boolean(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				operand.value = exact_value_bool(true)
				return true
			} else if is_type_integer(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				if is_type_unsigned(type) {
					sz := 8 * type_size_of(type)
					a := exact_value_i64(1)
					b := exact_value_i64(sz)
					v := exact_binary_operator_value(Token_Shl, a, b)
					v = exact_binary_operator_value(Token_Sub, v, a)
					operand.value = v
					return true
				} else {
					sz := 8 * type_size_of(type)
					a := exact_value_i64(1)
					b := exact_value_i64(sz - 1)
					v := exact_binary_operator_value(Token_Shl, a, b)
					v = exact_binary_operator_value(Token_Sub, v, a)
					operand.value = v
					return true
				}
			} else if is_type_float(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				switch type_size_of(type) {
				case 2:
					operand.value = exact_value_float(65504.0)
				case 4:
					operand.value = exact_value_float(f64(max(f32)))
				case 8:
					operand.value = exact_value_float(max(f64))
				case:
					panic("Unhandled float type")
				}
				return true
			} else if is_type_enum(type) {
				operand.mode = Addressing_Constant
				operand.type = original_type
				operand.value = type.Enum.max_value^
				return true
			} else if is_type_enumerated_array(type) {
				bt := base_type(type)
				assert(bt.kind == Type_EnumeratedArray)
				operand.mode = Addressing_Constant
				operand.type = bt.EnumeratedArray.index
				operand.value = bt.EnumeratedArray.max_value^
				return true
			}
			type_str := type_to_string(original_type)
			error(
				call,
				"Invalid type for 'max', got %s",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		if len(ce.args) <= 1 {
			error(call, "Too few arguments for 'max', two or more are required")
			return false
		}

		all_constant := operand.mode == Addressing_Constant

		operands := make(
			[dynamic]Operand,
			len(ce.args),
			len(ce.args),
			heap_allocator(),
		)
		defer delete(operands)

		operands[first] = operand^

		arg_hint := type_hint
		if is_type_typed(operand.type) {
			arg_hint = operand.type
		}

		for k in 1 ..< len(ce.args) {
			i := (first + k) % len(ce.args)
			arg := ce.args[i]
			b: Operand
			if arg_is_deferrable_untyped_expr(arg) {
				check_expr_with_type_hint(c, &b, arg, arg_hint)
			} else {
				check_expr(c, &b, arg)
			}
			if b.mode == Addressing_Invalid {
				return false
			}
			if !is_type_ordered(b.type) ||
			   !(is_type_numeric(b.type) || is_type_string(b.type)) {
				type_str := type_to_string(b.type)
				error(
					arg,
					"Expected an ordered numeric type to 'max', got '%s'",
					strings.to_string(type_str),
				)
				gb_string_free(type_str)
				return false
			}
			operands[i] = b

			if all_constant {
				all_constant = b.mode == Addressing_Constant
			}
		}

		for i in 0 ..< len(operands) {
			a := &operands[i]
			for j in 0 ..< len(operands) {
				if i == j {
					continue
				}
				b := &operands[j]

				convert_to_typed(c, a, b.type)
				if a.mode == Addressing_Invalid {
					return false
				}
				convert_to_typed(c, b, a.type)
				if b.mode == Addressing_Invalid {
					return false
				}
			}
		}

		for i in 0 ..< len(operands) - 1 {
			a := &operands[i]
			b := &operands[i + 1]

			if !are_types_identical(a.type, b.type) {
				type_a := type_to_string(a.type)
				type_b := type_to_string(b.type)
				error(
					a.expr,
					"Mismatched types to 'max', '%s' vs '%s'",
					strings.to_string(type_a),
					strings.to_string(type_b),
				)
				gb_string_free(type_b)
				gb_string_free(type_a)
				return false
			}
		}

		if all_constant {
			value := operands[0].value
			for i in 1 ..< len(operands) {
				y := operands[i]
				if compare_exact_values(Token_Gt, value, y.value) {
					// okay
				} else {
					value = y.value
				}
			}
			operand.value = value
		} else {
			operand.mode = Addressing_Value
		}
		operand.type = operands[0].type

	case BuiltinProc_abs:
		// abs :: proc(n: numeric) -> numeric
		if operand.type == nil {
			return false
		}

		if !(is_type_numeric(operand.type) && !is_type_array(operand.type)) {
			type_str := type_to_string(operand.type)
			error(
				call,
				"Expected a numeric type to 'abs', got '%s'",
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		if operand.mode == Addressing_Constant {
			#partial switch operand.value.kind {
			case ExactValue_Integer:
				mp_abs(&operand.value.value_integer, &operand.value.value_integer)
			case ExactValue_Float:
				abs := transmute(u64)operand.value.value_float
				abs &= 0x7FFF_FFFF_FFFF_FFFF
				operand.value.value_float = transmute(f64)abs
			case ExactValue_Rational:
				n: mp_int
				mp_init(&n)
				defer mp_clear(&n)
				mp_abs(&operand.value.value_rational.a, &n)
				operand.value = exact_value_rational_from_ints(
					&n,
					&operand.value.value_rational.b,
				)
			case ExactValue_Complex:
				r := exact_value_to_f64(operand.value.value_complex.real)
				i := exact_value_to_f64(operand.value.value_complex.imag)
				operand.value = exact_value_float(math.sqrt(r * r + i * i))
			case ExactValue_Quaternion:
				r := exact_value_to_f64(operand.value.value_quaternion.real)
				i := exact_value_to_f64(operand.value.value_quaternion.imag)
				j := exact_value_to_f64(operand.value.value_quaternion.jmag)
				k := exact_value_to_f64(operand.value.value_quaternion.kmag)
				operand.value = exact_value_float(
					math.sqrt(r * r + i * i + j * j + k * k),
				)
			case:
				panic("Invalid numeric constant")
			}
		} else {
			operand.mode = Addressing_Value

			{
				bt := base_type(operand.type)
				if are_types_identical(
					bt,
					t_complex32,
				) {add_package_dependency(c, "runtime", "abs_complex32")}
				if are_types_identical(
					bt,
					t_complex64,
				) {add_package_dependency(c, "runtime", "abs_complex64")}
				if are_types_identical(
					bt,
					t_complex128,
				) {add_package_dependency(c, "runtime", "abs_complex128")}
				if are_types_identical(
					bt,
					t_quaternion64,
				) {add_package_dependency(c, "runtime", "abs_quaternion64")}
				if are_types_identical(
					bt,
					t_quaternion128,
				) {add_package_dependency(c, "runtime", "abs_quaternion128")}
				if are_types_identical(
					bt,
					t_quaternion256,
				) {add_package_dependency(c, "runtime", "abs_quaternion256")}
			}
		}

		if is_type_complex_or_quaternion(operand.type) {
			operand.type = base_complex_elem_type(operand.type)
		}
		assert(!is_type_complex_or_quaternion(operand.type))

		if operand.mode == Addressing_Constant {
			operand.expr = call
			check_is_expressible(c, operand, operand.type)
		}

	case BuiltinProc_clamp:
		// clamp :: proc(a, min, max: ordered) -> ordered
		x: Operand
		y: Operand
		z: Operand
		ops := [3]^Operand{&x, &y, &z}

		first := first_non_deferrable_arg(ce.args)
		arg_hint := type_hint
		for k in 0 ..< 3 {
			i := (first + k) % 3
			o := ops[i]
			if arg_is_deferrable_untyped_expr(ce.args[i]) {
				check_expr_with_type_hint(c, o, ce.args[i], arg_hint)
			} else {
				check_expr(c, o, ce.args[i])
			}
			if o.mode == Addressing_Invalid {
				return false
			}
			if !is_type_ordered(o.type) ||
			   !(is_type_numeric(o.type) || is_type_string(o.type)) {
				type_str := type_to_string(o.type)
				error(
					call,
					"Expected an ordered numeric or string type to 'clamp', got '%s'",
					strings.to_string(type_str),
				)
				gb_string_free(type_str)
				return false
			}
			if k == 0 && is_type_typed(o.type) {
				arg_hint = o.type
			}
		}

		for i in 0 ..< 3 {
			a := ops[i]
			for j in 0 ..< 3 {
				if i == j {
					continue
				}
				b := ops[j]
				convert_to_typed(c, a, b.type)
				if a.mode == Addressing_Invalid {
					return false
				}
			}
		}

		if !are_types_identical(x.type, y.type) ||
		   !are_types_identical(x.type, z.type) {
			type_x := type_to_string(x.type)
			type_y := type_to_string(y.type)
			type_z := type_to_string(z.type)
			error(
				call,
				"Mismatched types to 'clamp', '%s', '%s', '%s'",
				strings.to_string(type_x),
				strings.to_string(type_y),
				strings.to_string(type_z),
			)
			gb_string_free(type_z)
			gb_string_free(type_y)
			gb_string_free(type_x)
			return false
		}

		if x.mode == Addressing_Constant &&
		   y.mode == Addressing_Constant &&
		   z.mode == Addressing_Constant {
			a := x.value
			b := y.value
			c := z.value

			operand.mode = Addressing_Constant
			if compare_exact_values(Token_Lt, a, b) {
				operand.value = b
			} else if compare_exact_values(Token_Gt, a, c) {
				operand.value = c
			} else {
				operand.value = a
			}
		} else {
			operand.mode = Addressing_Value
		}
		operand.type = x.type

	case BuiltinProc_soa_zip:
		runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
		types := make([dynamic]^Type, 0, len(ce.args), temporary_allocator())
		defer delete(types)
		names := make([dynamic]string, 0, len(ce.args), temporary_allocator())
		defer delete(names)

		first_is_field_value := ce.args[0].kind == Ast_FieldValue

		fail := false
		for arg in ce.args {
			mix := false
			if first_is_field_value {
				mix = arg.kind != Ast_FieldValue
			} else {
				mix = arg.kind == Ast_FieldValue
			}
			if mix {
				error(
					arg,
					"Mixture of 'field = value' and value elements in the procedure call '%s' is not allowed",
					builtin_name,
				)
				fail = true
				break
			}
		}
		name_set: StringSet
		string_set_init(&name_set, 2 * len(ce.args))

		for arg in ce.args {
			arg := arg
			name: string
			if arg.kind == Ast_FieldValue {
				ename := arg.FieldValue.field
				if !fail && ename.kind != Ast_Ident {
					error(ename, "Expected an identifier for field argument")
				} else if ename.kind == Ast_Ident {
					name = ename.Ident.token.string
				}
				arg = arg.FieldValue.value
			}

			op: Operand
			check_expr(c, &op, arg)
			if op.mode == Addressing_Invalid {
				return false
			}
			arg_type := base_type(op.type)
			if !is_type_slice(arg_type) {
				s := type_to_string(op.type)
				error(
					op.expr,
					"Indices to 'soa_zip' must be slices, got %s",
					strings.to_string(s),
				)
				gb_string_free(s)
				return false
			}
			assert(arg_type.kind == Type_Slice)
			if name == "_" {
				error(op.expr, "Field argument name '%s' is not allowed", name)
				name = ""
			}
			if len(name) == 0 {
				field_name := gb_string_make(permanent_allocator(), "_")
				field_name = gb_string_append_fmt(field_name, "%d", len(types))
				name = make_string_c(field_name)
			}

			if string_set_update(&name_set, name) {
				error(op.expr, "Field argument name '%s' already exists", name)
			} else {
				append(&types, arg_type.Slice.elem)
				append(&names, name)
			}
		}

		dummy_node_struct := alloc_ast_node(nil, Ast_Invalid)
		dummy_node_soa := alloc_ast_node(nil, Ast_Invalid)
		s := create_scope(c.info, builtin_pkg.scope)

		fields := make([dynamic]^Entity, 0, len(types), permanent_allocator())
		for i in 0 ..< len(types) {
			type := types[i]
			name := names[i]
			assert(name != "")
			e := alloc_entity_field(
				s,
				make_token_ident(name),
				type,
				false,
				i32(i),
				EntityState_Resolved,
			)
			append(&fields, e)
			scope_insert(s, e)
		}

		elem: ^Type
		soa_zip_end: {
			if type_hint != nil && is_type_struct(type_hint) {
				soa_type := base_type(type_hint)
				if soa_type.Struct.soa_kind != StructSoa_Slice {
					break soa_zip_end
				}
				soa_elem_type := soa_type.Struct.soa_elem
				et := base_type(soa_elem_type)
				if et.kind != Type_Struct {
					break soa_zip_end
				}

				if len(et.Struct.fields) != len(fields) {
					break soa_zip_end
				}
				for f in et.Struct.fields {
					// NOTE(bill): a slice of a `#soa_split` field's values cannot be its separate columns
					if is_soa_split_field(f) {
						break soa_zip_end
					}
				}
				if !fail && first_is_field_value {
					for i in 0 ..< len(names) {
						sel := lookup_field(et, string_interner_insert(names[i]), false)
						if sel.entity == nil {
							break soa_zip_end
						}
						if len(sel.index) != 1 {
							break soa_zip_end
						}
						if !are_types_identical(sel.entity.type, types[i]) {
							break soa_zip_end
						}
					}
				} else {
					for i in 0 ..< len(et.Struct.fields) {
						if !are_types_identical(et.Struct.fields[i].type, types[i]) {
							break soa_zip_end
						}
					}
				}

				elem = soa_elem_type
			}
		}

		if elem == nil {
			elem = alloc_type_struct()
			elem.Struct.scope = s
			elem.Struct.fields = fields[:]
			elem.Struct.tags = permanent_alloc_array(string, len(fields))
			elem.Struct.node = dummy_node_struct
			type_set_offsets(elem)
			wait_signal_set(&elem.Struct.fields_wait_signal)
		}

		soa_type := make_soa_struct_slice(c, dummy_node_soa, nil, elem)
		type_set_offsets(soa_type)

		operand.type = soa_type
		operand.mode = Addressing_Value

	case BuiltinProc_soa_unzip:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) {
			error(call, "'%s' expects an #soa slice", builtin_name)
			return false
		}
		t := base_type(x.type)
		if !is_type_soa_struct(t) || t.Struct.soa_kind != StructSoa_Slice {
			s := type_to_string(x.type)
			error(
				call,
				"'%s' expects an #soa slice, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		// NOTE(bill): one result for each field of the element:
		// slice of its column or the `#soa[]` view of a `#soa_split` field's columns
		elem := base_type(t.Struct.soa_elem)
		types := permanent_slice_make(
			^Type,
			elem.kind == Type_Struct ? len(elem.Struct.fields) : len(t.Struct.fields) - 1,
		)
		column: int
		for i in 0 ..< len(types) {
			if elem.kind == Type_Struct &&
			   is_soa_split_field(elem.Struct.fields[i]) {
				split := elem.Struct.fields[i].type
				types[i] = make_soa_struct_slice(c, nil, nil, split)
				column += int(soa_split_column_count(split))
				continue
			}
			f := t.Struct.fields[column]
			column += 1
			assert(f.type.kind == Type_MultiPointer)
			types[i] = alloc_type_slice(f.type.MultiPointer.elem)
		}

		operand.type = alloc_type_tuple_from_field_types(
			(^^Type)(raw_data(types)),
			len(types),
			false,
			false,
		)
		operand.mode = Addressing_Value

	case BuiltinProc_transpose:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) {
			error(call, "'%s' expects a matrix or array", builtin_name)
			return false
		}
		t := base_type(x.type)
		if !is_type_matrix(t) && !is_type_array(t) {
			s := type_to_string(x.type)
			error(
				call,
				"'%s' expects a matrix or array, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		operand.mode = Addressing_Value
		if t.kind == Type_Array {
			rank := type_math_rank(t)
			// Do nothing
			operand.type = x.type
			if rank > 2 {
				s := type_to_string(x.type)
				error(
					call,
					"'%s' expects a matrix or array with a rank of 2, got %s of rank %d",
					builtin_name,
					strings.to_string(s),
					rank,
				)
				gb_string_free(s)
				return false
			} else if rank == 2 {
				inner := base_type(t.Array.elem)
				assert(inner.kind == Type_Array)
				elem := inner.Array.elem
				array_inner := alloc_type_array(elem, t.Array.count)
				array_outer := alloc_type_array(array_inner, inner.Array.count)
				operand.type = array_outer

				elements := t.Array.count * inner.Array.count
				size := type_size_of(operand.type)
				if !is_type_valid_for_matrix_elems(elem) {
					s := type_to_string(x.type)
					error(
						call,
						"'%s' expects a matrix or array with a base element type of an integer, float, or complex number, got %s",
						builtin_name,
						strings.to_string(s),
					)
					gb_string_free(s)
				} else if elements > MATRIX_ELEMENT_COUNT_MAX {
					s := type_to_string(x.type)
					error(
						call,
						"'%s' expects a matrix or array with a maximum of %d elements, got %s with %d elements",
						builtin_name,
						MATRIX_ELEMENT_COUNT_MAX,
						strings.to_string(s),
						elements,
					)
					gb_string_free(s)
				} else if elements > MATRIX_ELEMENT_COUNT_MAX {
					s := type_to_string(x.type)
					error(
						call,
						"'%s' expects a matrix or array with non-zero elements, got %s",
						builtin_name,
						strings.to_string(s),
					)
					gb_string_free(s)
				} else if size > MATRIX_ELEMENT_MAX_SIZE {
					s := type_to_string(x.type)
					error(
						call,
						"Too large of a type for '%s', got %s of size %d, maximum size %d",
						builtin_name,
						strings.to_string(s),
						size,
						MATRIX_ELEMENT_MAX_SIZE,
					)
					gb_string_free(s)
				}
			}
		} else {
			assert(t.kind == Type_Matrix)
			operand.type = alloc_type_matrix(
				t.Matrix.elem,
				t.Matrix.column_count,
				t.Matrix.row_count,
				nil,
				nil,
				t.Matrix.is_row_major,
			)
		}
		operand.type = check_matrix_type_hint(operand.type, type_hint)

	case BuiltinProc_outer_product:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) || !is_operand_value(y) {
			error(call, "'%s' expects only arrays", builtin_name)
			return false
		}

		if !is_type_array(x.type) || !is_type_array(y.type) {
			s1 := type_to_string(x.type)
			s2 := type_to_string(y.type)
			error(
				call,
				"'%s' expects only arrays, got %s and %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		xt := base_type(x.type)
		yt := base_type(y.type)
		assert(xt.kind == Type_Array)
		assert(yt.kind == Type_Array)
		if !are_types_identical(xt.Array.elem, yt.Array.elem) {
			s1 := type_to_string(xt.Array.elem)
			s2 := type_to_string(yt.Array.elem)
			error(
				call,
				"'%s' mismatched element types, got %s vs %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		elem := xt.Array.elem

		if !is_type_valid_for_matrix_elems(elem) {
			s := type_to_string(elem)
			error(
				call,
				"Matrix elements types are limited to integers, floats, and complex, got %s",
				strings.to_string(s),
			)
			gb_string_free(s)
		}

		if xt.Array.count == 0 || yt.Array.count == 0 {
			s1 := type_to_string(x.type)
			s2 := type_to_string(y.type)
			error(
				call,
				"'%s' expects only arrays of non-zero length, got %s and %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		max_count := xt.Array.count * yt.Array.count
		if max_count > MATRIX_ELEMENT_COUNT_MAX {
			error(
				call,
				"Product of the array lengths exceed the maximum matrix element count, got %d, expected a maximum of %d",
				i32(max_count),
				MATRIX_ELEMENT_COUNT_MAX,
			)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = alloc_type_matrix(
			elem,
			xt.Array.count,
			yt.Array.count,
			nil,
			nil,
			false,
		)
		operand.type = check_matrix_type_hint(operand.type, type_hint)

	case BuiltinProc_hadamard_product:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) || !is_operand_value(y) {
			error(call, "'%s' expects a matrix or array types", builtin_name)
			return false
		}
		if !is_type_matrix(x.type) && !is_type_array(y.type) {
			s1 := type_to_string(x.type)
			s2 := type_to_string(y.type)
			error(
				call,
				"'%s' expects matrix or array values, got %s and %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		if !are_types_identical(x.type, y.type) {
			s1 := type_to_string(x.type)
			s2 := type_to_string(y.type)
			error(
				call,
				"'%s' values of the same type, got %s and %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		elem := core_array_type(x.type)
		if !is_type_valid_for_matrix_elems(elem) {
			s := type_to_string(elem)
			error(
				call,
				"'%s' expects elements to be types are limited to integers, floats, and complex, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
		}

		operand.mode = Addressing_Value
		operand.type = x.type
		operand.type = check_matrix_type_hint(operand.type, type_hint)

	case BuiltinProc_matrix_flatten:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) {
			error(call, "'%s' expects a matrix or array", builtin_name)
			return false
		}
		t := base_type(x.type)
		if !is_type_matrix(t) && !is_type_array(t) {
			s := type_to_string(x.type)
			error(
				call,
				"'%s' expects a matrix or array, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		operand.mode = Addressing_Value
		if is_type_array(t) {
			// Do nothing
			operand.type = x.type
		} else {
			assert(t.kind == Type_Matrix)
			operand.type = alloc_type_array(
				t.Matrix.elem,
				t.Matrix.row_count * t.Matrix.column_count,
			)
		}
		operand.type = check_matrix_type_hint(operand.type, type_hint)

	case BuiltinProc_is_package_imported:
		value := false

		if !is_type_string(operand.type) || operand.mode != Addressing_Constant {
			error(ce.args[0], "Expected a constant string for '%s'", builtin_name)
		} else if operand.value.kind == ExactValue_String {
			pkg_name := operand.value.value_string
			for entry in c.info.packages.entries {
				pkg := entry.value
				if pkg.name == pkg_name {
					value = true
					break
				}
			}
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool
		operand.value = exact_value_bool(value)

	case BuiltinProc_has_target_feature:
		features := ""

		check_expr_or_type(c, operand, ce.args[0], nil)

		if is_type_string(operand.type) && operand.mode == Addressing_Constant {
			assert(operand.value.kind == ExactValue_String)
			features = operand.value.value_string
		} else {
			pt := base_type(operand.type)
			if pt.kind == Type_Proc {
				if len(pt.Proc.require_target_feature) != 0 {
					assert(len(pt.Proc.enable_target_feature) == 0)
					features = pt.Proc.require_target_feature
				} else if len(pt.Proc.enable_target_feature) != 0 {
					features = pt.Proc.enable_target_feature
				} else {
					error(
						ce.args[0],
						"Expected the procedure type given to '%s' to have @(require_target_feature=\"...\") or @(enable_target_feature=\"...\")",
						builtin_name,
					)
				}
			} else {
				error(
					ce.args[0],
					"Expected a constant string or procedure type for '%s'",
					builtin_name,
				)
			}
		}

		invalid: string
		if !check_target_feature_is_valid_globally(features, &invalid) {
			error(
				ce.args[0],
				"Target feature '%s' is not a valid target feature",
				invalid,
			)
		}

		operand.value = exact_value_bool(
			check_target_feature_is_enabled(features, nil),
		)
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

	case BuiltinProc_constant_log2:
		o: Operand
		check_expr(c, &o, ce.args[0])

		if !is_type_integer(o.type) || o.mode != Addressing_Constant {
			error(ce.args[0], "Expected a constant integer for '%s'", builtin_name)
			return false
		}

		log2 := big_int_log2(&o.value.value_integer)

		operand.mode = Addressing_Constant
		operand.value = exact_value_i64(i64(log2))
		operand.type = t_untyped_integer

	case BuiltinProc_constant_floor,
	     BuiltinProc_constant_trunc,
	     BuiltinProc_constant_ceil,
	     BuiltinProc_constant_round:
		o: Operand
		check_expr(c, &o, ce.args[0])

		if !is_type_integer_or_float(o.type) || o.mode != Addressing_Constant {
			error(ce.args[0], "Expected a constant number for '%s'", builtin_name)
			return false
		}
		operand.mode = Addressing_Constant
		operand.type = o.type

		value := o.value
		if value.kind == ExactValue_Rational {
			value = exact_value_to_float(value) // constant floor/ceil/round operate on the f64
		}
		if value.kind == ExactValue_Integer {
			// do nothing
		} else if value.kind == ExactValue_Float {
			f := value.value_float
			#partial switch BuiltinProcId(id) {
			case BuiltinProc_constant_floor:
				f = math.floor(f)
			case BuiltinProc_constant_trunc:
				f = math.trunc(f)
			case BuiltinProc_constant_ceil:
				f = math.ceil(f)
			case BuiltinProc_constant_round:
				f = math.round(f)
			case:
				fmt.panicf("Unhandled built-in: %s", builtin_name)
			}
			value = exact_value_float(f)
		}

		operand.value = value

	case BuiltinProc_soa_struct:
		x: Operand
		y: Operand
		x = operand^
		if !is_type_integer(x.type) || x.mode != Addressing_Constant {
			error(call, "Expected a constant integer for 'intrinsics.soa_struct'")
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		if big_int_is_neg(&x.value.value_integer) {
			error(call, "Negative array element length")
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		convert_to_typed(c, &x, t_int)
		if x.mode == Addressing_Invalid {
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		count := big_int_to_i64(&x.value.value_integer)

		check_expr_or_type(c, &y, ce.args[1], nil)
		if y.mode != Addressing_Type {
			error(call, "Expected a type 'intrinsics.soa_struct'")
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		elem := y.type
		bt_elem := base_type(elem)
		if !is_type_struct(elem) &&
		   !is_type_raw_union(elem) &&
		   !(is_type_array(elem) && bt_elem.Array.count <= 4) {
			str := type_to_string(elem)
			error(
				call,
				"Invalid type for 'intrinsics.soa_struct', expected a struct or array of length 4 or below, got '%s'",
				strings.to_string(str),
			)
			gb_string_free(str)
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		if is_type_soa_struct(elem) {
			str := type_to_string(elem)
			error(
				call,
				"Invalid type for 'intrinsics.soa_struct', the element type cannot be an #soa type, got '%s'",
				strings.to_string(str),
			)
			gb_string_free(str)
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Type

		if count > i64(max(i32)) {
			count = i64(max(i32))
			error(call, "Array count too large for an #soa struct, got %d", count)
		}
		soa_struct := alloc_type_struct()
		soa_struct.Struct.node = operand.expr
		soa_struct.Struct.soa_kind = StructSoa_Fixed
		soa_struct.Struct.soa_elem = elem
		soa_struct.Struct.soa_count = i32(count)

		scope := create_scope(
			c.info,
			is_type_array(elem) ? c.scope : bt_elem.Struct.scope.parent,
		)
		soa_struct.Struct.scope = scope

		add_soa_columns(c, soa_struct, scope, 0)
		wait_signal_set(&soa_struct.Struct.fields_wait_signal)

		token: Token
		token.string = "Base_Type"
		base_type_entity := alloc_entity_type_name(
			scope,
			token,
			elem,
			EntityState_Resolved,
		)
		add_entity(c, scope, nil, base_type_entity)

		add_type_info_type(c, soa_struct)

		operand.type = soa_struct

	case BuiltinProc_soa_copy_from_slice:
		array_ptr: Operand
		offset: Operand
		args: Operand
		check_expr(c, &array_ptr, ce.args[0])
		if array_ptr.mode == Addressing_Invalid {
			return false
		}
		if !is_type_pointer(array_ptr.type) {
			s := type_to_string(array_ptr.type)
			error(
				array_ptr.expr,
				"Expected a pointer to a #soa dynamic array, got %s",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		array_type := type_deref(array_ptr.type)
		if !is_type_soa_dynamic_array(array_type) {
			s := type_to_string(array_ptr.type)
			error(
				array_ptr.expr,
				"Expected a pointer to a #soa dynamic array, got %s",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		at := base_type(array_type)
		assert(at.kind == Type_Struct)
		elem := at.Struct.soa_elem

		check_expr_with_type_hint(c, &offset, ce.args[1], t_int)
		if offset.mode == Addressing_Invalid {
			return false
		}
		if !is_type_integer(offset.type) {
			s := type_to_string(offset.type)
			error(
				offset.expr,
				"Expected an integer as the offset for '%s', got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		slice_hint := alloc_type_slice(elem)

		check_expr_with_type_hint(c, &args, ce.args[2], slice_hint)
		if args.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(base_type(args.type), slice_hint) {
			s := type_to_string(slice_hint)
			t := type_to_string(args.type)
			error(
				array_ptr.expr,
				"Expected a %s to use as the slice '%s', got %s",
				strings.to_string(s),
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(s)
			return false
		}

		operand.mode = Addressing_NoValue
		operand.type = nil

	case BuiltinProc_concatenate:
		lhs: Operand

		check_expr_with_type_hint(c, &lhs, ce.args[0], type_hint)
		if lhs.mode == Addressing_Invalid {
			return false
		}
		if lhs.mode != Addressing_Constant {
			error(lhs.expr, "'%s' expects a constant array or slice", builtin_name)
			return false
		}
		operand.type = lhs.type
		operand.mode = Addressing_Value

		if !is_type_slice(lhs.type) && !is_type_array(lhs.type) {
			a := type_to_string(lhs.type)
			error(
				lhs.expr,
				"'%s' expects a constant array or slice, got %s",
				builtin_name,
				strings.to_string(a),
			)
			gb_string_free(a)
			return false
		}
		if lhs.value.kind != ExactValue_Compound {
			a := exact_value_to_string(lhs.value)
			error(
				lhs.expr,
				"Expected a compound literal value for '%s', got '%s'",
				builtin_name,
				strings.to_string(a),
			)
			gb_string_free(a)
			return false
		}

		lhs_cl := &lhs.value.value_compound.CompoundLit
		fmt.assertf(
			lhs.value.value_compound.kind == Ast_CompoundLit,
			"expected '%s' got '%s'",
			ast_strings[Ast_CompoundLit],
			ast_strings[lhs.value.value_compound.kind],
		)

		for elem in lhs_cl.elems {
			if elem.kind == Ast_FieldValue {
				error(
					elem,
					"'%s' does not allow the use of 'field = value' to be concatenated together",
					builtin_name,
				)
				return false
			}
		}

		elem_type := base_any_array_type(lhs.type)

		for i in 1 ..< len(ce.args) {
			extra: Operand
			if is_type_slice(lhs.type) {
				check_expr_with_type_hint(c, &extra, ce.args[i], lhs.type)
			} else {
				check_expr(c, &extra, ce.args[i])
			}
			if extra.mode == Addressing_Invalid {
				return false
			}
			if extra.mode != Addressing_Constant {
				error(
					extra.expr,
					"'%s' expects a constant array or slice",
					builtin_name,
				)
				return false
			}

			if is_type_slice(lhs.type) {
				if !are_types_identical(lhs.type, extra.type) {
					a := type_to_string(lhs.type)
					b := type_to_string(extra.type)
					error(
						extra.expr,
						"'%s' expects constant values of the same slice type, got '%s' vs '%s'",
						builtin_name,
						strings.to_string(a),
						strings.to_string(b),
					)
					gb_string_free(b)
					gb_string_free(a)
					return false
				}
			} else if is_type_array(lhs.type) {
				if !is_type_array(extra.type) {
					a := type_to_string(extra.type)
					error(
						extra.expr,
						"'%s' expects a constant array or slice, got %s",
						builtin_name,
						strings.to_string(a),
					)
					gb_string_free(a)
					return false
				}
				extra_elem_type := base_array_type(extra.type)
				if !are_types_identical(elem_type, extra_elem_type) {
					a := type_to_string(elem_type)
					b := type_to_string(extra_elem_type)
					error(
						extra.expr,
						"'%s' expects constant values of the same element-type, got '%s' vs '%s'",
						builtin_name,
						strings.to_string(a),
						strings.to_string(b),
					)
					gb_string_free(b)
					gb_string_free(a)
					return false
				}
			} else {
				fmt.panicf(
					"Unhandled type: %s",
					strings.to_string(type_to_string(lhs.type)),
				)
			}

			if extra.value.kind != ExactValue_Compound {
				a := exact_value_to_string(extra.value)
				error(
					extra.expr,
					"Expected a compound literal value for '%s', got '%s'",
					builtin_name,
					strings.to_string(a),
				)
				gb_string_free(a)
				return false
			}

			extra_cl := &extra.value.value_compound.CompoundLit
			fmt.assertf(
				extra.value.value_compound.kind == Ast_CompoundLit,
				"expected '%s' got '%s'",
				ast_strings[Ast_CompoundLit],
				ast_strings[extra.value.value_compound.kind],
			)

			for elem in extra_cl.elems {
				if elem.kind == Ast_FieldValue {
					error(
						elem,
						"'%s' does not allow the use of 'field = value' to be concatenated together",
						builtin_name,
					)
					return false
				}
			}
		}

		count_needed: int

		for arg in ce.args {
			value := AstTypeAndValue_value(&arg.tav)^
			assert(value.kind == ExactValue_Compound)
			cl := &value.value_compound.CompoundLit
			fmt.assertf(
				value.value_compound.kind == Ast_CompoundLit,
				"expected '%s' got '%s'",
				ast_strings[Ast_CompoundLit],
				ast_strings[value.value_compound.kind],
			)
			count_needed +=
				is_type_array(arg.tav.type) ? int(get_array_type_count(arg.tav.type)) : len(cl.elems)
		}

		new_elems := make([dynamic]^Ast, 0, count_needed, permanent_allocator())

		zero_context := c^
		zero_context.type_hint_expr = nil

		for arg in ce.args {
			value := AstTypeAndValue_value(&arg.tav)^
			assert(value.kind == ExactValue_Compound)
			cl := &value.value_compound.CompoundLit
			fmt.assertf(
				value.value_compound.kind == Ast_CompoundLit,
				"expected '%s' got '%s'",
				ast_strings[Ast_CompoundLit],
				ast_strings[value.value_compound.kind],
			)
			append(&new_elems, ..cl.elems[:])

			if is_type_array(arg.tav.type) {
				count := int(get_array_type_count(arg.tav.type))
				assert(len(cl.elems) <= count)
				for i in len(cl.elems) ..< count {
					zero := ast_compound_lit(Ast_file(arg), nil, {}, cl.open, cl.close)
					if is_type_constant_type(elem_type) {
						z: Operand
						check_expr_with_type_hint(&zero_context, &z, zero, elem_type)
						if z.mode == Addressing_Invalid {
							return false
						}
						assert(z.mode == Addressing_Constant)
						same_type := are_types_identical(z.type, elem_type)
						assert(same_type)
					} else {
						add_type_and_value(
							c,
							zero,
							Addressing_Constant,
							elem_type,
							exact_value_compound(zero),
						)
					}
					append(&new_elems, zero)
				}
			}
		}

		new_compound_lit := ast_compound_lit(
			Ast_file(lhs.expr),
			nil,
			new_elems,
			ast_token(lhs.expr),
			ast_end_token(ce.args[len(ce.args) - 1]),
		)

		operand.mode = Addressing_Constant
		operand.value = exact_value_compound(new_compound_lit)

		if is_type_slice(lhs.type) {
			operand.type = lhs.type
		} else {
			operand.type = alloc_type_array(elem_type, i64(len(new_elems)))
		}

	case BuiltinProc_alloca:
		sz: Operand
		al: Operand

		check_expr(c, &sz, ce.args[0])
		if sz.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &al, ce.args[1])
		if al.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &sz, t_int)
		if sz.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &al, t_int)
		if al.mode == Addressing_Invalid {
			return false
		}

		if !is_type_integer(sz.type) || !is_type_integer(al.type) {
			error(
				operand.expr,
				"Both parameters to '%s' must integers",
				builtin_name,
			)
			return false
		}

		if sz.mode == Addressing_Constant {
			i_sz := exact_value_to_i64(sz.value)
			if i_sz < 0 {
				error(
					sz.expr,
					"Size parameter to '%s' must be non-negative, got %d",
					builtin_name,
					i_sz,
				)
				return false
			}
		}
		if al.mode == Addressing_Constant {
			i_al := exact_value_to_i64(al.value)
			if i_al < 0 {
				error(
					al.expr,
					"Alignment parameter to '%s' must be non-negative, got %d",
					builtin_name,
					i_al,
				)
				return false
			}

			if i_al > 1 << 29 {
				error(
					al.expr,
					"Alignment parameter to '%s' must not exceed '1<<29', got %d",
					builtin_name,
					i_al,
				)
				return false
			}

			if !bits.is_power_of_two(int(i_al)) && i_al != 0 {
				error(
					al.expr,
					"Alignment parameter to '%s' must be a power of 2 or 0, got %d",
					builtin_name,
					i_al,
				)
				return false
			}
		} else {
			error(
				al.expr,
				"Alignment parameter to '%s' must be constant",
				builtin_name,
			)
		}

		operand.type = alloc_type_multi_pointer(t_u8)
		operand.mode = Addressing_Value

	case BuiltinProc_cpu_relax:
		operand.mode = Addressing_NoValue

	case BuiltinProc_unreachable:
		if len(ce.args) > 1 {
			error(
				ce.args[1],
				"'%s' expects either 0 or 1 arguments, got %d",
				builtin_name,
				len(ce.args),
			)
			return false
		}
		operand.mode = Addressing_NoValue

	case BuiltinProc_trap, BuiltinProc_debug_trap:
		operand.mode = Addressing_NoValue

	case BuiltinProc_raw_data:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_operand_value(x) {
			s := expr_to_string(x.expr)
			error(
				call,
				"'%s' expects a string, slice, dynamic array, or pointer to array type, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}
		t := base_type(x.type)

		operand.mode = Addressing_Value
		operand.type = nil
		#partial switch t.kind {
		case Type_Slice:
			operand.type = alloc_type_multi_pointer(t.MultiPointer.elem)
		case Type_DynamicArray:
			operand.type = alloc_type_multi_pointer(t.DynamicArray.elem)
		case Type_Basic:
			if t.Basic.kind == Basic_string {
				operand.type = t_u8_multi_ptr
			} else if t.Basic.kind == Basic_string16 {
				operand.type = t_u16_multi_ptr
			}
		case Type_Pointer, Type_MultiPointer:
			base := base_type(type_deref(t, true))
			#partial switch base.kind {
			case Type_Array,
			     Type_EnumeratedArray,
			     Type_SimdVector,
			     Type_FixedCapacityDynamicArray:
				operand.type = alloc_type_multi_pointer(base_array_type(base))
			case Type_Matrix:
				operand.type = alloc_type_multi_pointer(base.Matrix.elem)
			}
		}

		if operand.type == nil {
			s := type_to_string(x.type)
			error(
				call,
				"'%s' expects a string, slice, dynamic array, or pointer to array type, got %s",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

	case BuiltinProc_read_cycle_counter_frequency:
		if build_context.metrics.arch != TargetArch_arm64 {
			error(call, "'%s' is only allowed on arm64 targets", builtin_name)
			return false
		}
		operand.mode = Addressing_Value
		operand.type = t_i64

	case BuiltinProc_read_cycle_counter:
		if build_context.metrics.os == TargetOs_wasi ||
		   build_context.metrics.os == TargetOs_js ||
		   build_context.metrics.os == TargetOs_orca {
			add_package_dependency(c, "runtime", "_read_cycle_counter")
		}
		operand.mode = Addressing_Value
		operand.type = t_i64

	case BuiltinProc_return_address, BuiltinProc_frame_address:
		if len(ce.args) > 1 {
			error(
				ce.args[1],
				"'%s' expects either 0 or 1 arguments, got %d",
				builtin_name,
				len(ce.args),
			)
			return false
		}
		level: i64
		if len(ce.args) > 0 {
			x: Operand
			check_expr(c, &x, ce.args[0])
			if x.mode == Addressing_Invalid {
				return false
			}
			if x.mode != Addressing_Constant || !is_type_integer(x.type) {
				error(x.expr, "'%s' expects a constant integer level", builtin_name)
				return false
			}
			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &x, t_int)
			if x.mode == Addressing_Invalid {
				return false
			}
			level = exact_value_to_i64(x.value)
			if level < 0 || level > i64(max(u32)) {
				error(
					x.expr,
					"'%s' expects a level in the range 0..=%d, got %d",
					builtin_name,
					max(u32),
					level,
				)
				return false
			}
		}
		if is_arch_wasm() {
			// wasm has no addressable return addresses, and LLVM has no frames above the current one
			if BuiltinProcId(id) == BuiltinProc_return_address {
				error(call, "'%s' is not allowed on wasm targets", builtin_name)
				return false
			} else if level > 0 {
				error(
					call,
					"'%s' with a level above 0 is not allowed on wasm targets",
					builtin_name,
				)
				return false
			}
		}
		if level > 0 &&
		   build_context.metrics.arch == TargetArch_amd64 &&
		   (build_context.metrics.os == TargetOs_windows ||
				   build_context.metrics.abi == TargetABI_Win64) {
			// frames can only be walked with the unwind tables, so LLVM ignores the level
			error(
				call,
				"'%s' with a level above 0 is not allowed on Windows amd64 targets",
				builtin_name,
			)
			return false
		}
		operand.mode = Addressing_Value
		operand.type = t_rawptr

	case BuiltinProc_stack_pointer:
		operand.mode = Addressing_Value
		operand.type = t_rawptr

	case BuiltinProc_address_of_return_address:
		#partial switch build_context.metrics.arch {
		case TargetArch_amd64, TargetArch_i386, TargetArch_arm64:
		case:
			error(
				call,
				"'%s' is only allowed on amd64, i386, and arm64 targets",
				builtin_name,
			)
			return false
		}
		operand.mode = Addressing_Value
		operand.type = alloc_type_pointer(t_rawptr)

	case BuiltinProc_count_ones,
	     BuiltinProc_count_zeros,
	     BuiltinProc_count_trailing_zeros,
	     BuiltinProc_count_leading_zeros,
	     BuiltinProc_count_trailing_ones,
	     BuiltinProc_count_leading_ones,
	     BuiltinProc_reverse_bits:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if is_type_simd_vector(x.type) {
			elem := base_array_type(x.type)
			if !is_type_integer_like(elem) {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"#simd values passed to '%s' must have an element of an integer-like type (integer, boolean, enum, bit_set), got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
			}
		} else if !is_type_integer_like(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Values passed to '%s' must be an integer-like type (integer, boolean, enum, bit_set), got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
		} else if x.type == t_llvm_bool {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Invalid type passed to '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
		}

		type := default_type(x.type)
		operand.mode = Addressing_Value
		operand.type = type

		if BuiltinProcId(id) == BuiltinProc_reverse_bits {
			// make runtime only for the time being
		} else if x.mode == Addressing_Constant &&
		   x.value.kind == ExactValue_Integer {
			convert_to_typed(c, &x, type)
			if x.mode == Addressing_Invalid {
				return false
			}

			res: ExactValue

			sz := type_size_of(x.type)
			bit_size := u64(sz * 8)
			rop64: [4]u64 // 2 u64 is the maximum we will ever need, so doubling it will ne fine
			rop := ([^]u8)(raw_data(rop64[:]))

			max_count: uint
			written: uint
			size: uint = 1
			nails: uint
			endian := MP_LITTLE_ENDIAN

			max_count = mp_pack_count(&x.value.value_integer, nails, size)
			assert(sz >= i64(max_count))

			err := mp_pack(
				rop,
				max_count,
				&written,
				MP_LSB_FIRST,
				size,
				endian,
				nails,
				&x.value.value_integer,
			)
			assert(err == MP_OKAY)

			if BuiltinProcId(id) != BuiltinProc_reverse_bits {
				v: u64
				#partial switch BuiltinProcId(id) {
				case BuiltinProc_count_ones, BuiltinProc_count_zeros:
					switch sz {
					case 1:
						v = u64(bits.count_ones(u32(rop[0])))
					case 2:
						v = u64(bits.count_ones(u32((^u16)(rop)^)))
					case 4:
						v = u64(bits.count_ones((^u32)(rop)^))
					case 8:
						v = u64(bits.count_ones(rop64[0]))
					case 16:
						v += u64(bits.count_ones(rop64[0]))
						v += u64(bits.count_ones(rop64[1]))
					case:
						panic("Unhandled sized")
					}
					if BuiltinProcId(id) == BuiltinProc_count_zeros {
						// flip the result
						v = bit_size - v
					}
				case BuiltinProc_count_trailing_zeros:
					for i: u64 = 0; i < bit_size; i += 1 {
						b := u8(i & 7)
						j := u8(i >> 3)
						if rop[j] & (u8(1) << b) != 0 {
							break
						}
						v += 1
					}
				case BuiltinProc_count_leading_zeros:
					for i := bit_size - 1; i < bit_size; i -= 1 {
						b := u8(i & 7)
						j := u8(i >> 3)
						if rop[j] & (u8(1) << b) != 0 {
							break
						}
						v += 1
					}

				case BuiltinProc_count_trailing_ones:
					for i: u64 = 0; i < bit_size; i += 1 {
						b := u8(i & 7)
						j := u8(i >> 3)
						if rop[j] & (u8(1) << b) == 0 {
							break
						}
						v += 1
					}
				case BuiltinProc_count_leading_ones:
					for i := bit_size - 1; i < bit_size; i -= 1 {
						b := u8(i & 7)
						j := u8(i >> 3)
						if rop[j] & (u8(1) << b) == 0 {
							break
						}
						v += 1
					}
				}

				res = exact_value_u64(v)
			}

			if res.kind != ExactValue_Invalid {
				operand.mode = Addressing_Constant
				operand.value = res
			}
		}

	case BuiltinProc_byte_swap:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		if is_type_simd_vector(x.type) {
			elem := base_array_type(x.type)
			if !is_type_integer_like(elem) {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"#simd values passed to '%s' must have an element of an integer-like type (integer, boolean, enum, bit_set), got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
			}
		} else if !is_type_integer_like(x.type) && !is_type_float(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Values passed to '%s' must be an integer-like type (integer, boolean, enum, bit_set) or float, got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
		} else if x.type == t_llvm_bool {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Invalid type passed to '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
		}
		// An untyped constant is integer-like, so it reaches the size check below, and
		// `type_size_of` asserts on a type that has no size.
		// no-op on typed types
		convert_to_typed(c, &x, default_type(x.type))
		if x.mode == Addressing_Invalid {
			return false
		}

		sz := type_size_of(x.type)
		if sz < 2 {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Type passed to '%s' must be at least 2 bytes, got %s with size of %d",
				builtin_name,
				strings.to_string(xts),
				sz,
			)
			gb_string_free(xts)
		}

		operand.mode = Addressing_Value
		operand.type = default_type(x.type)

	case BuiltinProc_overflow_add,
	     BuiltinProc_overflow_sub,
	     BuiltinProc_overflow_mul:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		check_expr(c, &y, ce.args[1])
		if x.mode == Addressing_Invalid {
			return false
		}
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, y.type)
		if is_type_untyped(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected a typed integer for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}
		if !is_type_integer(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected an integer for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}
		ct := core_type(x.type)
		if is_type_different_to_arch_endianness(ct) {
			assert(ct.kind == Type_Basic)
			if ct.Basic.flags & (BasicFlag_EndianLittle | BasicFlag_EndianBig) != 0 {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"Expected an integer type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
				return false
			}
		}
		if !are_types_identical(x.type, y.type) {
			xts := type_to_string(x.type)
			yts := type_to_string(y.type)
			error(
				x.expr,
				"Mismatched types for '%s', got %s vs %s",
				builtin_name,
				strings.to_string(xts),
				strings.to_string(yts),
			)
			gb_string_free(yts)
			gb_string_free(xts)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = make_optional_ok_type(default_type(x.type), true)

	case BuiltinProc_saturating_add, BuiltinProc_saturating_sub:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		check_expr(c, &y, ce.args[1])
		if x.mode == Addressing_Invalid {
			return false
		}
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, y.type)
		if is_type_untyped(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected a typed integer for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}
		if !is_type_integer(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected an integer for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}
		ct := core_type(x.type)
		if is_type_different_to_arch_endianness(ct) {
			assert(ct.kind == Type_Basic)
			if ct.Basic.flags & (BasicFlag_EndianLittle | BasicFlag_EndianBig) != 0 {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"Expected an integer type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
				return false
			}
		}
		if !are_types_identical(x.type, y.type) {
			xts := type_to_string(x.type)
			yts := type_to_string(y.type)
			error(
				x.expr,
				"Mismatched types for '%s', got %s vs %s",
				builtin_name,
				strings.to_string(xts),
				strings.to_string(yts),
			)
			gb_string_free(yts)
			gb_string_free(xts)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = default_type(x.type)

	case BuiltinProc_sqrt:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}

		elem := core_array_type(x.type)
		if !is_type_float(x.type) &&
		   !(is_type_simd_vector(x.type) && is_type_float(elem)) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected a floating point or #simd vector value for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		} else if is_type_different_to_arch_endianness(elem) {
			assert(elem.kind == Type_Basic)
			if elem.Basic.flags & (BasicFlag_EndianLittle | BasicFlag_EndianBig) !=
			   0 {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"Expected a float type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
				return false
			}
		}
		if is_type_float(x.type) && x.mode == Addressing_Constant {
			v := exact_value_to_f64(x.value)

			operand.mode = Addressing_Constant
			operand.type = x.type
			operand.value = exact_value_float(math.sqrt(v))
			break
		}
		operand.mode = Addressing_Value
		operand.type = default_type(x.type)

	case BuiltinProc_fused_mul_add:
		x: Operand
		y: Operand
		z: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &z, ce.args[2])
		if z.mode == Addressing_Invalid {
			return false
		}

		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, y.type)
		if x.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &z, x.type)
		if z.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, z.type)
		if x.mode == Addressing_Invalid {
			return false
		}
		if is_type_untyped(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected a typed floating point value or #simd vector for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}

		elem := core_array_type(x.type)
		if !is_type_float(x.type) &&
		   !(is_type_simd_vector(x.type) && is_type_float(elem)) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected a floating point or #simd vector value for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}
		if is_type_different_to_arch_endianness(elem) {
			assert(elem.kind == Type_Basic)
			if elem.Basic.flags & (BasicFlag_EndianLittle | BasicFlag_EndianBig) !=
			   0 {
				xts := type_to_string(x.type)
				error(
					x.expr,
					"Expected a float type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(xts),
				)
				gb_string_free(xts)
				return false
			}
		}

		if !are_types_identical(x.type, y.type) ||
		   !are_types_identical(y.type, z.type) {
			xts := type_to_string(x.type)
			yts := type_to_string(y.type)
			zts := type_to_string(z.type)
			error(
				x.expr,
				"Mismatched types for '%s', got %s vs %s vs %s",
				builtin_name,
				strings.to_string(xts),
				strings.to_string(yts),
				strings.to_string(zts),
			)
			gb_string_free(zts)
			gb_string_free(yts)
			gb_string_free(xts)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = default_type(x.type)

	case BuiltinProc_mem_copy, BuiltinProc_mem_copy_non_overlapping:
		operand.mode = Addressing_NoValue
		operand.type = t_invalid

		dst: Operand
		src: Operand
		len_: Operand
		check_expr(c, &dst, ce.args[0])
		check_expr(c, &src, ce.args[1])
		check_expr(c, &len_, ce.args[2])
		if dst.mode == Addressing_Invalid {
			return false
		}
		if src.mode == Addressing_Invalid {
			return false
		}
		if len_.mode == Addressing_Invalid {
			return false
		}

		if !is_type_pointer(dst.type) && !is_type_multi_pointer(dst.type) {
			str := type_to_string(dst.type)
			error(
				dst.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if !is_type_pointer(src.type) && !is_type_multi_pointer(src.type) {
			str := type_to_string(src.type)
			error(
				src.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if !is_type_integer(len_.type) {
			str := type_to_string(len_.type)
			error(
				len_.expr,
				"Expected an integer value for the number of bytes for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

		// convert constant from BigInt to a type before `exact_value_to_i64`
		convert_to_typed(c, &len_, t_int)
		if len_.mode == Addressing_Invalid {
			return false
		}

		if len_.mode == Addressing_Constant {
			n := exact_value_to_i64(len_.value)
			if n < 0 {
				str := expr_to_string(len_.expr)
				error(
					len_.expr,
					"Expected a non-negative integer value for the number of bytes for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}

	case BuiltinProc_mem_zero, BuiltinProc_mem_zero_volatile:
		operand.mode = Addressing_NoValue
		operand.type = t_invalid

		ptr: Operand
		len_: Operand
		check_expr(c, &ptr, ce.args[0])
		check_expr(c, &len_, ce.args[1])
		if ptr.mode == Addressing_Invalid {
			return false
		}
		if len_.mode == Addressing_Invalid {
			return false
		}

		if !is_type_pointer(ptr.type) && !is_type_multi_pointer(ptr.type) {
			str := type_to_string(ptr.type)
			error(
				ptr.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if !is_type_integer(len_.type) {
			str := type_to_string(len_.type)
			error(
				len_.expr,
				"Expected an integer value for the number of bytes for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

		// convert constant from BigInt to a type before `exact_value_to_i64`
		convert_to_typed(c, &len_, t_int)
		if len_.mode == Addressing_Invalid {
			return false
		}

		if len_.mode == Addressing_Constant {
			n := exact_value_to_i64(len_.value)
			if n < 0 {
				str := expr_to_string(len_.expr)
				error(
					len_.expr,
					"Expected a non-negative integer value for the number of bytes for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}

	case BuiltinProc_ptr_offset:
		ptr: Operand
		offset: Operand
		check_expr(c, &ptr, ce.args[0])
		check_expr(c, &offset, ce.args[1])
		if ptr.mode == Addressing_Invalid {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}
		if offset.mode == Addressing_Invalid {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Value
		operand.type = ptr.type

		if !is_type_pointer(ptr.type) && !is_type_multi_pointer(ptr.type) {
			str := type_to_string(ptr.type)
			error(
				ptr.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if are_types_identical(core_type(ptr.type), t_rawptr) {
			str := type_to_string(ptr.type)
			error(
				ptr.expr,
				"Expected a dereferenceable pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if !is_type_integer(offset.type) {
			str := type_to_string(offset.type)
			error(
				offset.expr,
				"Expected an integer value for the offset parameter for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

	case BuiltinProc_ptr_sub:
		operand.mode = Addressing_NoValue
		operand.type = t_invalid

		ptr0: Operand
		ptr1: Operand
		check_expr(c, &ptr0, ce.args[0])
		check_expr(c, &ptr1, ce.args[1])
		if ptr0.mode == Addressing_Invalid {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}
		if ptr1.mode == Addressing_Invalid {
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_int

		if !is_type_pointer(ptr0.type) && !is_type_multi_pointer(ptr0.type) {
			str := type_to_string(ptr0.type)
			error(
				ptr0.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if are_types_identical(core_type(ptr0.type), t_rawptr) {
			str := type_to_string(ptr0.type)
			error(
				ptr0.expr,
				"Expected a dereferenceable pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

		if !is_type_pointer(ptr1.type) && !is_type_multi_pointer(ptr1.type) {
			str := type_to_string(ptr1.type)
			error(
				ptr1.expr,
				"Expected a pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if are_types_identical(core_type(ptr1.type), t_rawptr) {
			str := type_to_string(ptr1.type)
			error(
				ptr1.expr,
				"Expected a dereferenceable pointer value for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

		if !are_types_identical(ptr0.type, ptr1.type) {
			s1 := type_to_string(ptr0.type)
			s2 := type_to_string(ptr1.type)
			error(
				ptr0.expr,
				"Mismatched types for '%s', %s vs %s",
				builtin_name,
				strings.to_string(s1),
				strings.to_string(s2),
			)
			gb_string_free(s2)
			gb_string_free(s1)
			return false
		}

		elem := type_deref(ptr0.type)
		if type_size_of(elem) == 0 {
			str := type_to_string(ptr0.type)
			error(
				ptr0.expr,
				"Expected a pointer to a non-zero sized element for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

	case BuiltinProc_atomic_type_is_lock_free:
		expr := ce.args[0]
		o: Operand
		check_expr_or_type(c, &o, expr, nil)

		if o.mode == Addressing_Builtin {
			error(
				o.expr,
				"'%s' of a built-in procedure cannot be determined",
				builtin_name,
			)
			return false
		}
		if o.mode == Addressing_Invalid {
			return false
		}
		if o.type == nil || o.type == t_invalid || is_type_asm_proc(o.type) {
			error(o.expr, "Invalid argument to '%s'", builtin_name)
			return false
		}
		if is_type_polymorphic(o.type) {
			error(
				o.expr,
				"'%s' of polymorphic type cannot be determined",
				builtin_name,
			)
			return false
		}
		if is_type_untyped(o.type) {
			error(o.expr, "'%s' of untyped type is not allowed", builtin_name)
			return false
		}
		t := o.type
		is_lock_free := is_type_lock_free(t)

		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool
		operand.value = exact_value_bool(is_lock_free)

	case BuiltinProc_atomic_thread_fence, BuiltinProc_atomic_signal_fence:
		memory_order: OdinAtomicMemoryOrder
		if !check_atomic_memory_order_argument(
			c,
			ce.args[0],
			builtin_name,
			&memory_order,
		) {
			return false
		}
		#partial switch memory_order {
		case OdinAtomicMemoryOrder_acquire,
		     OdinAtomicMemoryOrder_release,
		     OdinAtomicMemoryOrder_acq_rel,
		     OdinAtomicMemoryOrder_seq_cst:
		case:
			error(
				ce.args[0],
				"Illegal memory ordering for '%s', got .%s",
				builtin_name,
				OdinAtomicMemoryOrder_strings[memory_order],
			)
		}

		operand.mode = Addressing_NoValue

	case BuiltinProc_volatile_store,
	     BuiltinProc_unaligned_store,
	     BuiltinProc_non_temporal_store,
	     BuiltinProc_atomic_store:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if BuiltinProcId(id) == BuiltinProc_atomic_store &&
		   !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_assignment(c, &x, elem, builtin_name)

		operand.type = nil
		operand.mode = Addressing_NoValue

	case BuiltinProc_atomic_store_explicit:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_assignment(c, &x, elem, builtin_name)

		memory_order: OdinAtomicMemoryOrder
		if !check_atomic_memory_order_argument(
			c,
			ce.args[2],
			builtin_name,
			&memory_order,
		) {
			return false
		}
		#partial switch memory_order {
		case OdinAtomicMemoryOrder_consume,
		     OdinAtomicMemoryOrder_acquire,
		     OdinAtomicMemoryOrder_acq_rel:
			error(
				ce.args[2],
				"Illegal memory order .%s for '%s'",
				OdinAtomicMemoryOrder_strings[memory_order],
				builtin_name,
			)
		}

		operand.type = nil
		operand.mode = Addressing_NoValue

	case BuiltinProc_volatile_load,
	     BuiltinProc_unaligned_load,
	     BuiltinProc_non_temporal_load,
	     BuiltinProc_atomic_load:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if BuiltinProcId(id) == BuiltinProc_atomic_load &&
		   !check_atomic_ptr_argument(operand, builtin_name, elem, false) {
			return false
		}

		operand.type = elem
		operand.mode = Addressing_Value

	case BuiltinProc_atomic_load_explicit:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, false) {
			return false
		}

		memory_order: OdinAtomicMemoryOrder
		if !check_atomic_memory_order_argument(
			c,
			ce.args[1],
			builtin_name,
			&memory_order,
		) {
			return false
		}

		#partial switch memory_order {
		case OdinAtomicMemoryOrder_release, OdinAtomicMemoryOrder_acq_rel:
			error(
				ce.args[1],
				"Illegal memory order .%s for '%s'",
				OdinAtomicMemoryOrder_strings[memory_order],
				builtin_name,
			)
		}

		operand.type = elem
		operand.mode = Addressing_Value

	case BuiltinProc_atomic_add,
	     BuiltinProc_atomic_sub,
	     BuiltinProc_atomic_and,
	     BuiltinProc_atomic_nand,
	     BuiltinProc_atomic_or,
	     BuiltinProc_atomic_xor,
	     BuiltinProc_atomic_exchange:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_assignment(c, &x, elem, builtin_name)

		t := type_deref(operand.type)
		if BuiltinProcId(id) != BuiltinProc_atomic_exchange {
			if !is_type_integer_like(t) {
				str := type_to_string(t)
				error(
					operand.expr,
					"Expected an integer type for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			} else if is_type_different_to_arch_endianness(t) {
				str := type_to_string(t)
				error(
					operand.expr,
					"Expected an integer type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}

		operand.type = elem
		operand.mode = Addressing_Value

	case BuiltinProc_atomic_add_explicit,
	     BuiltinProc_atomic_sub_explicit,
	     BuiltinProc_atomic_and_explicit,
	     BuiltinProc_atomic_nand_explicit,
	     BuiltinProc_atomic_or_explicit,
	     BuiltinProc_atomic_xor_explicit,
	     BuiltinProc_atomic_exchange_explicit:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_assignment(c, &x, elem, builtin_name)

		if !check_atomic_memory_order_argument(c, ce.args[2], builtin_name, nil) {
			return false
		}

		t := type_deref(operand.type)
		if BuiltinProcId(id) != BuiltinProc_atomic_exchange_explicit {
			if !is_type_integer_like(t) {
				str := type_to_string(t)
				error(
					operand.expr,
					"Expected an integer type for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			} else if is_type_different_to_arch_endianness(t) {
				str := type_to_string(t)
				error(
					operand.expr,
					"Expected an integer type of the same platform endianness for '%s', got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
			}
		}

		operand.type = elem
		operand.mode = Addressing_Value

	case BuiltinProc_atomic_compare_exchange_strong,
	     BuiltinProc_atomic_compare_exchange_weak:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		y: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_expr_with_type_hint(c, &y, ce.args[2], elem)
		check_assignment(c, &x, elem, builtin_name)
		check_assignment(c, &y, elem, builtin_name)

		t := type_deref(operand.type)
		if !is_type_comparable(t) {
			str := type_to_string(t)
			error(
				operand.expr,
				"Expected a comparable type for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
		}

		operand.mode = Addressing_OptionalOk
		operand.type = elem

	case BuiltinProc_atomic_compare_exchange_strong_explicit,
	     BuiltinProc_atomic_compare_exchange_weak_explicit:
		elem: ^Type
		if !is_type_normal_pointer(operand.type, &elem) {
			error(operand.expr, "Expected a pointer for '%s'", builtin_name)
			return false
		}
		if !check_atomic_ptr_argument(operand, builtin_name, elem, true) {
			return false
		}
		x: Operand
		y: Operand
		check_expr_with_type_hint(c, &x, ce.args[1], elem)
		check_expr_with_type_hint(c, &y, ce.args[2], elem)
		check_assignment(c, &x, elem, builtin_name)
		check_assignment(c, &y, elem, builtin_name)

		success_memory_order: OdinAtomicMemoryOrder
		failure_memory_order: OdinAtomicMemoryOrder
		if !check_atomic_memory_order_argument(
			c,
			ce.args[3],
			builtin_name,
			&success_memory_order,
			"success ordering",
		) {
			return false
		}
		if !check_atomic_memory_order_argument(
			c,
			ce.args[4],
			builtin_name,
			&failure_memory_order,
			"failure ordering",
		) {
			return false
		}

		t := type_deref(operand.type)
		if !is_type_comparable(t) {
			str := type_to_string(t)
			error(
				operand.expr,
				"Expected a comparable type for '%s', got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
		}

		invalid_combination := false

		#partial switch success_memory_order {
		case OdinAtomicMemoryOrder_relaxed, OdinAtomicMemoryOrder_release:
			if failure_memory_order != OdinAtomicMemoryOrder_relaxed {
				invalid_combination = true
			}
		case OdinAtomicMemoryOrder_consume:
			#partial switch failure_memory_order {
			case OdinAtomicMemoryOrder_relaxed, OdinAtomicMemoryOrder_consume:
			case:
				invalid_combination = true
			}
		case OdinAtomicMemoryOrder_acquire, OdinAtomicMemoryOrder_acq_rel:
			#partial switch failure_memory_order {
			case OdinAtomicMemoryOrder_relaxed,
			     OdinAtomicMemoryOrder_consume,
			     OdinAtomicMemoryOrder_acquire:
			case:
				invalid_combination = true
			}
		case OdinAtomicMemoryOrder_seq_cst:
			#partial switch failure_memory_order {
			case OdinAtomicMemoryOrder_relaxed,
			     OdinAtomicMemoryOrder_consume,
			     OdinAtomicMemoryOrder_acquire,
			     OdinAtomicMemoryOrder_seq_cst:
			case:
				invalid_combination = true
			}
		case:
			invalid_combination = true
		}

		if invalid_combination {
			error(
				ce.args[3],
				"Illegal memory order pairing for '%s', success = .%s, failure = .%s",
				builtin_name,
				OdinAtomicMemoryOrder_strings[success_memory_order],
				OdinAtomicMemoryOrder_strings[failure_memory_order],
			)
		}

		operand.mode = Addressing_OptionalOk
		operand.type = elem

	case BuiltinProc_fixed_point_mul,
	     BuiltinProc_fixed_point_div,
	     BuiltinProc_fixed_point_mul_sat,
	     BuiltinProc_fixed_point_div_sat:
		x: Operand
		y: Operand
		z: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &y, ce.args[1])
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, y.type)
		if x.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		if x.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(x.type, y.type) {
			xts := type_to_string(x.type)
			yts := type_to_string(y.type)
			error(
				x.expr,
				"Mismatched types for '%s', %s vs %s",
				builtin_name,
				strings.to_string(xts),
				strings.to_string(yts),
			)
			gb_string_free(yts)
			gb_string_free(xts)
			return false
		}

		if !is_type_integer(x.type) || is_type_untyped(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Expected an integer type for '%s', got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			return false
		}

		check_expr(c, &z, ce.args[2])
		if z.mode == Addressing_Invalid {
			return false
		}
		if z.mode != Addressing_Constant || !is_type_integer(z.type) {
			error(
				z.expr,
				"Expected a constant integer for the scale in '%s'",
				builtin_name,
			)
			return false
		}
		// convert constant from BigInt to a type before `exact_value_to_i64`
		convert_to_typed(c, &z, t_int)
		if z.mode == Addressing_Invalid {
			return false
		}
		n := exact_value_to_i64(z.value)
		if n < 0 {
			error(
				z.expr,
				"Scale parameter in '%s' must not be negative, got %d",
				builtin_name,
				n,
			)
			return false
		}
		sz := 8 * type_size_of(x.type)
		if n > sz {
			error(
				z.expr,
				"Scale parameter in '%s' is larger than the base integer bit width, got %d, expected a maximum of %d",
				builtin_name,
				n,
				sz,
			)
			return false
		}
		// the sign bit cannot hold a fraction bit
		if n == sz && !is_type_unsigned(x.type) {
			error(
				z.expr,
				"Scale parameter in '%s' must be less than the bit width of a signed integer, got %d, expected a maximum of %d",
				builtin_name,
				n,
				sz - 1,
			)
			return false
		}

		if sz >= 64 {
			if is_type_unsigned(x.type) || is_type_unsigned(y.type) {
				add_package_dependency(c, "runtime", "umodti3", true)
				add_package_dependency(c, "runtime", "udivti3", true)
			} else {
				add_package_dependency(c, "runtime", "modti3", true)
				add_package_dependency(c, "runtime", "divti3", true)
			}
		}

		operand.type = x.type
		operand.mode = Addressing_Value

	case BuiltinProc_expect:
		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		check_expr(c, &y, ce.args[1])
		if x.mode == Addressing_Invalid {
			return false
		}
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &y, x.type)
		if y.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &x, y.type)
		if !are_types_identical(x.type, y.type) {
			xts := type_to_string(x.type)
			yts := type_to_string(y.type)
			error(
				x.expr,
				"Mismatched types for '%s', %s vs %s",
				builtin_name,
				strings.to_string(xts),
				strings.to_string(yts),
			)
			gb_string_free(yts)
			gb_string_free(xts)
			operand^ = x // minimize error propagation
			return true
		}

		if !is_type_integer_like(x.type) {
			xts := type_to_string(x.type)
			error(
				x.expr,
				"Values passed to '%s' must be an integer-like type (integer, boolean, enum, bit_set), got %s",
				builtin_name,
				strings.to_string(xts),
			)
			gb_string_free(xts)
			operand^ = x
			return true
		}

		if y.mode != Addressing_Constant {
			error(
				y.expr,
				"Second argument to '%s' must be constant as it is the expected value",
				builtin_name,
			)
		}

		if x.mode == Addressing_Constant {
			// NOTE(bill): just completely ignore this intrinsic entirely
			operand^ = x
			return true
		}

		operand.mode = Addressing_Value
		operand.type = x.type

	case BuiltinProc_likely, BuiltinProc_unlikely:
		x: Operand
		check_expr(c, &x, ce.args[0])
		if x.mode == Addressing_Invalid {
			return false
		}
		if !is_type_boolean(x.type) {
			xt := type_to_string(x.type)
			error(
				x.expr,
				"Expected a boolean expression to '%s', got %s",
				builtin_name,
				strings.to_string(xt),
			)
			gb_string_free(xt)
			operand^ = x // minimize error propagation
			return true
		}

		if x.mode == Addressing_Constant {
			// NOTE(bill): just completely ignore this intrinsic entirely
			operand^ = x
			return true
		}

		operand.mode = Addressing_Value
		operand.type = x.type

	case BuiltinProc_prefetch_read_instruction,
	     BuiltinProc_prefetch_read_data,
	     BuiltinProc_prefetch_write_instruction,
	     BuiltinProc_prefetch_write_data:
		operand.mode = Addressing_NoValue
		operand.type = nil

		x: Operand
		y: Operand
		check_expr(c, &x, ce.args[0])
		check_expr(c, &y, ce.args[1])
		if x.mode == Addressing_Invalid {
			return false
		}
		if y.mode == Addressing_Invalid {
			return false
		}
		check_assignment(c, &x, t_rawptr, builtin_name)
		if x.mode == Addressing_Invalid {
			return false
		}
		if y.mode != Addressing_Constant || !is_type_integer(y.type) {
			error(
				y.expr,
				"Second argument to '%s' representing the locality must be an integer in the range 0..=3",
				builtin_name,
			)
			return false
		}
		// convert constant from BigInt to a type before `exact_value_to_i64`
		convert_to_typed(c, &y, t_int)
		if y.mode == Addressing_Invalid {
			return false
		}
		locality := exact_value_to_i64(y.value)
		if !(0 <= locality && locality <= 3) {
			error(
				y.expr,
				"Second argument to '%s' representing the locality must be an integer in the range 0..=3",
				builtin_name,
			)
			return false
		}

	case BuiltinProc_syscall:
		convert_to_typed(c, operand, t_uintptr)
		if !is_type_uintptr(operand.type) {
			t := type_to_string(operand.type)
			error(
				operand.expr,
				"Argument 0 must be of type 'uintptr', got %s",
				strings.to_string(t),
			)
			gb_string_free(t)
		}
		for i in 1 ..< len(ce.args) {
			x: Operand
			check_expr(c, &x, ce.args[i])
			if x.mode != Addressing_Invalid {
				convert_to_typed(c, &x, t_uintptr)
			}
			convert_to_typed(c, &x, t_uintptr)
			if !is_type_uintptr(x.type) {
				t := type_to_string(x.type)
				error(
					x.expr,
					"Argument %d must be of type 'uintptr', got %s",
					i,
					strings.to_string(t),
				)
				gb_string_free(t)
			}
		}

		max_arg_count := 32

		#partial switch build_context.metrics.os {
		case TargetOs_darwin, TargetOs_linux:
			#partial switch build_context.metrics.arch {
			case TargetArch_i386, TargetArch_amd64, TargetArch_arm64:
				max_arg_count = 7
			}
		case:
			error(
				call,
				"'%s' is not supported on this platform (%s)",
				builtin_name,
				target_os_names[build_context.metrics.os],
			)
		}

		if len(ce.args) > max_arg_count {
			error(
				ast_end_token(call),
				"'%s' has a maximum of %d arguments on this platform (%s), got %d",
				builtin_name,
				max_arg_count,
				target_os_names[build_context.metrics.os],
				len(ce.args),
			)
		}

		operand.mode = Addressing_Value
		operand.type = t_uintptr
		return true

	case BuiltinProc_syscall_bsd:
		convert_to_typed(c, operand, t_uintptr)
		if !is_type_uintptr(operand.type) {
			t := type_to_string(operand.type)
			error(
				operand.expr,
				"Argument 0 must be of type 'uintptr', got %s",
				strings.to_string(t),
			)
			gb_string_free(t)
		}
		for i in 1 ..< len(ce.args) {
			x: Operand
			check_expr(c, &x, ce.args[i])
			if x.mode != Addressing_Invalid {
				convert_to_typed(c, &x, t_uintptr)
			}
			convert_to_typed(c, &x, t_uintptr)
			if !is_type_uintptr(x.type) {
				t := type_to_string(x.type)
				error(
					x.expr,
					"Argument %d must be of type 'uintptr', got %s",
					i,
					strings.to_string(t),
				)
				gb_string_free(t)
			}
		}

		max_arg_count := 32

		#partial switch build_context.metrics.os {
		case TargetOs_freebsd, TargetOs_netbsd, TargetOs_openbsd:
			#partial switch build_context.metrics.arch {
			case TargetArch_amd64, TargetArch_arm64:
				max_arg_count = 7
			}
		case:
			error(
				call,
				"'%s' is not supported on this platform (%s)",
				builtin_name,
				target_os_names[build_context.metrics.os],
			)
		}

		if len(ce.args) > max_arg_count {
			error(
				ast_end_token(call),
				"'%s' has a maximum of %d arguments on this platform (%s), got %d",
				builtin_name,
				max_arg_count,
				target_os_names[build_context.metrics.os],
				len(ce.args),
			)
		}

		operand.mode = Addressing_Value
		operand.type = make_optional_ok_type(t_uintptr, true)
		return true

	case BuiltinProc_type_base_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
		} else {
			operand.type = base_type(operand.type)
		}
		operand.mode = Addressing_Type

	case BuiltinProc_type_core_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
		} else {
			operand.type = core_type(operand.type)
		}
		operand.mode = Addressing_Type

	case BuiltinProc_type_elem_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			#partial switch bt.kind {
			case Type_Basic:
				#partial switch bt.Basic.kind {
				case Basic_complex32:
					operand.type = t_f16
				case Basic_complex64:
					operand.type = t_f32
				case Basic_complex128:
					operand.type = t_f64
				case Basic_quaternion64:
					operand.type = t_f16
				case Basic_quaternion128:
					operand.type = t_f32
				case Basic_quaternion256:
					operand.type = t_f64
				}
			case Type_Pointer:
				operand.type = bt.Pointer.elem
			case Type_Array:
				operand.type = bt.Array.elem
			case Type_EnumeratedArray:
				operand.type = bt.EnumeratedArray.elem
			case Type_Slice:
				operand.type = bt.Slice.elem
			case Type_DynamicArray:
				operand.type = bt.DynamicArray.elem
			case Type_FixedCapacityDynamicArray:
				operand.type = bt.FixedCapacityDynamicArray.elem
			case Type_SimdVector:
				operand.type = bt.SimdVector.elem
			}
		}
		operand.mode = Addressing_Type

	case BuiltinProc_type_convert_variants_to_pointers:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			if is_type_polymorphic(bt) {
				// IGNORE polymorphic types
				return true
			} else if bt.kind != Type_Union {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected a union type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)

				operand.mode = Addressing_Invalid
				operand.type = t_invalid
				return false
			} else if bt.Union.is_polymorphic {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected a non-polymorphic union type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)

				operand.mode = Addressing_Invalid
				operand.type = t_invalid
				return false
			}

			new_type := alloc_type_union()
			variants := permanent_slice_make(^Type, len(bt.Union.variants))
			for i in 0 ..< len(bt.Union.variants) {
				variants[i] = alloc_type_pointer(bt.Union.variants[i])
			}
			new_type.Union.variants = variants
			wait_signal_set(&new_type.Union.variants_wait_signal) // built directly, not via check_union_type

			// NOTE(bill): Is this even correct?
			new_type.Union.node = operand.expr
			new_type.Union.scope = bt.Union.scope
			if bt.Union.kind == UnionType_no_nil {
				new_type.Union.kind = UnionType_no_nil
			}

			operand.type = new_type
		}
		operand.mode = Addressing_Type

	case BuiltinProc_type_integer_to_unsigned:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			return false
		}

		if is_type_polymorphic(operand.type) {
			t := type_to_string(operand.type)
			error(
				operand.expr,
				"Expected a non-polymorphic type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		{
			bt := base_type(operand.type)

			if bt.kind != Type_Basic ||
			   (bt.Basic.flags & BasicFlag_Unsigned) != 0 ||
			   (bt.Basic.flags & BasicFlag_Integer) == 0 {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected a signed integer type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}

			if (bt.Basic.flags & BasicFlag_Untyped) != 0 {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected a non-untyped integer type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}

			if bt.Basic.kind == Basic_rune {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Type %s does not have an unsigned integer mapping for '%s'",
					strings.to_string(t),
					builtin_name,
				)
				gb_string_free(t)
				return false
			}

			u_type := &basic_types[BasicKind(int(bt.Basic.kind) + 1)]

			operand.type = u_type
		}

	case BuiltinProc_type_integer_to_signed:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			return false
		}

		if is_type_polymorphic(operand.type) {
			t := type_to_string(operand.type)
			error(
				operand.expr,
				"Expected a non-polymorphic type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		{
			bt := base_type(operand.type)

			if bt.kind != Type_Basic ||
			   (bt.Basic.flags & BasicFlag_Unsigned) == 0 ||
			   (bt.Basic.flags & BasicFlag_Integer) == 0 {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected an unsigned integer type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}

			if (bt.Basic.flags & BasicFlag_Untyped) != 0 {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Expected a non-untyped integer type for '%s', got %s",
					builtin_name,
					strings.to_string(t),
				)
				gb_string_free(t)
				return false
			}

			if bt.Basic.kind == Basic_uintptr {
				t := type_to_string(operand.type)
				error(
					operand.expr,
					"Type %s does not have a signed integer mapping for '%s'",
					strings.to_string(t),
					builtin_name,
				)
				gb_string_free(t)
				return false
			}

			u_type := &basic_types[BasicKind(int(bt.Basic.kind) - 1)]

			operand.type = u_type
		}

	case BuiltinProc_type_merge:
		operand.mode = Addressing_Type
		operand.type = t_invalid

		x: Operand
		y: Operand
		check_expr_or_type(c, &x, ce.args[0], nil)
		check_expr_or_type(c, &y, ce.args[1], nil)
		if x.mode != Addressing_Type {
			error(x.expr, "Expected a type for '%s'", builtin_name)
			return false
		}
		if y.mode != Addressing_Type {
			error(y.expr, "Expected a type for '%s'", builtin_name)
			return false
		}

		if is_type_polymorphic(x.type) {
			t := type_to_string(x.type)
			error(
				x.expr,
				"Expected a non-polymorphic type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		if is_type_polymorphic(y.type) {
			t := type_to_string(y.type)
			error(
				y.expr,
				"Expected a non-polymorphic type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		if !is_type_union(x.type) {
			t := type_to_string(x.type)
			error(
				x.expr,
				"Expected a union type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		if !is_type_union(y.type) {
			t := type_to_string(y.type)
			error(
				y.expr,
				"Expected a union type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		ux := base_type(x.type)
		uy := base_type(y.type)
		assert(ux.kind == Type_Union)
		assert(uy.kind == Type_Union)

		custom_align := max(ux.Union.custom_align, uy.Union.custom_align)
		if ux.Union.kind != uy.Union.kind {
			error(
				x.expr,
				"Union kinds must match, got %s vs %s",
				union_type_kind_strings[ux.Union.kind],
				union_type_kind_strings[uy.Union.kind],
			)
		}

		merged_union := alloc_type_union()

		merged_union.Union.node = call
		merged_union.Union.scope = create_scope(c.info, c.scope)
		merged_union.Union.kind = ux.Union.kind
		merged_union.Union.custom_align = custom_align

		variants := make(
			[dynamic]^Type,
			0,
			len(ux.Union.variants) + len(uy.Union.variants),
			permanent_allocator(),
		)
		for t in ux.Union.variants {
			append(&variants, t)
		}
		for t in uy.Union.variants {
			ok := true
			for other_t in ux.Union.variants {
				if are_types_identical(other_t, t) {
					ok = false
					break
				}
			}
			if ok {
				append(&variants, t)
			}

		}
		merged_union.Union.variants = variants[:]
		wait_signal_set(&merged_union.Union.variants_wait_signal) // built directly, not via check_union_type

		operand.mode = Addressing_Type
		operand.type = merged_union

	case BuiltinProc_type_is_boolean,
	     BuiltinProc_type_is_bit_field,
	     BuiltinProc_type_is_integer,
	     BuiltinProc_type_is_rune,
	     BuiltinProc_type_is_float,
	     BuiltinProc_type_is_complex,
	     BuiltinProc_type_is_quaternion,
	     BuiltinProc_type_is_string,
	     BuiltinProc_type_is_string16,
	     BuiltinProc_type_is_cstring,
	     BuiltinProc_type_is_cstring16,
	     BuiltinProc_type_is_typeid,
	     BuiltinProc_type_is_any,
	     BuiltinProc_type_is_endian_platform,
	     BuiltinProc_type_is_endian_little,
	     BuiltinProc_type_is_endian_big,
	     BuiltinProc_type_is_unsigned,
	     BuiltinProc_type_is_numeric,
	     BuiltinProc_type_is_ordered,
	     BuiltinProc_type_is_ordered_numeric,
	     BuiltinProc_type_is_indexable,
	     BuiltinProc_type_is_sliceable,
	     BuiltinProc_type_is_comparable,
	     BuiltinProc_type_is_simple_compare, // easily compared using memcmp
	     BuiltinProc_type_is_nearly_simple_compare, // easily compared using memcmp (including floats)
	     BuiltinProc_type_is_dereferenceable,
	     BuiltinProc_type_is_valid_map_key,
	     BuiltinProc_type_is_valid_matrix_elements,
	     BuiltinProc_type_is_named,
	     BuiltinProc_type_is_pointer,
	     BuiltinProc_type_is_multi_pointer,
	     BuiltinProc_type_is_array,
	     BuiltinProc_type_is_enumerated_array,
	     BuiltinProc_type_is_slice,
	     BuiltinProc_type_is_dynamic_array,
	     BuiltinProc_type_is_map,
	     BuiltinProc_type_is_struct,
	     BuiltinProc_type_is_union,
	     BuiltinProc_type_is_enum,
	     BuiltinProc_type_is_proc,
	     BuiltinProc_type_is_bit_set,
	     BuiltinProc_type_is_simd_vector,
	     BuiltinProc_type_is_matrix,
	     BuiltinProc_type_is_raw_union,
	     BuiltinProc_type_is_fixed_capacity_dynamic_array,
	     BuiltinProc_type_is_internally_pointer_like,
	     BuiltinProc_type_is_specialized_polymorphic_record,
	     BuiltinProc_type_is_unspecialized_polymorphic_record,
	     BuiltinProc_type_has_nil:
		assert(
			i32(BuiltinProc__type_simple_boolean_begin) < id &&
			id < i32(BuiltinProc__type_simple_boolean_end),
		)

		operand.value = exact_value_bool(false)
		if operand.mode != Addressing_Type {
			str := expr_to_string(ce.args[0])
			error(
				operand.expr,
				"Expected a type for '%s', got '%s'",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
		} else {
			i := id - i32(BuiltinProc__type_simple_boolean_begin)
			procedure := builtin_type_is_procs[i]
			assert(procedure != nil, builtin_name)
			ok := procedure(operand.type)
			operand.value = exact_value_bool(ok)
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

	case BuiltinProc_type_is_matrix_row_major,
	     BuiltinProc_type_is_matrix_column_major:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if type.kind != Type_Matrix {
			s := type_to_string(bt)
			error(
				ce.args[0],
				"Expected a matrix type for '%s', got '%s'",
				builtin_name,
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		if BuiltinProcId(id) == BuiltinProc_type_is_matrix_row_major {
			operand.value = exact_value_bool(bt.Matrix.is_row_major == true)
		} else {
			operand.value = exact_value_bool(bt.Matrix.is_row_major == false)
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

	case BuiltinProc_type_has_field:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		x: Operand
		check_expr(c, &x, ce.args[1])

		if !is_type_string(x.type) ||
		   x.mode != Addressing_Constant ||
		   x.value.kind != ExactValue_String {
			error(ce.args[1], "Expected a constant string for field argument")
			return false
		}

		field_name := string_interner_insert(x.value.value_string)

		sel := lookup_field(type, field_name, false)
		operand.mode = Addressing_Constant
		operand.value = exact_value_bool(len(sel.index) != 0)
		operand.type = t_untyped_bool

	case BuiltinProc_type_has_shared_fields:
		u := check_type(c, ce.args[0])
		ut := base_type(u)
		if ut == nil || ut == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if ut.kind != Type_Struct || ut.Struct.soa_kind != StructSoa_None {
			t := type_to_string(ut)
			error(
				ce.args[0],
				"Expected a struct type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		v := check_type(c, ce.args[1])
		vt := base_type(v)
		if vt == nil || vt == t_invalid {
			error(ce.args[1], "Expected a type for '%s'", builtin_name)
			return false
		}
		if vt.kind != Type_Struct || vt.Struct.soa_kind != StructSoa_None {
			t := type_to_string(vt)
			error(
				ce.args[1],
				"Expected a struct type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		is_shared := true

		for v_field in vt.Struct.fields {
			found := false
			for u_field in ut.Struct.fields {
				if v_field.token.string == u_field.token.string &&
				   are_types_identical(v_field.type, u_field.type) {
					found = true
					break
				}
			}

			if !found {
				is_shared = false
				break
			}
		}

		operand.mode = Addressing_Constant
		operand.value = exact_value_bool(is_shared)
		operand.type = t_untyped_bool

	case BuiltinProc_type_field_type:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		x: Operand
		check_expr(c, &x, ce.args[1])

		if !is_type_string(x.type) ||
		   x.mode != Addressing_Constant ||
		   x.value.kind != ExactValue_String {
			error(ce.args[1], "Expected a constant string for field argument")
			return false
		}

		field_name := string_interner_insert(x.value.value_string)

		sel := lookup_field(type, field_name, false)
		if len(sel.index) == 0 {
			t := type_to_string(type)
			error(
				ce.args[1],
				"'%s' is not a field of type %s",
				string_interner_load_cstring(field_name),
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		operand.mode = Addressing_Type
		operand.type = sel.entity.type

	case BuiltinProc_type_field_bit_offset, BuiltinProc_type_field_bit_size:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}

		if !is_type_bit_field(type) {
			error(operand.expr, "Expected a bit field type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		x: Operand
		check_expr(c, &x, ce.args[1])

		if !is_type_string(x.type) ||
		   x.mode != Addressing_Constant ||
		   x.value.kind != ExactValue_String {
			error(ce.args[1], "Expected a constant string for field argument")
			return false
		}

		field_name := string_interner_insert(x.value.value_string)

		bit_offset: i64
		bit_size: i64
		found := false
		for i in 0 ..< len(type.BitField.fields) {
			f := type.BitField.fields[i]
			if f.kind != Entity_Variable ||
			   (sync.atomic_load(&f.flags) & EntityFlag_Field) == 0 {
				continue
			}
			str := entity_interned_name(f)
			if field_name == str {
				bit_offset = i64(type.BitField.bit_offsets[i])
				bit_size = i64(type.BitField.bit_sizes[i])
				found = true
				break
			}
		}
		// A missing field would otherwise return 0, which is also the correct offset of the
		// first declared field, so the caller has nothing to test for.
		if !found {
			t := type_to_string(type)
			error(
				ce.args[1],
				"'%s' is not a field of type %s",
				string_interner_load_cstring(field_name),
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		value: i64
		#partial switch BuiltinProcId(id) {
		case BuiltinProc_type_field_bit_offset:
			value = bit_offset
		case BuiltinProc_type_field_bit_size:
			value = bit_size
		case:
			assert(false)
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer
		operand.value = exact_value_i64(value)

	case BuiltinProc_type_is_specialization_of:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}
		t := operand.type
		s: ^Type

		prev_ips := c.in_polymorphic_specialization
		c.in_polymorphic_specialization = true
		s = check_type(c, ce.args[1])
		c.in_polymorphic_specialization = prev_ips

		if s == t_invalid {
			error(ce.args[1], "Invalid specialization type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool
		is_specialization := false
		if !are_types_identical(s, t) {
			is_specialization = subst_check_specialization(
				c,
				s,
				t,
				/*modify_type*/
				false,
			)
		}
		operand.value = exact_value_bool(is_specialization)

	case BuiltinProc_type_is_variant_of:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		v := check_type(c, ce.args[1])

		u = base_type(u)
		assert(u.kind == Type_Union)

		is_variant := false

		for vt in u.Union.variants {
			if are_types_identical(v, vt) {
				is_variant = true
				break
			}
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool
		operand.value = exact_value_bool(is_variant)

	case BuiltinProc_type_union_tag_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u = base_type(u)
		assert(u.kind == Type_Union)

		operand.mode = Addressing_Type
		operand.type = union_tag_type(u)

	case BuiltinProc_type_union_tag_offset:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u = base_type(u)
		assert(u.kind == Type_Union)

		// NOTE(jakubtomsu): forces calculation of variant_block_size
		type_size_of(u)
		if sync.atomic_load(&u.Union.tag_size) == 0 {
			is_maybe_pointer := is_type_union_maybe_pointer(u)
			assert(is_maybe_pointer)
		} else {
			// NOTE(Jeroen): A tag offset of zero is perfectly fine if all members of the union are empty structs.
			//               What matters is that the tag size is > 0.
			assert(sync.atomic_load(&u.Union.tag_size) > 0)
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer
		operand.value = exact_value_i64(sync.atomic_load(&u.Union.variant_block_size))

	case BuiltinProc_type_union_base_tag_value:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u = base_type(u)
		assert(u.kind == Type_Union)

		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer
		operand.value = exact_value_i64(u.Union.kind == UnionType_no_nil ? 0 : 1)

	case BuiltinProc_type_bit_set_elem_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		bs := operand.type

		if !is_type_bit_set(bs) {
			error(operand.expr, "Expected a bit_set type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		bs = base_type(bs)
		assert(bs.kind == Type_BitSet)

		operand.mode = Addressing_Type
		operand.type = bs.BitSet.elem

	case BuiltinProc_type_bit_set_underlying_type:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		bs := operand.type

		if !is_type_bit_set(bs) {
			error(operand.expr, "Expected a bit_set type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		bs = base_type(bs)
		assert(bs.kind == Type_BitSet)

		operand.mode = Addressing_Type
		operand.type = bit_set_to_int(bs)

	case BuiltinProc_type_union_variant_count:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u = base_type(u)
		assert(u.kind == Type_Union)

		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer
		operand.value = exact_value_i64(i64(len(u.Union.variants)))

	case BuiltinProc_type_variant_type_of:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u = base_type(u)
		assert(u.kind == Type_Union)
		x: Operand
		check_expr_or_type(c, &x, ce.args[1], nil)
		if !is_type_integer(x.type) || x.mode != Addressing_Constant {
			error(call, "Expected a constant integer for '%s", builtin_name)
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}

		convert_to_typed(c, &x, t_int)
		if x.mode == Addressing_Invalid {
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}
		index := big_int_to_i64(&x.value.value_integer)
		if index < 0 || index >= i64(len(u.Union.variants)) {
			error(call, "Variant tag out of bounds index for '%s", builtin_name)
			operand.mode = Addressing_Type
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Type
		operand.type = u.Union.variants[index]

	case BuiltinProc_type_variant_index_of:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		u := operand.type

		if !is_type_union(u) {
			error(operand.expr, "Expected a union type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		v := check_type(c, ce.args[1])
		u = base_type(u)
		assert(u.kind == Type_Union)

		index: i64 = -1
		for i in 0 ..< len(u.Union.variants) {
			vt := u.Union.variants[i]
			if union_variant_index_types_equal(v, vt) {
				index = i64(i)
				break
			}
		}

		if index < 0 {
			error(operand.expr, "Expected a variant type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer
		operand.value = exact_value_i64(index)

	case BuiltinProc_type_struct_field_count:
		operand.value = exact_value_i64(0)
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a struct type for '%s'", builtin_name)
		} else if !is_type_struct(operand.type) {
			error(operand.expr, "Expected a struct type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			operand.value = exact_value_i64(i64(len(bt.Struct.fields)))
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer

	case BuiltinProc_type_soa_field_sizes:
		if operand.mode != Addressing_Type ||
		   !is_type_soa_struct(operand.type) ||
		   is_type_polymorphic(operand.type) {
			error(operand.expr, "Expected an #soa type for '%s'", builtin_name)
			operand.mode = Addressing_Invalid
			operand.type = t_invalid
			return false
		}
		operand.mode = Addressing_Value
		operand.type = alloc_type_pointer(
			alloc_type_array(t_int, i64(soa_field_count(operand.type))),
		)

	case BuiltinProc_type_struct_has_implicit_padding:
		operand.value = exact_value_bool(false)
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a struct type for '%s'", builtin_name)
		} else if !is_type_struct(operand.type) &&
		   !is_type_soa_struct(operand.type) {
			error(operand.expr, "Expected a struct type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			if bt.Struct.is_packed {
				operand.value = exact_value_bool(false)
			} else if len(bt.Struct.fields) != 0 {
				size := type_size_of(bt)
				field_type: ^Type
				last_offset := type_offset_of(
					bt,
					i64(len(bt.Struct.fields) - 1),
					&field_type,
				)
				if last_offset + type_size_of(field_type) < size {
					operand.value = exact_value_bool(true)
				} else {
					packed_size := type_size_of_struct_pretend_is_packed(bt)
					operand.value = exact_value_bool(packed_size < size)
				}
			}
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

	case BuiltinProc_type_proc_parameter_count:
		operand.value = exact_value_i64(0)
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
		} else if !is_type_proc(operand.type) {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			operand.value = exact_value_i64(i64(bt.Proc.param_count))
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer

	case BuiltinProc_type_proc_return_count:
		operand.value = exact_value_i64(0)
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
		} else if !is_type_proc(operand.type) {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
		} else {
			bt := base_type(operand.type)
			operand.value = exact_value_i64(i64(bt.Proc.result_count))
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer

	case BuiltinProc_type_proc_parameter_type:
		if operand.mode != Addressing_Type || !is_type_proc(operand.type) {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
			return false
		} else {
			if is_type_polymorphic(operand.type) {
				error(
					operand.expr,
					"Expected a non-polymorphic procedure type for '%s'",
					builtin_name,
				)
				return false
			}

			op: Operand
			check_expr(c, &op, ce.args[1])
			if op.mode != Addressing_Constant || !is_type_integer(op.type) {
				error(
					op.expr,
					"Expected a constant integer for the index of procedure parameter value",
				)
				return false
			}

			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &op, t_int)
			if op.mode == Addressing_Invalid {
				return false
			}
			index := exact_value_to_i64(op.value)
			if index < 0 {
				error(
					op.expr,
					"Expected a non-negative integer for the index of procedure parameter value, got %d",
					index,
				)
				return false
			}

			param: ^Entity
			count: i64

			bt := base_type(operand.type)
			if bt.kind == Type_Proc {
				count = i64(bt.Proc.param_count)
				if index < count {
					param = bt.Proc.params.Tuple.variables[int(index)]
				}
			}

			if index >= count {
				error(
					op.expr,
					"Index of procedure parameter value out of bounds, expected 0..<%d, got %d",
					count,
					index,
				)
				return false
			}
			assert(param != nil)
			#partial switch param.kind {
			case Entity_Constant:
				operand.mode = Addressing_Constant
				operand.type = param.type
				operand.value = param.Constant.value
			case Entity_TypeName, Entity_Variable:
				operand.mode = Addressing_Type
				operand.type = param.type
			case:
				fmt.panicf("Unhandled procedure entity type %d", int(param.kind))
			}
		}

	case BuiltinProc_type_proc_return_type:
		if operand.mode != Addressing_Type || !is_type_proc(operand.type) {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
			return false
		} else {
			if is_type_polymorphic(operand.type) {
				error(
					operand.expr,
					"Expected a non-polymorphic procedure type for '%s'",
					builtin_name,
				)
				return false
			}

			op: Operand
			check_expr(c, &op, ce.args[1])
			if op.mode != Addressing_Constant || !is_type_integer(op.type) {
				error(
					op.expr,
					"Expected a constant integer for the index of procedure parameter value",
				)
				return false
			}

			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &op, t_int)
			if op.mode == Addressing_Invalid {
				return false
			}
			index := exact_value_to_i64(op.value)
			if index < 0 {
				error(
					op.expr,
					"Expected a non-negative integer for the index of procedure parameter value, got %d",
					index,
				)
				return false
			}

			param: ^Entity
			count: i64

			bt := base_type(operand.type)
			if bt.kind == Type_Proc {
				count = i64(bt.Proc.result_count)
				if index < count {
					param = bt.Proc.results.Tuple.variables[int(index)]
				}
			}

			if index >= count {
				error(
					op.expr,
					"Index of procedure parameter value out of bounds, expected 0..<%d, got %d",
					count,
					index,
				)
				return false
			}
			assert(param != nil)
			#partial switch param.kind {
			case Entity_Constant:
				operand.mode = Addressing_Constant
				operand.type = param.type
				operand.value = param.Constant.value
			case Entity_TypeName, Entity_Variable:
				operand.mode = Addressing_Type
				operand.type = param.type
			case:
				fmt.panicf("Unhandled procedure entity type %d", int(param.kind))
			}
		}

	case BuiltinProc_type_proc_calling_convention:
		if operand.mode != Addressing_Type || !is_type_proc(operand.type) {
			error(operand.expr, "Expected a procedure type for '%s'", builtin_name)
			return false
		} else {
			if is_type_polymorphic(operand.type) {
				error(
					operand.expr,
					"Expected a non-polymorphic procedure type for '%s'",
					builtin_name,
				)
				return false
			}

			pt := base_type(operand.type)
			assert(pt.kind == Type_Proc)
			cc := pt.Proc.calling_convention

			operand.mode = Addressing_Constant
			operand.type = t_odin_calling_convention
			operand.value = exact_value_i64(i64(cc))
		}

	case BuiltinProc_type_polymorphic_record_parameter_count:
		operand.value = exact_value_i64(0)
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a record type for '%s'", builtin_name)
		} else {
			tuple := get_record_polymorphic_params(operand.type)
			if tuple != nil {
				operand.value = exact_value_i64(i64(len(tuple.variables)))
			} else {
				error(operand.expr, "Expected a record type for '%s'", builtin_name)
			}
		}
		operand.mode = Addressing_Constant
		operand.type = t_untyped_integer

	case BuiltinProc_type_polymorphic_record_parameter_value:
		if operand.mode != Addressing_Type {
			error(operand.expr, "Expected a record type for '%s'", builtin_name)
			return false
		} else if !is_type_polymorphic_record_specialized(operand.type) {
			error(
				operand.expr,
				"Expected a specialized polymorphic record type for '%s'",
				builtin_name,
			)
			return false
		} else {
			op: Operand
			check_expr(c, &op, ce.args[1])
			if op.mode != Addressing_Constant || !is_type_integer(op.type) {
				error(
					op.expr,
					"Expected a constant integer for the index of record parameter value",
				)
				return false
			}

			// convert constant from BigInt to a type before `exact_value_to_i64`
			convert_to_typed(c, &op, t_int)
			if op.mode == Addressing_Invalid {
				return false
			}
			index := exact_value_to_i64(op.value)
			if index < 0 {
				error(
					op.expr,
					"Expected a non-negative integer for the index of record parameter value, got %d",
					index,
				)
				return false
			}

			param: ^Entity
			count: i64

			tuple := get_record_polymorphic_params(operand.type)
			if tuple != nil {
				count = i64(len(tuple.variables))
				if index < count {
					param = tuple.variables[int(index)]
				}
			} else {
				error(
					operand.expr,
					"Expected a specialized polymorphic record type for '%s'",
					builtin_name,
				)
				return false
			}

			if index >= count {
				error(
					op.expr,
					"Index of record parameter value out of bounds, expected 0..<%d, got %d",
					count,
					index,
				)
				return false
			}
			assert(param != nil)
			#partial switch param.kind {
			case Entity_Constant:
				operand.mode = Addressing_Constant
				operand.type = param.type
				operand.value = param.Constant.value
			case Entity_TypeName:
				operand.mode = Addressing_Type
				operand.type = param.type
			case:
				panic("Unhandled polymorphic record type")
			}
		}

	case BuiltinProc_type_is_subtype_of:
		op_src: Operand
		op_dst: Operand

		check_expr_or_type(c, &op_src, ce.args[0], nil)
		if op_src.mode != Addressing_Type {
			e := expr_to_string(op_src.expr)
			error(
				op_src.expr,
				"'%s' expects a type, got %s",
				builtin_name,
				strings.to_string(e),
			)
			gb_string_free(e)
			return false
		}
		check_expr_or_type(c, &op_dst, ce.args[1], nil)
		if op_dst.mode != Addressing_Type {
			e := expr_to_string(op_dst.expr)
			error(
				op_dst.expr,
				"'%s' expects a type, got %s",
				builtin_name,
				strings.to_string(e),
			)
			gb_string_free(e)
			return false
		}

		operand.value = exact_value_bool(
			is_type_subtype_of_and_allow_polymorphic(op_src.type, op_dst.type),
		)
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

	case BuiltinProc_type_is_superset_of:
		op_super: Operand
		op_sub: Operand

		check_expr_or_type(c, &op_super, ce.args[0], nil)
		if op_super.mode != Addressing_Type {
			e := expr_to_string(op_super.expr)
			error(
				op_super.expr,
				"'%s' expects a type, got %s",
				builtin_name,
				strings.to_string(e),
			)
			gb_string_free(e)
			return false
		}
		check_expr_or_type(c, &op_sub, ce.args[1], nil)
		if op_sub.mode != Addressing_Type {
			e := expr_to_string(op_sub.expr)
			error(
				op_sub.expr,
				"'%s' expects a type, got %s",
				builtin_name,
				strings.to_string(e),
			)
			gb_string_free(e)
			return false
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

		super := op_super.type
		sub := op_sub.type
		if are_types_identical(super, sub) {
			operand.value = exact_value_bool(true)
			return true
		}

		super = base_type(super)
		sub = base_type(sub)
		if are_types_identical(super, sub) {
			operand.value = exact_value_bool(true)
			return true
		}

		if super.kind != sub.kind {
			a := type_to_string(op_super.type)
			b := type_to_string(op_sub.type)
			error(
				op_super.expr,
				"'%s' expects types of the same kind, got %s vs %s",
				builtin_name,
				strings.to_string(a),
				strings.to_string(b),
			)
			gb_string_free(b)
			gb_string_free(a)
			return false
		}

		if super.kind == Type_Enum {
			if len(sub.Enum.fields) > len(super.Enum.fields) {
				operand.value = exact_value_bool(false)
				return true
			}

			base_super := base_enum_type(super)
			base_sub := base_enum_type(sub)
			if base_super == base_sub && base_super == nil {
				// okay
			} else if !are_types_identical(
				base_type(base_super),
				base_type(base_sub),
			) {
				operand.value = exact_value_bool(false)
				return true
			}

			for f_sub in sub.Enum.fields {
				found := false

				if f_sub.kind != Entity_Constant {
					continue
				}

				for f_super in super.Enum.fields {
					if f_super.kind != Entity_Constant {
						continue
					}

					if f_sub.token.string == f_super.token.string {
						if compare_exact_values(
							Token_CmpEq,
							f_sub.Constant.value,
							f_super.Constant.value,
						) {
							found = true
							break
						}
					}
				}

				if !found {
					operand.value = exact_value_bool(false)
					return true
				}
			}

			operand.value = exact_value_bool(true)
			return true

		} else if super.kind == Type_Union {
			if len(sub.Union.variants) > len(super.Union.variants) {
				operand.value = exact_value_bool(false)
				return true
			}
			if sub.Union.kind != super.Union.kind {
				operand.value = exact_value_bool(false)
				return true
			}

			for i in 0 ..< len(sub.Union.variants) {
				t_sub := sub.Union.variants[i]
				t_super := super.Union.variants[i]
				if !are_types_identical(t_sub, t_super) {
					operand.value = exact_value_bool(false)
					return true
				}
			}

			operand.value = exact_value_bool(true)
			return true

		}
		a := type_to_string(op_super.type)
		b := type_to_string(op_sub.type)
		error(
			op_super.expr,
			"'%s' expects types of the same kind and either an enum or union, got %s vs %s",
			builtin_name,
			strings.to_string(a),
			strings.to_string(b),
		)
		gb_string_free(b)
		gb_string_free(a)
		return false

	case BuiltinProc_type_field_index_of:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		x: Operand
		check_expr(c, &x, ce.args[1])

		if !is_type_string(x.type) ||
		   x.mode != Addressing_Constant ||
		   x.value.kind != ExactValue_String {
			error(ce.args[1], "Expected a constant string for field argument")
			return false
		}

		field_name := string_interner_insert(x.value.value_string)

		sel := lookup_field(type, field_name, false)
		if sel.entity == nil {
			begin_error_block()
			defer end_error_block()
			type_str := type_to_string(bt)
			error(
				ce.args[0],
				"'%s' has no field named '%s'",
				strings.to_string(type_str),
				string_interner_load_cstring(field_name),
			)
			gb_string_free(type_str)

			if bt.kind == Type_Struct {
				check_did_you_mean_type(
					string_interner_load(field_name),
					bt.Struct.fields,
				)
			}
			return false
		}
		if sel.indirect {
			type_str := type_to_string(bt)
			error(
				ce.args[0],
				"Field '%s' is embedded via a pointer in '%s'",
				string_interner_load_cstring(field_name),
				strings.to_string(type_str),
			)
			gb_string_free(type_str)
			return false
		}

		operand.mode = Addressing_Constant
		operand.value = exact_value_u64(u64(sel.index[0]))
		operand.type = t_uintptr

	case BuiltinProc_type_fixed_capacity_dynamic_array_len_offset:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(
				ce.args[0],
				"Expected a fixed capacity dynamic array type for '%s'",
				builtin_name,
			)
			return false
		}
		is_soa :=
			is_type_soa_struct(type) &&
			type.Struct.soa_kind == StructSoa_FixedCapacityDynamic
		if !is_type_fixed_capacity_dynamic_array(type) && !is_soa {
			error(
				ce.args[0],
				"Expected a fixed capacity dynamic array type for '%s'",
				builtin_name,
			)
			return false
		}

		sz := type_size_of(type)
		_ = sz
		// NOTE(bill): The length of `#soa[dynamic; N]T` follows its fields.
		len_index: i32 = 1
		if is_soa {
			len_index = i32(soa_field_count(type))
		}
		offset := type_offset_of(type, i64(len_index))

		operand.mode = Addressing_Constant
		operand.value = exact_value_u64(u64(offset))
		operand.type = t_uintptr

	case BuiltinProc_type_bit_set_backing_type:
		op: Operand
		type := check_type(c, ce.args[0])
		bt := base_type(type)
		if bt == nil || bt == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if bt.kind != Type_BitSet {
			s := type_to_string(type)
			error(
				ce.args[0],
				"Expected a bit_set type for '%s', got %s",
				builtin_name,
				strings.to_string(s),
			)
			return false
		}

		operand.mode = Addressing_Type
		operand.type = bit_set_to_int(bt)

	case BuiltinProc_type_enum_is_contiguous:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if !is_type_enum(type) {
			t := type_to_string(type)
			error(
				ce.args[0],
				"Expected an enum type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		enum_constants := make(
			[]^Entity,
			len(type.Enum.fields),
			temporary_allocator(),
		)
		copy(enum_constants, type.Enum.fields[:])
		slice.sort_by(enum_constants, proc(a, b: ^Entity) -> bool {
			a, b := a, b
			return enum_constant_entity_cmp(&a, &b) < 0
		})

		minus_one := big_int_make_i64(-1)
		defer big_int_dealloc(&minus_one)
		diff: BigInt

		contiguous := true
		operand.mode = Addressing_Constant
		operand.type = t_untyped_bool

		for i := 0; i < len(enum_constants) - 1; i += 1 {
			curr := enum_constants[i].Constant.value.value_integer
			next := enum_constants[i + 1].Constant.value.value_integer
			big_int_sub(&diff, &curr, &next)
			defer big_int_dealloc(&diff)

			if !big_int_is_zero(&diff) && big_int_cmp(&diff, &minus_one) != 0 {
				contiguous = false
				break
			}
		}

		operand.value = exact_value_bool(contiguous)

	case BuiltinProc_type_equal_proc:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if !is_type_comparable(type) {
			t := type_to_string(type)
			error(
				ce.args[0],
				"Expected a comparable type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		add_comparison_procedures_for_fields(c, type)

		operand.mode = Addressing_Value
		operand.type = t_equal_proc

	case BuiltinProc_type_hasher_proc:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if !is_type_valid_for_keys(type) {
			t := type_to_string(type)
			error(
				ce.args[0],
				"Expected a valid type for map keys for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}
		if build_context.bedrock {
			error(call, "'%s' is not available when using '-bedrock'", builtin_name)
			return false
		}

		add_map_key_type_dependencies(c, type)

		operand.mode = Addressing_Value
		operand.type = t_hasher_proc

	case BuiltinProc_type_map_info:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}
		if !is_type_map(type) {
			t := type_to_string(type)
			error(
				ce.args[0],
				"Expected a map type for '%s', got %s",
				builtin_name,
				strings.to_string(t),
			)
			gb_string_free(t)
			return false
		}

		add_map_key_type_dependencies(c, type.Map.key)
		add_comparison_procedures_for_fields(c, type.Map.key)

		operand.mode = Addressing_Value
		operand.type = t_map_info_ptr

	case BuiltinProc_type_map_cell_info:
		op: Operand
		bt := check_type(c, ce.args[0])
		type := base_type(bt)
		if type == nil || type == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_map_cell_info_ptr

	case BuiltinProc_type_canonical_name:
		op: Operand
		type := check_type(c, ce.args[0])
		bt := base_type(type)
		if bt == nil || bt == t_invalid {
			error(ce.args[0], "Expected a type for '%s'", builtin_name)
			return false
		}

		operand.mode = Addressing_Constant
		operand.type = t_untyped_string
		operand.value = exact_value_string(
			type_to_canonical_string(permanent_allocator(), type),
		)

	case BuiltinProc_procedure_of:
		call_expr := unparen_expr(ce.args[0])
		op: Operand
		prev_in_procedure_of := c.in_procedure_of
		c.in_procedure_of = true
		check_expr_base(c, &op, ce.args[0], nil)
		c.in_procedure_of = prev_in_procedure_of
		is_call_mode :=
			op.mode == Addressing_Value ||
			op.mode == Addressing_NoValue ||
			op.mode == Addressing_OptionalOk
		if !is_call_mode || call_expr == nil || call_expr.kind != Ast_CallExpr {
			error(ce.args[0], "Expected a call expression for '%s'", builtin_name)
			return false
		}

		proc_ := call_expr.CallExpr.proc_
		e := entity_of_node(proc_)

		if e == nil {
			error(
				ce.args[0],
				"Invalid procedure value, expected a regular/specialized procedure",
			)
			return false
		}

		tav := type_and_value_of_expr(proc_)

		operand.type = e.type
		operand.mode = Addressing_Value
		operand.value = tav.value
		operand.builtin_id = BuiltinProc_Invalid
		operand.proc_group = nil

		if tav.mode == Addressing_Builtin {
			operand.mode = tav.mode
			operand.builtin_id = BuiltinProcId(e.Builtin.id)
			break
		}

		if !is_type_proc(e.type) {
			s := type_to_string(e.type)
			error(
				ce.args[0],
				"Expected a procedure value, got '%s'",
				strings.to_string(s),
			)
			gb_string_free(s)
			return false
		}

		ce.entity_procedure_of = e

	case BuiltinProc_constant_utf16_cstring:
		value: string
		if !is_constant_string(c, builtin_name, ce.args[0], &value) {
			return false
		}
		operand.mode = Addressing_Value
		if type_hint != nil && is_type_cstring16(type_hint) {
			operand.type = type_hint
		} else {
			operand.type = alloc_type_multi_pointer(t_u16)
		}
		operand.value = {}

	case BuiltinProc_wasm_memory_grow:
		if !is_arch_wasm() {
			error(call, "'%s' is only allowed on wasm targets", builtin_name)
			return false
		}

		index: Operand
		delta: Operand
		check_expr(c, &index, ce.args[0])
		if index.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &delta, ce.args[1])
		if delta.mode == Addressing_Invalid {
			return false
		}

		convert_to_typed(c, &index, t_uintptr)
		if index.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &delta, t_uintptr)
		if delta.mode == Addressing_Invalid {
			return false
		}

		if !is_operand_value(index) ||
		   !check_is_assignable_to(c, &index, t_uintptr) {
			e := expr_to_string(index.expr)
			t := type_to_string(index.type)
			error(
				index.expr,
				"'%s' expected a uintptr for the memory index, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		if !is_operand_value(delta) ||
		   !check_is_assignable_to(c, &delta, t_uintptr) {
			e := expr_to_string(delta.expr)
			t := type_to_string(delta.type)
			error(
				delta.expr,
				"'%s' expected a uintptr for the memory delta, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_int
		operand.value = {}

	case BuiltinProc_wasm_memory_size:
		if !is_arch_wasm() {
			error(call, "'%s' is only allowed on wasm targets", builtin_name)
			return false
		}

		index: Operand
		check_expr(c, &index, ce.args[0])
		if index.mode == Addressing_Invalid {
			return false
		}

		convert_to_typed(c, &index, t_uintptr)
		if index.mode == Addressing_Invalid {
			return false
		}

		if !is_operand_value(index) ||
		   !check_is_assignable_to(c, &index, t_uintptr) {
			e := expr_to_string(index.expr)
			t := type_to_string(index.type)
			error(
				index.expr,
				"'%s' expected a uintptr for the memory index, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_int
		operand.value = {}

	case BuiltinProc_wasm_memory_atomic_wait32:
		if !is_arch_wasm() {
			error(call, "'%s' is only allowed on wasm targets", builtin_name)
			return false
		}

		if !check_target_feature_is_enabled("atomics", nil) {
			error(
				call,
				"'%s' requires target feature 'atomics' to be enabled, enable it with -target-features:\"atomics\" or choose a different -microarch",
				builtin_name,
			)
			return false
		}

		ptr: Operand
		expected: Operand
		timeout: Operand
		check_expr(c, &ptr, ce.args[0])
		if ptr.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &expected, ce.args[1])
		if expected.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &timeout, ce.args[2])
		if timeout.mode == Addressing_Invalid {
			return false
		}

		t_u32_ptr := alloc_type_pointer(t_u32)
		convert_to_typed(c, &ptr, t_u32_ptr)
		if ptr.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &expected, t_u32)
		if expected.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &timeout, t_i64)
		if timeout.mode == Addressing_Invalid {
			return false
		}

		if !is_operand_value(ptr) || !check_is_assignable_to(c, &ptr, t_u32_ptr) {
			e := expr_to_string(ptr.expr)
			t := type_to_string(ptr.type)
			error(
				ptr.expr,
				"'%s' expected ^u32 for the memory pointer, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		if !is_operand_value(expected) ||
		   !check_is_assignable_to(c, &expected, t_u32) {
			e := expr_to_string(expected.expr)
			t := type_to_string(expected.type)
			error(
				expected.expr,
				"'%s' expected u32 for the 'expected' value, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		if !is_operand_value(timeout) ||
		   !check_is_assignable_to(c, &timeout, t_i64) {
			e := expr_to_string(timeout.expr)
			t := type_to_string(timeout.type)
			error(
				timeout.expr,
				"'%s' expected i64 for the timeout, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_u32
		operand.value = {}

	case BuiltinProc_wasm_memory_atomic_notify32:
		if !is_arch_wasm() {
			error(call, "'%s' is only allowed on wasm targets", builtin_name)
			return false
		}

		if !check_target_feature_is_enabled("atomics", nil) {
			error(
				call,
				"'%s' requires target feature 'atomics' to be enabled, enable it with -target-features:\"atomics\" or choose a different -microarch",
				builtin_name,
			)
			return false
		}

		ptr: Operand
		waiters: Operand
		check_expr(c, &ptr, ce.args[0])
		if ptr.mode == Addressing_Invalid {
			return false
		}
		check_expr(c, &waiters, ce.args[1])
		if waiters.mode == Addressing_Invalid {
			return false
		}

		t_u32_ptr := alloc_type_pointer(t_u32)
		convert_to_typed(c, &ptr, t_u32_ptr)
		if ptr.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &waiters, t_u32)
		if waiters.mode == Addressing_Invalid {
			return false
		}

		if !is_operand_value(ptr) || !check_is_assignable_to(c, &ptr, t_u32_ptr) {
			e := expr_to_string(ptr.expr)
			t := type_to_string(ptr.type)
			error(
				ptr.expr,
				"'%s' expected ^u32 for the memory pointer, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		if !is_operand_value(waiters) ||
		   !check_is_assignable_to(c, &waiters, t_u32) {
			e := expr_to_string(waiters.expr)
			t := type_to_string(waiters.type)
			error(
				waiters.expr,
				"'%s' expected u32 for the 'waiters' value, got '%s' of type %s",
				builtin_name,
				strings.to_string(e),
				strings.to_string(t),
			)
			gb_string_free(t)
			gb_string_free(e)
			return false
		}

		operand.mode = Addressing_Value
		operand.type = t_u32
		operand.value = {}

	case BuiltinProc_x86_cpuid:
		if !is_arch_x86() {
			error(
				call,
				"'%s' is only allowed on x86 targets (i386, amd64)",
				builtin_name,
			)
			return false
		}

		ax: Operand
		cx: Operand

		check_expr_with_type_hint(c, &ax, ce.args[0], t_u32)
		if ax.mode == Addressing_Invalid {
			return false
		}
		check_expr_with_type_hint(c, &cx, ce.args[1], t_u32)
		if cx.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &ax, t_u32)
		if ax.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &cx, t_u32)
		if cx.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(ax.type, t_u32) {
			str := type_to_string(ax.type)
			error(
				ax.expr,
				"'%s' expected a u32, got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		if !are_types_identical(cx.type, t_u32) {
			str := type_to_string(cx.type)
			error(
				cx.expr,
				"'%s' expected a u32, got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}
		types := [4]^Type{t_u32, t_u32, t_u32, t_u32} // eax ebc ecx edx
		operand.type = alloc_type_tuple_from_field_types(
			&types[0],
			len(types),
			false,
			false,
		)
		operand.mode = Addressing_Value
		operand.value = {}
		return true

	case BuiltinProc_x86_xgetbv:
		if !is_arch_x86() {
			error(
				call,
				"'%s' is only allowed on x86 targets (i386, amd64)",
				builtin_name,
			)
			return false
		}

		cx: Operand
		check_expr_with_type_hint(c, &cx, ce.args[0], t_u32)
		if cx.mode == Addressing_Invalid {
			return false
		}
		convert_to_typed(c, &cx, t_u32)
		if cx.mode == Addressing_Invalid {
			return false
		}
		if !are_types_identical(cx.type, t_u32) {
			str := type_to_string(cx.type)
			error(
				cx.expr,
				"'%s' expected a u32, got %s",
				builtin_name,
				strings.to_string(str),
			)
			gb_string_free(str)
			return false
		}

		types := [2]^Type{t_u32, t_u32}
		operand.type = alloc_type_tuple_from_field_types(
			&types[0],
			len(types),
			false,
			false,
		)
		operand.mode = Addressing_Value
		operand.value = {}
		return true

	case BuiltinProc_valgrind_client_request:
		// NOTE(bill): Check it but make it a no-op for non x86 (i386, amd64) targets

		ARG_COUNT :: 7
		assert(
			builtin_procs[BuiltinProc_valgrind_client_request].arg_count ==
			ARG_COUNT,
		)

		operands: [ARG_COUNT]Operand
		for i in 0 ..< ARG_COUNT {
			op := &operands[i]
			check_expr_with_type_hint(c, op, ce.args[i], t_uintptr)
			if op.mode == Addressing_Invalid {
				return false
			}
			convert_to_typed(c, op, t_uintptr)
			if op.mode == Addressing_Invalid {
				return false
			}
			if !are_types_identical(op.type, t_uintptr) {
				str := type_to_string(op.type)
				error(
					op.expr,
					"'%s' expected a uintptr, got %s",
					builtin_name,
					strings.to_string(str),
				)
				gb_string_free(str)
				return false
			}
		}

		operand.type = t_uintptr
		operand.mode = Addressing_Value
		operand.value = {}
		return true
	}

	return true
}
