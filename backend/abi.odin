package backend

import "../checker"
import "../host"
import "core:sync"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/bac/amd64"
import "../vendored/odin-son/bac/ssa"
import "../vendored/odin-son/utils/arna"
import "core:mem"
import "core:slice"

LB_AMD64_SWIFTSELF_CC :: len(amd64.CC_TABLE)

// A hosted compiler can reserve gigabytes of virtual address space for these
// arenas. Freestanding TRUEOS currently backs a reserve eagerly from its
// Blueprint heap. Size the one-procedure working set to fit that heap and
// reuse an emission block until one of its six streams is nearly full.
LB_ABI_ARENA_RESERVE :: 4 << 20 when ODIN_OS == .Freestanding else 1 << 30
LB_ABI_ARENA_MIN_FREE :: 512 << 10 when ODIN_OS == .Freestanding else 16 << 20

LB_ABI_BODY_GRAPH_RESERVE :: 8 << 20 when ODIN_OS == .Freestanding else 64 << 20
LB_ABI_BODY_META_RESERVE :: 8 << 20 when ODIN_OS == .Freestanding else 64 << 20
LB_ABI_BODY_TEMP_RESERVE :: 4 << 20 when ODIN_OS == .Freestanding else 1 << 30

LB_ABI_BODY_GRAPH_KEEP :: 4 << 20 when ODIN_OS == .Freestanding else 8 << 20
LB_ABI_BODY_META_KEEP :: 2 << 20 when ODIN_OS == .Freestanding else 4 << 20
LB_ABI_BODY_TEMP_KEEP :: 2 << 20 when ODIN_OS == .Freestanding else 16 << 20

lbFunctionType :: struct {
	args:        []lbAbiValue,
	result:      lbAbiValue,
	ccid:        u32,
	has_context: bool,
	is_foreign:  bool,
	diverging:   bool,
	unsupported: Maybe(lbUnsupportedFeature),
}

lbAbiValue :: struct {
	type:    ^Type,
	kind:    enum {
		Ignore,
		Scalar,
		Coerce,
		Pointer,
		Stack,
	},
	pieces:  [dynamic; 2]lbAbiPiece,
	spilled: bool,
}

lbAbiPiece :: struct {
	dt:     bac.Node_Datatype,
	offset: int,
}

lbAbiClass :: enum {
	None,
	F32,
	F64,
	Integer,
}

lb_abi_classify :: proc(
	type: ^Type,
	is_foreign: bool,
) -> (
	value: lbAbiValue,
	ok: bool,
) {
	value.type = type
	if type == nil do return value, true

	size := int(checker.type_size_of(type))
	if size == 0 do return value, true

	dt, scalar := lb_abi_scalar_type(type)
	if scalar {
		if is_foreign && checker.is_type_float(type) && size == 2 do return
		value.kind = .Scalar
		append(&value.pieces, lbAbiPiece{dt, 0})
		return value, true
	}

	value.kind = .Stack
	if size > 16 {
		// Native vectors may have a register ABI even when aggregates of this size do not.
		return value, !is_foreign || !lb_abi_has_wide_vector(type)
	}
	classes: [2]lbAbiClass
	in_registers, supported := lb_abi_classify_fields(
		type,
		&classes,
		0,
		is_foreign,
	)
	if !supported do return
	if !in_registers do return value, true

	value.kind = .Coerce
	for class, i in classes {
		#partial switch class {
		case .F32:
			append(&value.pieces, lbAbiPiece{.F32, i * 8})
		case .F64:
			append(&value.pieces, lbAbiPiece{.F64, i * 8})
		case .Integer:
			append(&value.pieces, lbAbiPiece{.I64, i * 8})
		}
	}
	if len(value.pieces) == 0 do value.kind = .Ignore
	return value, true
}

lb_abi_scalar_type :: proc(type: ^Type) -> (bac.Node_Datatype, bool) {
	t := checker.base_type(type)
	#partial switch t.kind {
	case .Type_Pointer, .Type_MultiPointer, .Type_Proc:
		return .I64, true
	case .Type_Enum:
		return lb_abi_scalar_type(t.Enum.base_type)
	case .Type_BitSet:
		size := checker.type_size_of(t)
		if size > 0 && size <= 8 do return lb_abi_integer_dt(int(size)), true
	case .Type_Basic:
		size := int(checker.type_size_of(t))
		if checker.is_type_float(t) {
			switch size {
			case 2:
				return .I16, true
			case 4:
				return .F32, true
			case 8:
				return .F64, true
			}
		}
		#partial switch t.Basic.kind {
		case .Basic_rawptr, .Basic_cstring, .Basic_cstring16, .Basic_typeid:
			return .I64, true
		}
		if size <= 8 &&
		   (checker.is_type_integer(t) || checker.is_type_boolean(t)) {
			return lb_abi_integer_dt(size), true
		}
	}
	return .Void, false
}

lb_abi_integer_dt :: proc(size: int) -> bac.Node_Datatype {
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

// SysV's source walk (llvm_abi.cpp:1662–1819) must ignore layout padding.
lb_abi_classify_fields :: proc(
	type: ^Type,
	classes: ^[2]lbAbiClass,
	offset: int,
	is_foreign: bool,
) -> (
	in_registers, supported: bool,
) {
	t := checker.base_type(type)
	size := int(checker.type_size_of(t))
	if size == 0 do return true, true
	if offset % int(checker.type_align_of(t)) != 0 do return false, true

	#partial switch t.kind {
	case .Type_Struct, .Type_Tuple:
		fields :=
			t.Struct.fields if t.kind == .Type_Struct else t.Tuple.variables[:]
		in_registers, supported = true, true
		for _, i in fields {
			field_type: ^Type
			field_offset := checker.type_offset_of(t, i64(i), &field_type)
			reg, ok := lb_abi_classify_fields(
				field_type,
				classes,
				offset + int(field_offset),
				is_foreign,
			)
			in_registers &= reg
			supported &= ok
		}
		return
	case .Type_Array,
	     .Type_EnumeratedArray,
	     .Type_Matrix,
	     .Type_FixedCapacityDynamicArray:
		elem := checker.base_array_type(t)
		count: i64
		#partial switch t.kind {
		case .Type_Matrix:
			count = checker.matrix_type_total_internal_elems(t)
		case .Type_FixedCapacityDynamicArray:
			count = t.FixedCapacityDynamicArray.capacity
			len_offset := checker.type_offset_of(t, 1)
			classes[(offset + int(len_offset)) / 8] = .Integer
		case:
			count = checker.get_array_type_count(t)
		}
		stride := checker.type_size_of(elem)
		in_registers, supported = true, true
		for i in 0 ..< count {
			reg, ok := lb_abi_classify_fields(
				elem,
				classes,
				offset + int(i * stride),
				is_foreign,
			)
			in_registers &= reg
			supported &= ok
		}
		return
	case .Type_Union:
		// Tagged union payloads in the pinned lowering are opaque byte storage.
		// A tagless single-variant union uses the variant's representation.
		if checker.union_tag_size(t) == 0 && len(t.Union.variants) == 1 {
			return lb_abi_classify_fields(
				t.Union.variants[0],
				classes,
				offset,
				is_foreign,
			)
		}
	case .Type_SimdVector:
		if is_foreign && size > 8 do return false, false
		if is_foreign && size == 8 {
			classes[offset / 8] = max(classes[offset / 8], .F64)
			return true, true
		}
	case .Type_Basic:
		class: lbAbiClass
		if checker.is_type_float(t) {
			switch size {
			case 2:
				if is_foreign do return false, false
			case 4:
				class = .F32 if offset % 8 == 0 else .F64
			case 8:
				class = .F64
			}
		} else if checker.is_type_complex(t) || checker.is_type_quaternion(t) {
			#partial switch t.Basic.kind {
			case .Basic_complex32, .Basic_quaternion64:
				if is_foreign do return false, false
			case .Basic_complex64,
			     .Basic_complex128,
			     .Basic_quaternion128,
			     .Basic_quaternion256:
				class = .F64
			case:
				unreachable()
			}
		}
		if class != .None {
			for word in offset / 8 ..= (offset + size - 1) / 8 {
				classes[word] = max(classes[word], class)
			}
			return true, true
		}
	}
	for word in offset / 8 ..= (offset + size - 1) / 8 do classes[word] = .Integer
	return true, true
}

lb_abi_has_wide_vector :: proc(type: ^Type) -> bool {
	t := checker.base_type(type)
	#partial switch t.kind {
	case .Type_SimdVector:
		return checker.type_size_of(t) > 8
	case .Type_Struct:
		for field in t.Struct.fields {
			if lb_abi_has_wide_vector(field.type) do return true
		}
	case .Type_Array:
		return t.Array.count > 0 && lb_abi_has_wide_vector(t.Array.elem)
	case .Type_EnumeratedArray:
		return(
			t.EnumeratedArray.count > 0 &&
			lb_abi_has_wide_vector(t.EnumeratedArray.elem) \
		)
	}
	return false
}

lbAbiCacheKey :: struct {
	type:      ^Type,
	swiftself: bool,
}

// Classification is a pure function of the procedure type and the module's
// context convention, so each worker keeps its own copy and never locks.
@(thread_local)
lb_abi_cache: map[lbAbiCacheKey]lbFunctionType

lb_abi_function_type_cached :: proc(type: ^Type, m: ^lbModule) -> lbFunctionType {
	key := lbAbiCacheKey{type, m != nil && m.gen != nil && m.gen.odin_swiftself}
	if ft, found := lb_abi_cache[key]; found do return ft
	context.allocator = host.api.allocator
	ft := lb_abi_function_type(type, context.allocator, m)
	lb_abi_cache[key] = ft
	return ft
}

lb_abi_function_type :: proc(
	type: ^Type,
	allocator: mem.Allocator,
	m: ^lbModule = nil,
) -> lbFunctionType {
	pt := &checker.base_type(type).Proc
	ft := lbFunctionType {
		ccid        = amd64.AMD64_SYSTEMV_CC,
		has_context = pt.calling_convention == .ProcCC_Odin,
		is_foreign  = !checker.is_calling_convention_odin(pt.calling_convention),
		diverging   = pt.diverging,
	}
	if ft.has_context && m != nil && m.gen != nil && m.gen.odin_swiftself {
		ft.ccid = LB_AMD64_SWIFTSELF_CC
	}
	#partial switch pt.calling_convention {
	case .ProcCC_Odin,
	     .ProcCC_Contextless,
	     .ProcCC_CDecl,
	     .ProcCC_SysV,
	     .ProcCC_None:
	case .ProcCC_Naked:
		ft.unsupported = .Naked_Procedure
	case:
		ft.unsupported = .Foreign_ABI
	}
	if pt.c_vararg do ft.unsupported = .C_Varargs

	result, ok := lb_abi_classify(
		checker.reduce_tuple_to_single_type(pt.results),
		ft.is_foreign,
	)
	if !ok && ft.unsupported == nil do ft.unsupported = lb_abi_unsupported_type(result.type)
	if result.kind == .Stack do result.kind = .Pointer
	ft.result = result

	used: [2]int
	if result.kind == .Pointer do used[amd64.RK_GENERAL] += 1
	if pt.params != nil {
		ft.args = make([]lbAbiValue, len(pt.params.Tuple.variables), allocator)
		for e, i in pt.params.Tuple.variables {
			if e.kind != .Entity_Variable || (sync.atomic_load(&e.flags) & checker.EntityFlag_CVarArg) != 0 do continue

			arg, supported := lb_abi_classify(e.type, ft.is_foreign)
			if (sync.atomic_load(&e.flags) & checker.EntityFlag_ByPtr) != 0 ||
			   (!ft.is_foreign && arg.kind == .Stack) {
				arg.kind = .Pointer
				arg.pieces = {{.I64, 0}}
				supported = true
			}
			lb_abi_assign_registers(&arg, &used, ft.is_foreign)
			if ft.unsupported == nil {
				if !supported do ft.unsupported = lb_abi_unsupported_type(e.type)
				else if arg.kind == .Stack && checker.type_align_of(e.type) > 16 do ft.unsupported = .Foreign_ABI
			}
			ft.args[i] = arg
		}
	}
	return ft
}

lb_abi_unsupported_type :: proc(type: ^Type) -> lbUnsupportedFeature {
	if checker.is_type_float(type) && checker.type_size_of(type) == 2 do return .Foreign_F16
	return .Foreign_ABI
}

lb_abi_assign_registers :: proc(
	arg: ^lbAbiValue,
	used: ^[2]int,
	is_foreign: bool,
) {
	cc := &amd64.CC_TABLE[amd64.AMD64_SYSTEMV_CC]
	trial := used^
	for part in arg.pieces {
		class := amd64.SPEC.datatype_to_reg_kind[part.dt]
		trial[class] += 1
		arg.spilled |= trial[class] > len(cc.args[class])
	}
	if !arg.spilled {
		used^ = trial
		return
	}
	if arg.kind == .Coerce {
		arg.kind = .Stack
		if !is_foreign {
			arg.kind = .Pointer
			arg.pieces = {{.I64, 0}}
			arg.spilled = false
			lb_abi_assign_registers(arg, used, is_foreign)
		}
	}
}

lb_abi_stack_slot :: proc(type: ^Type, offset: ^int) -> (padding, size: int) {
	align := clamp(int(checker.type_align_of(type)), 8, 16)
	padding = mem.align_forward_int(offset^, align) - offset^
	size = mem.align_forward_int(int(checker.type_size_of(type)), 8)
	offset^ += padding + size
	return
}

lb_abi_param_node :: proc(
	p: ^lbProcedure,
	gen: ^ssa.Param_Gen,
	name: string,
	dt: bac.Node_Datatype,
) -> bac.Node_ID {
	_, node := ssa.arg_gen_next(
		&p.ir,
		p.entry.mem,
		gen,
		name,
		{dt = {dt}, scalar = true},
	)
	return lb_retain(p, node)
}

lb_abi_param_stack :: proc(
	p: ^lbProcedure,
	gen: ^ssa.Param_Gen,
	name: string,
	size: int,
) -> bac.Node_ID {
	_, node := ssa.arg_gen_next(
		&p.ir,
		p.entry.mem,
		gen,
		name,
		{spilled = true, real_size = size},
	)
	return lb_retain(p, node)
}

lb_abi_local :: proc(p: ^lbProcedure, type: ^Type) -> lbAddr {
	if _, scalar := lb_abi_scalar_type(type); scalar do return lb_add_local(p, "abi", type)
	return lb_add_local_generated(p, type, false)
}

lb_abi_param :: proc(
	p: ^lbProcedure,
	gen: ^ssa.Param_Gen,
	name: string,
	arg: lbAbiValue,
	stack_offset: ^int,
) -> lbValue {
	type := arg.type
	switch arg.kind {
	case .Ignore:
		if type == nil do return {}
		return {node = lb_abi_local(p, type).node, type = type, is_address = true}
	case .Pointer:
		ptr_type := checker.alloc_type_pointer(type)
		if !arg.spilled do return {node = lb_abi_param_node(p, gen, name, .I64), type = ptr_type}
		addr := lb_abi_param_stack(p, gen, name, 8)
		stack_offset^ += 8
		return lb_emit_load(p, {node = addr, type = ptr_type})
	case .Scalar:
		if !arg.spilled {
			return {
				node = lb_abi_param_node(p, gen, name, arg.pieces[0].dt),
				type = type,
			}
		}
		addr := lb_abi_param_stack(p, gen, name, 8)
		stack_offset^ += 8
		return lb_emit_load(p, {node = addr, type = type})
	case .Coerce:
		addr := lb_abi_local(p, type)
		for part in arg.pieces {
			node := lb_abi_param_node(p, gen, name, part.dt)
			lb_abi_store_part(p, addr.node, node, arg, part)
		}
		return {node = addr.node, type = type, is_address = true}
	case .Stack:
		padding, size := lb_abi_stack_slot(type, stack_offset)
		if padding != 0 do lb_abi_param_stack(p, gen, "abi.pad", padding)
		addr := lb_abi_param_stack(p, gen, name, size)
		return {node = addr, type = type, is_address = true}
	}
	unreachable()
}

lb_abi_load_part :: proc(
	p: ^lbProcedure,
	value: lbValue,
	part: lbAbiPiece,
) -> bac.Node_ID {
	assert(value.is_address)
	b := lb_current_block(p)
	return lb_retain(
		p,
		ssa.add_arbitrary_load(
			&p.ir,
			b.ctrl,
			b.mem,
			value.node,
			int(checker.type_size_of(value.type)),
			part.offset,
			part.dt,
		),
	)
}

lb_abi_store_part :: proc(
	p: ^lbProcedure,
	addr, node: bac.Node_ID,
	arg: lbAbiValue,
	part: lbAbiPiece,
) {
	// Like ssa.add_arbitrary_store, but keeping the block control on the stores
	// (BLOCKERS.md: control-less stack stores can be hoisted out of their block).
	ir := &p.ir
	b := lb_current_block(p)
	size := min(
		int(checker.type_size_of(arg.type)) - part.offset,
		bac.DT_SIZE[part.dt],
	)
	if bac.DT_SIZE[part.dt] == size {
		dst := ssa.add_field_offset(ir, addr, part.offset)
		b.mem = bac.add_store(ir, "abi.store", b.ctrl, b.mem, dst, node)
	} else {
		unit := part.dt
		for offset := 0; offset < size; offset += bac.DT_SIZE[unit] {
			for bac.DT_SIZE[unit] + offset > size {
				unit = bac.Node_Datatype(u8(unit) - 1)
				assert(unit != .Void)
			}
			shift := bac.add_c_int(ir, "abi.shoff", .I64, i64(offset * 8))
			bits := bac.add_bin_op(ir, "abi.sh", .U_Shr, .I64, node, shift)
			piece := bac.add_un_op(ir, "abi.piece", .U_Conv, unit, bits)
			dst := ssa.add_field_offset(ir, addr, part.offset + offset)
			b.mem = bac.add_store(ir, "abi.store", b.ctrl, b.mem, dst, piece)
		}
	}
	b.mem = lb_retain(p, b.mem)
}

lb_abi_extend :: proc(p: ^lbProcedure, value: lbValue) -> lbValue {
	dt := bac.get_node(&p.ir, value.node).dt
	if dt != .I8 && dt != .I16 do return value
	op: bac.Un_Op = .Conv
	if checker.is_type_unsigned(value.type) || checker.is_type_boolean(value.type) do op = .U_Conv
	return {
		node = lb_retain(
			p,
			bac.add_un_op(&p.ir, "abi.extend", op, .I32, value.node),
		),
		type = checker.t_u32,
	}
}

lb_abi_outgoing_slot :: proc(p: ^lbProcedure, size: int) -> bac.Node_ID {
	slot := bac.add_local(&p.ir, "abi.out", p.ir.entry)
	bac.set_local_size(&p.ir, slot, i32(size))
	return lb_retain(p, slot)
}

lb_abi_call :: proc(
	p: ^lbProcedure,
	callee: lbValue,
	args: []lbValue,
	sret_dst: ^lbValue,
	inlining := checker.ProcInlining_none,
) -> lbValue {
	if p.current == nil || p.current.terminated do return {}
	assert(callee.node != 0 && !callee.is_address)
	if p.module != nil do context.allocator = p.module.allocator
	ft := lb_abi_function_type_cached(callee.type, p.module)
	if reason, unsupported := ft.unsupported.?; unsupported {
		return lb_emit_unsupported_value(
			p,
			reason,
			p.curr_token_pos,
			ft.result.type,
		)
	}
	assert(len(args) == len(ft.args))

	regs := make([dynamic]bac.Node_ID, 3, 4 + 2 * len(args), p.allocator)
	spills := make([dynamic]bac.Node_ID, 0, len(args), p.allocator)
	if ft.ccid == LB_AMD64_SWIFTSELF_CC {
		ctx := lb_find_or_generate_context_ptr(p)
		if p.current == nil || p.current.terminated do return {}
		append(&regs, ctx.node)
	}

	ret := ft.result
	result: lbValue
	if ret.kind == .Pointer {
		addr := p.return_ptr
		if sret_dst != nil && sret_dst.node != 0 {
			assert(!sret_dst.is_address)
			assert(
				checker.are_types_identical(
					checker.type_deref(sret_dst.type),
					ret.type,
				),
			)
		}
		// A local declared by this call cannot be seen by the callee yet, so it
		// is the result slot itself.
		fresh := p.sret_dst_fresh && sret_dst != nil && sret_dst.node != 0
		if fresh && !ft.is_foreign {
			addr = {node = sret_dst.node, type = ret.type}
		} else if sret_dst == nil || sret_dst.node == 0 || sret_dst.node != addr.node {
			addr = lb_abi_local(p, ret.type)
		}
		result = {
			node       = addr.node,
			type       = ret.type,
			is_address = true,
		}
		append(&regs, addr.node)
	}

	Loaded_Arg :: struct {
		reg:   int,
		value: lbValue,
	}
	loaded := make([dynamic]Loaded_Arg, 0, len(args), p.allocator)
	stored := make([dynamic]bac.Node_ID, 0, len(args), p.allocator)

	stack_offset := 0
	for arg, i in ft.args {
		if arg.kind == .Ignore do continue

		value := args[i]
		if value.type != arg.type {
			value = lb_emit_conv(p, value, arg.type)
			if p.current == nil || p.current.terminated do return {}
		}
		if arg.kind == .Coerce && !arg.spilled {
			for part in arg.pieces do append(&regs, lb_abi_load_part(p, value, part))
			continue
		}
		loaded_value := value
		if arg.kind == .Pointer {
			value = lb_abi_argument_pointer(p, value, arg.type, ft.is_foreign)
		}
		if arg.kind == .Stack || arg.spilled {
			padding, size := lb_abi_stack_slot(value.type, &stack_offset)
			if padding != 0 do append(&spills, lb_abi_outgoing_slot(p, padding))
			slot := lb_abi_outgoing_slot(p, size)
			addr := lb_retain(p, bac.add_local_addr(&p.ir, "abi.out", slot))
			lb_emit_store(p, {node = addr, type = value.type}, value)
			append(&spills, slot)
			append(&stored, value.node)
		} else {
			if ft.is_foreign && arg.kind == .Scalar {
				value = lb_abi_extend(p, value)
			}
			if arg.kind == .Pointer && !ft.is_foreign && loaded_value.is_address {
				append(&loaded, Loaded_Arg{len(regs), loaded_value})
			}
			append(&regs, value.node)
		}
	}

	if ft.has_context && ft.ccid == amd64.AMD64_SYSTEMV_CC {
		ctx := lb_find_or_generate_context_ptr(p)
		if p.current == nil || p.current.terminated do return {}
		if lb_abi_context_argument(ft).spilled {
			slot := lb_abi_outgoing_slot(p, 8)
			addr := lb_retain(p, bac.add_local_addr(&p.ir, "abi.ctx", slot))
			lb_emit_store(
				p,
				{node = addr, type = checker.t_context_ptr},
				{node = ctx.node, type = checker.t_context_ptr},
			)
			append(&spills, slot)
		} else {
			append(&regs, ctx.node)
		}
	}

	if !checker.build_context.internal_by_value {
		if result.node != 0 do append(&stored, result.node)
		for la in loaded {
			storage, ok := lb_abi_loaded_storage(p, la.value)
			if !ok do continue
			reached := lb_abi_reaches_local(p, stored[:], storage)
			for node, r in regs[3:] {
				if r + 3 != la.reg do reached ||= lb_abi_reaches_local(p, {node}, storage)
			}
			if !reached do regs[la.reg] = storage
		}
	}

	b := lb_current_block(p)
	regs[0], regs[1] = b.ctrl, b.mem
	extra := bac.Call {
		ccid = ft.ccid,
	}
	if symbol := bac.get_extra(&p.ir, callee.node, bac.Tup);
	   bac.get_node(&p.ir, callee.node).itype == .Proc_Addr {
		extra.cid = symbol.idx
		extra.imported =
			p.module != nil && lb_proc_binding(p.module, symbol.idx) == .Undefined
		regs[2] = bac.find_or_create_node(&p.ir, .Sym)
		if p.abi_body != nil && .Inline in p.module.abi_opt_flags &&
		   inlining != checker.ProcInlining_none {
			// Compaction replaces call-node IDs, so a no-inline site vetoes the pair.
			hints := &p.abi_body.inline_hints
			if hints^ == nil do hints^ = make(map[u32]checker.ProcInlining, p.module.allocator)
			if hints^[symbol.idx] != checker.ProcInlining_no_inline {
				hints^[symbol.idx] = inlining
			}
		}
	} else {
		append(&regs, callee.node)
	}
	append(&regs, ..spills[:])
	b.ctrl, b.mem = ssa.make_call(&p.ir, regs[:], extra)
	lb_retain(p, b.mem)
	if ft.diverging {
		lb_emit_trap(p)
		return {}
	}

	switch ret.kind {
	case .Ignore:
		if ret.type != nil do result = {
			node       = lb_abi_local(p, ret.type).node,
			type       = ret.type,
			is_address = true,
		}
	case .Scalar:
		node := ssa.add_call_ret(&p.ir, b.ctrl, ret.pieces[0].dt)
		result = {
			node = lb_retain(p, node),
			type = ret.type,
		}
	case .Coerce:
		addr := lb_abi_local(p, ret.type)
		for part in ret.pieces {
			node := ssa.add_call_ret(&p.ir, b.ctrl, part.dt)
			lb_abi_store_part(p, addr.node, node, ret, part)
		}
		result = {
			node       = addr.node,
			type       = ret.type,
			is_address = true,
		}
	case .Pointer:
		if sret_dst != nil && sret_dst.node != 0 && result.node != sret_dst.node {
			lb_emit_store(p, {node = sret_dst.node, type = ret.type}, result)
			result.node = sret_dst.node
		}
	case .Stack:
		unreachable()
	}
	return result
}

lb_abi_context_argument :: proc(ft: lbFunctionType) -> lbAbiValue {
	used: [2]int
	if ft.result.kind == .Pointer do used[amd64.RK_GENERAL] += 1
	for arg in ft.args {
		if arg.spilled || arg.kind == .Stack do continue
		for part in arg.pieces do used[amd64.SPEC.datatype_to_reg_kind[part.dt]] += 1
	}
	arg := lbAbiValue {
		type = checker.t_context_ptr,
		kind = .Scalar,
	}
	append(&arg.pieces, lbAbiPiece{.I64, 0})
	lb_abi_assign_registers(&arg, &used, false)
	return arg
}

lb_abi_argument_pointer :: proc(
	p: ^lbProcedure,
	value: lbValue,
	type: ^Type,
	is_foreign: bool,
) -> lbValue {
	ptr_type := checker.alloc_type_pointer(type)
	ptr := lbValue {
		node = value.node,
		type = ptr_type,
	}
	if value.is_address {
		if is_foreign || checker.build_context.internal_by_value {
			return lb_copy_indirect_arg_if_aliased(p, value, ptr)
		}
		// NOTE(bill): Odin parameters are immutable so the original value can be passed if possible
		// i.e. `T const &` in C++
		// A load already owns a private copy, so only other address values are snapshotted.
		return {node = lb_snapshot_value(p, value).node, type = ptr_type}
	}
	addr := lb_abi_local(p, type)
	lb_emit_store(p, addr, value)
	return {node = addr.node, type = ptr_type}
}

// Upstream passes the loaded-from storage itself
// (lb_aligned_address_from_load_or_generate_local). Loads here copy eagerly at
// their evaluation point, so the storage only stands in for that copy when it is
// a local of this procedure and every memory write since the load went to a
// different local.
lb_abi_loaded_storage :: proc(
	p: ^lbProcedure,
	value: lbValue,
) -> (
	bac.Node_ID,
	bool,
) {
	addr, ok := lb_load_address(p, value)
	if !ok || addr.kind != lbAddr_Default do return 0, false
	if !checker.are_types_identical(addr.type, value.type) do return 0, false
	local := lb_abi_local_of(p, addr.node)
	if local == 0 do return 0, false

	snapshot, _ := bac.base_and_offset(&p.ir, value.node)
	cursor := lb_current_block(p).mem
	for _ in 0 ..< 64 {
		cnode := bac.expand_node(&p.ir, cursor)
		if cnode.itype != .Store && cnode.itype != .Copy && cnode.itype != .Set {
			return 0, false
		}
		dst, _ := bac.base_and_offset(&p.ir, cnode.inps[2])
		if dst == snapshot do return addr.node, true
		written := lb_abi_local_of(p, cnode.inps[2])
		if written == 0 || written == local do return 0, false
		cursor = cnode.inps[1]
	}
	return 0, false
}

// Another operand of the call that points into the storage could let the
// callee observe a write to it while it reads the parameter.
lb_abi_reaches_local :: proc(
	p: ^lbProcedure,
	nodes: []bac.Node_ID,
	storage: bac.Node_ID,
) -> bool {
	local := lb_abi_local_of(p, storage)
	for node in nodes {
		if node != 0 && lb_abi_local_of(p, node) == local do return true
	}
	return false
}

lb_abi_local_of :: proc(p: ^lbProcedure, addr: bac.Node_ID) -> bac.Node_ID {
	base, _ := bac.base_and_offset(&p.ir, addr)
	bnode := bac.expand_node(&p.ir, base)
	if bnode.itype != .Local_Addr do return 0
	return bnode.inps[0]
}

lb_abi_return :: proc(p: ^lbProcedure, value: lbValue) {
	ret := p.abi_function_type.result
	results: [dynamic; 2]lbValue
	switch ret.kind {
	case .Ignore:
	case .Scalar:
		assert(
			value.type != nil && checker.are_types_identical(value.type, ret.type),
		)
		v := value
		v.type = ret.type
		if p.abi_function_type.is_foreign do v = lb_abi_extend(p, v)
		append(&results, v)
	case .Coerce:
		for part, i in ret.pieces {
			append(
				&results,
				lbValue {
					node = lb_abi_load_part(p, value, part),
					type = p.abi_results[i].value.type,
				},
			)
		}
	case .Pointer:
		assert(p.return_ptr.node != 0)
		if p.return_ptr.node != value.node do lb_emit_store(p, p.return_ptr, value)
		if p.abi_function_type.is_foreign {
			append(
				&results,
				lbValue{node = p.return_ptr.node, type = checker.t_rawptr},
			)
		}
	case .Stack:
		unreachable()
	}

	edge := lb_emit_jump(p, p.exit)
	assert(len(results) == len(p.abi_results))
	for result, i in results do lb_add_phi_incoming(p.abi_results[i], edge, result)
}

lb_abi_create_return_phis :: proc(p: ^lbProcedure) {
	ft := p.abi_function_type
	ret := ft.result
	p.exit.terminated = false
	lb_start_block(p, p.exit)
	switch ret.kind {
	case .Ignore:
	case .Scalar:
		type := ret.type
		if ft.is_foreign && (ret.pieces[0].dt == .I8 || ret.pieces[0].dt == .I16) do type = checker.t_u32
		append(&p.abi_results, lb_create_phi(p, "result", type))
	case .Coerce:
		for part in ret.pieces {
			type := checker.t_u64
			#partial switch part.dt {
			case .F32:
				type = checker.t_f32
			case .F64:
				type = checker.t_f64
			}
			append(&p.abi_results, lb_create_phi(p, "result", type))
		}
	case .Pointer:
		if ft.is_foreign do append(&p.abi_results, lb_create_phi(p, "sret", checker.t_rawptr))
	case .Stack:
		unreachable()
	}
	p.exit.terminated = true
	lb_start_block(p, p.entry)
}

lbAbiBodyStorage :: struct {
	next_free:    ^lbAbiBodyStorage,
	saved:        lbProcedure,
	graph:        arna.Allocator,
	meta:         arna.Allocator,
	temps:        arna.Temps,
	inline_hints: map[u32]checker.ProcInlining,
	discovered:   [dynamic]^lbProcedure,
	task:         lbBodyTask,
}

lb_abi_init_body_storage :: proc(body: ^lbAbiBodyStorage) {
	graph_err := host.arena_init(&body.graph, LB_ABI_BODY_GRAPH_RESERVE)
	assert(graph_err == nil)
	meta_err := host.arena_init(&body.meta, LB_ABI_BODY_META_RESERVE)
	assert(meta_err == nil)
	for &temp in body.temps {
		err := host.arena_init(&temp, LB_ABI_BODY_TEMP_RESERVE)
		assert(err == nil)
	}
}

lb_abi_destroy_body_storage :: proc(body: ^lbAbiBodyStorage) {
	host.arena_destroy(&body.graph)
	host.arena_destroy(&body.meta)
	for &temp in body.temps do host.arena_destroy(&temp)
}

lb_abi_reset_body_storage :: proc(body: ^lbAbiBodyStorage) {
	reset(&body.graph, LB_ABI_BODY_GRAPH_KEEP)
	reset(&body.meta, LB_ABI_BODY_META_KEEP)
	for &temp in body.temps do reset(&temp, LB_ABI_BODY_TEMP_KEEP)

	reset :: proc(arena: ^arna.Allocator, keep: uint) {
		host.arena_reset(arena, false)
		// A rare large procedure should not keep its whole working set warm.
		host.arena_trim(arena, keep)
	}
}

lb_abi_open_body :: proc(p: ^lbProcedure) {
	assert(p.abi_body == nil && !p.is_foreign && !p.is_done)
	assert(lb_symbols_depth == 0)
	m := p.module
	body := lb_backend_take_body(m.backend_pool)
	body.saved = p^
	p.abi_body = body
	p.allocator = arna.allocator(&body.meta)
	body.discovered.allocator = p.allocator
	p.abi_parent = lb_curr_procedure
	lb_curr_procedure = p
	p.defer_stmts.allocator = p.allocator
	p.branch_blocks.allocator = p.allocator
	p.context_stack.allocator = p.allocator
	p.scope_stack.allocator = p.allocator
	p.multi_assign_copy_slots.allocator = p.allocator
	p.raw_input_parameters.allocator = p.allocator
	lb_begin_graph(p, &body.graph, &body.temps)
}

lb_abi_close_body :: proc(p: ^lbProcedure) {
	m := p.module
	body := p.abi_body
	assert(body != nil && lb_curr_procedure == p)
	lb_seal_procedure(p, m.abi_opt_flags)
	pool := m.backend_pool
	id := p.value.id
	parallel := pool.threads > 1 && m.prelude_done
	body.task = {
		ir = p.ir,
		params = p.params,
		name = p.name,
		ccid = p.abi_function_type.ccid,
		mode = m.abi_regalloc_mode,
		save_stencil = .Inline in m.abi_opt_flags,
	}
	local_result: lbBodyResult
	result := &local_result
	if body.task.save_stencil {
		binding := lb_proc_binding(m, id)
		assert(binding != .Undefined)
		result.saved = lb_inline_proc_metadata(p)
	}

	if parallel {
		lb_curr_procedure = p.abi_parent
		lb_abi_restore_body(p, &body.saved)
		p.is_done = true
		lb_worklist_publish(&pool.worklist, p, body.discovered[:])
	}

	emission := &lb_backend_worker.emission if lb_backend_worker != nil else &pool.emission
	begin: host.Tick
	if pool.profile && !parallel do begin = host.tick_now()
	lb_body_task_run(body, result, m.allocator, emission)
	lb_lock_symbols(m)
	if body.task.save_stencil do resize(&m.inline_procs, len(m.elf_procs))
	lb_body_result_commit(result, m, id)
	lb_unlock_symbols(m)
	if !parallel {
		if pool.profile do pool.timing.serial_tail += host.tick_since(begin)
		lb_curr_procedure = p.abi_parent
		lb_abi_restore_body(p, &body.saved)
		p.is_done = true
	}
	lb_backend_release_body(pool, body)
}

lb_abi_restore_body :: proc(p, saved: ^lbProcedure) {
	// Restore lowering state without rewriting the published symbol or procedure metadata.
	p.ir = saved.ir
	p.allocator = saved.allocator
	p.entry, p.current, p.exit = saved.entry, saved.current, saved.exit
	p.result, p.root_mem = saved.result, saved.root_mem
	p.retained = saved.retained
	p.load_addresses, p.address_info = saved.load_addresses, saved.address_info
	p.compound_locals = saved.compound_locals
	p.params, p.finished = saved.params, saved.finished
	p.abi_body, p.abi_parent = saved.abi_body, saved.abi_parent
	p.abi_results, p.abi_context = saved.abi_results, saved.abi_context
	p.call_count, p.call_stack, p.state_flags = saved.call_count, saved.call_stack, saved.state_flags
	p.return_ptr, p.sret_rvo_entity = saved.return_ptr, saved.sret_rvo_entity
	p.defer_stmts, p.blocks, p.branch_blocks = saved.defer_stmts, saved.blocks, saved.branch_blocks
	p.curr_scope, p.scope_index, p.target_list = saved.curr_scope, saved.scope_index, saved.target_list
	p.values, p.soa_values, p.direct_parameters = saved.values, saved.soa_values, saved.direct_parameters
	p.in_multi_assignment = saved.in_multi_assignment
	p.multi_assign_copy_slots = saved.multi_assign_copy_slots
	p.raw_input_parameters = saved.raw_input_parameters
	p.global_generated_index = saved.global_generated_index
	p.branch_location_pos = saved.branch_location_pos
	p.variadic_reuses = saved.variadic_reuses
	p.variadic_reuse_base_array_ptr = saved.variadic_reuse_base_array_ptr
	p.curr_stmt, p.curr_expr = saved.curr_stmt, saved.curr_expr
	p.scope_stack, p.context_stack = saved.scope_stack, saved.context_stack
	p.selector_values, p.selector_addr = saved.selector_values, saved.selector_addr
	p.tuple_fix_map, p.range_snapshot_bases = saved.tuple_fix_map, saved.range_snapshot_bases
}

lbBodyTask :: struct {
	ir:           bac.Proc,
	params:       []bac.Param_Spec,
	name:         string,
	ccid:         u32,
	mode:         bac.Regalloc_Mode,
	save_stencil: bool,
}

lbBodyResult :: struct {
	saved:   lbInlineProc,
	out:     bac.Codegen_Output,
}

lb_body_task_run :: proc(
	body: ^lbAbiBodyStorage,
	result: ^lbBodyResult,
	allocator: mem.Allocator,
	emit_storage: ^lbAbiEmitStorage,
) {
	task := &body.task
	lb_optimize_graph(&task.ir)
	if task.save_stencil {
		result.saved.stencil = lb_compact_stencil(&task.ir, allocator)
		result.saved.params = slice.clone(task.params, allocator)
	} else {
		ft := lbFunctionType{ccid = task.ccid}
		p := lbProcedure{
			ir = task.ir,
			allocator = arna.allocator(&body.meta),
			params = task.params,
			finished = true,
			metadata = {name = task.name, abi_function_type = &ft},
		}
		result.out = lb_abi_emit_body(&p, task.mode, emit_storage)
	}
}

lb_body_result_commit :: proc(result: ^lbBodyResult, m: ^lbModule, id: u32) {
	if .Inline in m.abi_opt_flags {
		assert(len(m.inline_procs[id].stencil.mem) == 0)
		m.inline_procs[id] = result.saved
	} else {
		m.elf_procs[id].out = result.out
	}
}

lbAbiEmitStorage :: struct {
	current: ^lbAbiEmitBlock,
}

lbAbiEmitBlock :: struct {
	prev:   ^lbAbiEmitBlock,
	arenas: [6]arna.Allocator,
}

lb_abi_destroy_emit_storage :: proc(storage: ^lbAbiEmitStorage) {
	for block := storage.current; block != nil; block = storage.current {
		storage.current = block.prev
		for &arena in block.arenas do host.arena_destroy(&arena)
		free(block, checker.heap_allocator())
	}
}

lb_abi_emit_body :: proc(
	p: ^lbProcedure,
	mode: bac.Regalloc_Mode,
	storage: ^lbAbiEmitStorage,
) -> bac.Codegen_Output {
	block := storage.current
	need_block := block == nil
	if !need_block {
		for &arena in block.arenas {
			need_block |= arena.reserved - arena.pos < LB_ABI_ARENA_MIN_FREE
		}
	}
	if need_block {
		block = new(lbAbiEmitBlock, checker.heap_allocator())
		block.prev = storage.current
		storage.current = block
		for &arena in block.arenas {
			err := host.arena_init(&arena, LB_ABI_ARENA_RESERVE)
			assert(err == nil)
		}
	}
	// bac's constant padding is relative to the view's origin, and its typed
	// output slices have to begin at aligned addresses.
	alignments := [6]uint{1, 1, align_of(bac.Reloc), align_of(bac.Sloc), align_of(bac.Cfi_Op), align_of(bac.Dbg_Location)}
	arenas: [6]arna.Allocator
	starts: [6]uint
	for &view, i in arenas {
		arena := &block.arenas[i]
		start := mem.align_forward_uint(arena.pos, alignments[i])
		assert(start <= arena.commited)
		starts[i] = start
		view = {
			ptr = arena.ptr[start:],
			commited = arena.commited - start,
			reserved = arena.reserved - start,
			asoc = arena.asoc,
			commit = arena.commit,
		}
	}
	out := lb_emit_proc_code(
		p,
		{&arenas[0], &arenas[1], &arenas[2], &arenas[3], &arenas[4], &arenas[5]},
		mode,
	)
	for view, i in arenas {
		block.arenas[i].pos = starts[i] + view.pos
		block.arenas[i].commited = starts[i] + view.commited
	}
	return out
}
