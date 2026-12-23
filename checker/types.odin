package checker

import "core:fmt"
import "core:mem"
import "core:strings"
import "core:sync"

global_types_are_complete: bool
empty_selection: Selection

type_info_flags_of_type :: proc(type: ^Type) -> u32 {
	if type == nil {
		return 0
	}
	flags: u32 = 0
	if is_type_comparable(type) {
		flags |= TypeInfoFlag_Comparable
	}
	if is_type_simple_compare(type) {
		flags |= TypeInfoFlag_Comparable | TypeInfoFlag_Simple_Compare
	}
	return flags
}

make_selection :: proc(
	entity: ^Entity,
	index: [dynamic]i32,
	indirect: bool,
) -> Selection {
	s := Selection {
		entity   = entity,
		index    = index,
		indirect = indirect,
	}
	return s
}

selection_add_index :: proc(s: ^Selection, index: int) {
	if raw_data(s.index) == nil {
		s.index = make([dynamic]i32, 0, permanent_allocator())
	}
	append(&s.index, i32(index))
}

selection_combine :: proc(lhs, rhs: Selection) -> Selection {
	new_sel := lhs
	new_sel.indirect = lhs.indirect || rhs.indirect
	new_sel.index = make(
		[dynamic]i32,
		len(lhs.index) + len(rhs.index),
		permanent_allocator(),
	)
	copy(new_sel.index[:], lhs.index[:])
	copy(new_sel.index[len(lhs.index):], rhs.index[:])
	return new_sel
}

sub_selection :: proc(sel: Selection, offset: int) -> Selection {
	res: Selection
	index := cast(^struct {
		data:            [^]i32,
		count, capacity: int,
		allocator:       Allocator,
	})&res.index
	index.data = &raw_data(sel.index)[offset]
	index.count = max(len(sel.index) - offset, 0)
	index.capacity = index.count
	return res
}

trim_selection :: proc(sel: Selection) -> Selection {
	res: Selection
	index := cast(^struct {
		data:            [^]i32,
		count, capacity: int,
		allocator:       Allocator,
	})&res.index
	index.data = raw_data(sel.index)
	index.count = max(len(sel.index) - 1, 0)
	index.capacity = index.count
	return res
}

type_path_init :: proc(tp: ^TypePath) {
	tp.path.allocator = heap_allocator()
}

type_path_free :: proc(tp: ^TypePath) {
	mutex_lock(&tp.mutex)
	delete(tp.path)
	mutex_unlock(&tp.mutex)
}

type_path_print_illegal_cycle :: proc(tp: ^TypePath, start_index: int) {
	assert(tp != nil)
	assert(start_index < len(tp.path))
	e := tp.path[start_index]
	assert(e != nil)
	error(e.token, "Illegal type declaration cycle of `%s`", e.token.string)
	// NOTE(bill): Print cycle, if it's deep enough
	for j := start_index; j < len(tp.path); j += 1 {
		e := tp.path[j]
		error(e.token, "\t%s refers to", e.token.string)
	}
	// NOTE(bill): This will only print if the path count > 1
	error(e.token, "\t%s", e.token.string)
	tp.failure = true
	sync.atomic_store(&e.type.failure, true)
	sync.atomic_store(&base_type(e.type).failure, true)
}

type_path_push :: proc(tp: ^TypePath, t: ^Type) -> bool {
	assert(tp != nil)
	if t.kind != Type_Named {
		return false
	}
	e := t.Named.type_name
	mutex_lock(&tp.mutex)
	for i := 0; i < len(tp.path); i += 1 {
		p := tp.path[i]
		if p == e {
			type_path_print_illegal_cycle(tp, i)
		}
	}
	append(&tp.path, e)
	mutex_unlock(&tp.mutex)
	return true
}

type_path_pop :: proc(tp: ^TypePath) {
	if tp != nil {
		mutex_lock(&tp.mutex)
		if len(tp.path) > 0 {
			pop(&tp.path)
		}
		mutex_unlock(&tp.mutex)
	}
}

FAILURE_SIZE :: 0
FAILURE_ALIGNMENT :: 0

base_type :: proc(t: ^Type) -> ^Type {
	t := t
	for {
		if t == nil {break}
		if t.kind != Type_Named {break}
		if t == t.Named.base {return t_invalid}
		t = t.Named.base
	}
	return t
}

base_named_type :: proc(t: ^Type) -> ^Type {
	t := t
	if t.kind != Type_Named {return t_invalid}
	prev_named := t
	t = t.Named.base
	for {
		if t == nil {break}
		if t.kind != Type_Named {break}
		if t == t.Named.base {return t_invalid}
		prev_named = t
		t = t.Named.base
	}
	return prev_named
}

base_enum_type :: proc(t: ^Type) -> ^Type {
	bt := base_type(t)
	if bt != nil && bt.kind == Type_Enum {
		return bt.Enum.base_type
	}
	return t
}

core_type :: proc(t: ^Type) -> ^Type {
	t := t
	// each step strictly unwraps one layer; this only bounds a cycle
	CORE_TYPE_MAX_DEPTH :: 1024
	for depth := 0; depth < CORE_TYPE_MAX_DEPTH; depth += 1 {
		if t == nil {return t}
		#partial switch t.kind {
		case Type_Named:
			if t == t.Named.base {return t_invalid}
			t = t.Named.base
			continue
		case Type_Enum:
			if t == t.Enum.base_type {return t_invalid}
			t = t.Enum.base_type
			continue
		case Type_BitField:
			if t == t.BitField.backing_type {return t_invalid}
			t = t.BitField.backing_type
			continue
		}
		return t
	}
	return t_invalid
}

set_base_type :: proc(t, base: ^Type) {
	if t != nil && t.kind == Type_Named {
		t.Named.base = base
	}
}

type_alloc_size :: proc(kind: TypeKind) -> int {
	size := int(offset_of(Type, Basic)) + type_variant_sizes[int(kind)]
	return (size + align_of(Type) - 1) &~ (int(align_of(Type)) - 1)
}

global_type_kind_counts: [int(Type_Count)]int

alloc_type :: proc(kind: TypeKind) -> ^Type {
	p, err := mem.alloc(
		type_alloc_size(kind),
		align_of(Type),
		permanent_allocator(),
	)
	shim_alloc_assert(err)
	t := (^Type)(p)
	sync.atomic_add_explicit(&global_type_kind_counts[int(kind)], 1, .Relaxed)
	t.kind = kind
	sync.atomic_store(&t.cached_size, -1)
	sync.atomic_store(&t.cached_align, -1)
	return t
}

alloc_type_generic :: proc(
	scope: ^Scope,
	id: i64,
	interned_name: InternedString,
	specialized: ^Type,
) -> ^Type {
	t := alloc_type(Type_Generic)
	t.Generic.id = id
	t.Generic.name = string_interner_load(interned_name)
	t.Generic.interned_name = interned_name
	t.Generic.specialized = specialized
	t.Generic.scope = scope
	return t
}

alloc_type_pointer :: proc(elem: ^Type) -> ^Type {
	if elem == nil {
		return alloc_type(Type_Pointer)
	}
	cached := sync.atomic_load_explicit(&elem.cached_pointer, .Acquire)
	if cached != nil {
		return cached
	}
	t := alloc_type(Type_Pointer)
	t.Pointer.elem = elem
	observed, ok := sync.atomic_compare_exchange_strong(
		&elem.cached_pointer,
		cached,
		t,
	)
	if ok {
		return t
	}
	return observed
}

alloc_type_multi_pointer :: proc(elem: ^Type) -> ^Type {
	t := alloc_type(Type_MultiPointer)
	t.MultiPointer.elem = elem
	return t
}

alloc_type_soa_pointer :: proc(elem: ^Type) -> ^Type {
	t := alloc_type(Type_SoaPointer)
	t.SoaPointer.elem = elem
	return t
}

alloc_type_pointer_to_multi_pointer :: proc(ptr: ^Type) -> ^Type {
	original_type := ptr
	ptr := base_type(ptr)
	if ptr.kind == Type_Pointer {
		return alloc_type_multi_pointer(ptr.Pointer.elem)
	} else if ptr.kind != Type_MultiPointer {
		fmt.panicf(
			"Invalid type: %s",
			strings.to_string(type_to_string(original_type)),
		)
	}
	return original_type
}

alloc_type_multi_pointer_to_pointer :: proc(ptr: ^Type) -> ^Type {
	original_type := ptr
	ptr := base_type(ptr)
	if ptr.kind == Type_MultiPointer {
		return alloc_type_pointer(ptr.MultiPointer.elem)
	} else if ptr.kind != Type_Pointer {
		fmt.panicf(
			"Invalid type: %s",
			strings.to_string(type_to_string(original_type)),
		)
	}
	return original_type
}

alloc_type_array :: proc(
	elem: ^Type,
	count: i64,
	generic_count: ^Type = nil,
) -> ^Type {
	if generic_count != nil {
		t := alloc_type(Type_Array)
		t.Array.elem = elem
		t.Array.count = count
		t.Array.generic_count = generic_count
		return t
	}
	t := alloc_type(Type_Array)
	t.Array.elem = elem
	t.Array.count = count
	return t
}

alloc_type_matrix :: proc(
	elem: ^Type,
	row_count, column_count: i64,
	generic_row_count, generic_column_count: ^Type,
	is_row_major: bool,
) -> ^Type {
	if generic_row_count != nil || generic_column_count != nil {
		t := alloc_type(Type_Matrix)
		t.Matrix.elem = elem
		t.Matrix.row_count = row_count
		t.Matrix.column_count = column_count
		t.Matrix.generic_row_count = generic_row_count
		t.Matrix.generic_column_count = generic_column_count
		t.Matrix.is_row_major = is_row_major
		return t
	}
	t := alloc_type(Type_Matrix)
	t.Matrix.elem = elem
	t.Matrix.row_count = row_count
	t.Matrix.column_count = column_count
	t.Matrix.is_row_major = is_row_major
	return t
}

alloc_type_enumerated_array :: proc(
	elem, index: ^Type,
	min_value, max_value: ^ExactValue,
	count: int,
	op: TokenKind,
) -> ^Type {
	t := alloc_type(Type_EnumeratedArray)
	t.EnumeratedArray.elem = elem
	t.EnumeratedArray.index = index
	t.EnumeratedArray.min_value = permanent_alloc_item(ExactValue)
	t.EnumeratedArray.max_value = permanent_alloc_item(ExactValue)
	t.EnumeratedArray.min_value^ = min_value^
	t.EnumeratedArray.max_value^ = max_value^
	t.EnumeratedArray.op = op
	if count == 0 {
		t.EnumeratedArray.count = 0
	} else {
		t.EnumeratedArray.count =
			1 + exact_value_to_i64(exact_value_sub(max_value^, min_value^))
	}
	return t
}

alloc_type_slice :: proc(elem: ^Type) -> ^Type {
	t := alloc_type(Type_Slice)
	t.Slice.elem = elem
	return t
}

alloc_type_dynamic_array :: proc(elem: ^Type) -> ^Type {
	t := alloc_type(Type_DynamicArray)
	t.DynamicArray.elem = elem
	return t
}

alloc_type_fixed_capacity_dynamic_array :: proc(
	elem: ^Type,
	capacity: i64,
	generic_capacity: ^Type = nil,
) -> ^Type {
	if generic_capacity != nil {
		t := alloc_type(Type_FixedCapacityDynamicArray)
		t.FixedCapacityDynamicArray.elem = elem
		t.FixedCapacityDynamicArray.capacity = capacity
		t.FixedCapacityDynamicArray.generic_capacity = generic_capacity
		t.FixedCapacityDynamicArray.padding_needed = -1
		return t
	}
	t := alloc_type(Type_FixedCapacityDynamicArray)
	t.FixedCapacityDynamicArray.elem = elem
	t.FixedCapacityDynamicArray.capacity = capacity
	t.FixedCapacityDynamicArray.padding_needed = -1
	return t
}

alloc_type_struct :: proc() -> ^Type {
	t := alloc_type(Type_Struct)
	return t
}

alloc_type_struct_complete :: proc() -> ^Type {
	t := alloc_type(Type_Struct)
	wait_signal_set(&t.Struct.fields_wait_signal)
	wait_signal_set(&t.Struct.polymorphic_wait_signal)
	return t
}

alloc_type_union :: proc() -> ^Type {
	t := alloc_type(Type_Union)
	return t
}

alloc_type_enum :: proc() -> ^Type {
	t := alloc_type(Type_Enum)
	t.Enum.min_value = permanent_alloc_item(ExactValue)
	t.Enum.max_value = permanent_alloc_item(ExactValue)
	return t
}

alloc_type_bit_field :: proc() -> ^Type {
	t := alloc_type(Type_BitField)
	return t
}

alloc_type_named :: proc(
	name: string,
	base: ^Type,
	type_name: ^Entity,
) -> ^Type {
	t := alloc_type(Type_Named)
	t.Named.name = name
	t.Named.base = base
	if base != t {
		t.Named.base = base_type(base)
	}
	t.Named.type_name = type_name
	return t
}

is_calling_convention_none :: proc(
	calling_convention: ProcCallingConvention,
) -> bool {
	#partial switch calling_convention {
	case ProcCC_None, ProcCC_InlineAsm:
		return true
	}
	return false
}

is_calling_convention_odin :: proc(
	calling_convention: ProcCallingConvention,
) -> bool {
	#partial switch calling_convention {
	case ProcCC_Odin, ProcCC_Contextless:
		return true
	}
	return false
}

is_calling_convention_must_tail_allowed :: proc(
	calling_convention: ProcCallingConvention,
) -> bool {
	#partial switch calling_convention {
	case ProcCC_Odin:
		return false
	}
	return true
}

alloc_type_tuple :: proc() -> ^Type {
	t := alloc_type(Type_Tuple)
	return t
}

alloc_type_proc :: proc(
	scope: ^Scope,
	params: ^Type,
	param_count: int,
	results: ^Type,
	result_count: int,
	variadic: bool,
	calling_convention: ProcCallingConvention,
) -> ^Type {
	t := alloc_type(Type_Proc)

	if variadic {
		if param_count == 0 {
			panic("variadic procedure must have at least one parameter")
		}
		assert(params != nil && params.kind == Type_Tuple)
		e := params.Tuple.variables[param_count - 1]
		if base_type(e.type).kind != Type_Slice {
			// NOTE(bill): For custom calling convention
			panic("variadic parameter must be of type slice")
		}
	}

	t.Proc.scope = scope
	t.Proc.params = params
	t.Proc.param_count = i32(param_count)
	t.Proc.results = results
	t.Proc.result_count = i32(result_count)
	t.Proc.variadic = variadic
	t.Proc.calling_convention = calling_convention
	return t
}

alloc_type_bit_set :: proc() -> ^Type {
	t := alloc_type(Type_BitSet)
	return t
}

alloc_type_simd_vector :: proc(
	count: i64,
	elem: ^Type,
	generic_count: ^Type = nil,
) -> ^Type {
	t := alloc_type(Type_SimdVector)
	t.SimdVector.count = count
	t.SimdVector.elem = elem
	t.SimdVector.generic_count = generic_count
	return t
}

type_deref :: proc(t: ^Type, allow_multi_pointer: bool = false) -> ^Type {
	if t != nil {
		bt := base_type(t)
		if bt == nil {
			return nil
		}
		#partial switch bt.kind {
		case Type_Pointer:
			return bt.Pointer.elem
		case Type_SoaPointer:
			{
				elem := base_type(bt.SoaPointer.elem)
				assert(
					elem.kind == Type_Struct && elem.Struct.soa_kind != StructSoa_None,
				)
				return elem.Struct.soa_elem
			}
		case Type_MultiPointer:
			if allow_multi_pointer {
				return bt.MultiPointer.elem
			}
			break
		}
	}
	return t
}

is_type_named :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	if t.kind == Type_Basic {
		return true
	}
	return t.kind == Type_Named
}
is_type_boolean :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Boolean) != 0
	}
	return false
}
is_type_integer :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Integer) != 0
	}
	return false
}
is_type_integer_like :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & (BasicFlag_Integer | BasicFlag_Boolean)) != 0
	}
	if t.kind == Type_BitSet {
		if t.BitSet.underlying != nil {
			return is_type_integer_like(t.BitSet.underlying)
		}
		return true
	}
	return false
}
is_type_unsigned :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Unsigned) != 0
	}
	if t.kind == Type_Enum {
		return is_type_unsigned(t.Enum.base_type)
	}
	return false
}
is_type_integer_128bit :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Integer) != 0 && t.Basic.size == 16
	}
	return false
}
is_type_rune :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Rune) != 0
	}
	return false
}
is_type_integer_or_float :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & (BasicFlag_Integer | BasicFlag_Float)) != 0
	}
	return false
}
is_type_numeric :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Numeric) != 0
	} else if t.kind == Type_Enum {
		return is_type_numeric(t.Enum.base_type)
	}
	// TODO(bill): Should this be here?
	if t.kind == Type_Array {
		return is_type_numeric(t.Array.elem)
	}
	return false
}
is_type_string :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_String) != 0
	}
	return false
}
is_type_string16 :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_string16
	}
	return false
}
is_type_cstring :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_cstring
	}
	return false
}
is_type_cstring16 :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_cstring16
	}
	return false
}
is_type_typed :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Untyped) == 0
	}
	return true
}
is_type_untyped :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Untyped) != 0
	}
	return false
}
is_type_ordered :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case Type_Basic:
		return (t.Basic.flags & BasicFlag_Ordered) != 0
	case Type_Pointer:
		return true
	case Type_MultiPointer:
		return true
	}
	return false
}
is_type_ordered_numeric :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case Type_Basic:
		return (t.Basic.flags & BasicFlag_OrderedNumeric) != 0
	case Type_Enum:
		return is_type_ordered_numeric(t.Enum.base_type)
	}
	return false
}
is_type_constant_type :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case Type_Basic:
		if t.Basic.kind == Basic_typeid {
			return true
		}
		return (t.Basic.flags & BasicFlag_ConstantType) != 0
	case Type_BitSet:
		return true
	case Type_Proc:
		return true
	case Type_Array:
		return is_type_constant_type(t.Array.elem)
	case Type_EnumeratedArray:
		return is_type_constant_type(t.EnumeratedArray.elem)
	case Type_SimdVector:
		return is_type_constant_type(t.SimdVector.elem)
	case Type_Matrix:
		return is_type_constant_type(t.Matrix.elem)
	}
	return false
}
is_type_float :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Float) != 0
	}
	return false
}
is_type_complex :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Complex) != 0
	}
	return false
}
is_type_quaternion :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Quaternion) != 0
	}
	return false
}
is_type_complex_or_quaternion :: proc(t: ^Type) -> bool {
	t := t
	t = core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & (BasicFlag_Complex | BasicFlag_Quaternion)) != 0
	}
	return false
}
is_type_pointer :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return (t.Basic.flags & BasicFlag_Pointer) != 0
	}
	return t.kind == Type_Pointer
}
is_type_soa_pointer :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_SoaPointer
}
is_type_multi_pointer :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_MultiPointer
}
is_type_internally_pointer_like :: proc(t: ^Type) -> bool {
	return(
		is_type_pointer(t) ||
		is_type_multi_pointer(t) ||
		is_type_cstring(t) ||
		is_type_cstring16(t) ||
		is_type_proc(t) \
	)
}
is_type_tuple :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_Tuple
}
is_type_uintptr :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_uintptr
	}
	return false
}
is_type_rawptr :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_rawptr
	}
	return false
}
is_type_u8 :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_u8
	}
	return false
}
is_type_u16 :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	if t.kind == Type_Basic {
		return t.Basic.kind == Basic_u16
	}
	return false
}
is_type_array :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_Array
}
is_type_enumerated_array :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_EnumeratedArray
}
is_type_matrix :: proc(t: ^Type) -> bool {
	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == Type_Matrix
}
matrix_type_stride_in_bytes :: proc(t: ^Type, tp: ^TypePath) -> i64 {
	t := t
	t = base_type(t)
	assert(t.kind == Type_Matrix)
	if t.Matrix.stride_in_bytes != 0 {
		return t.Matrix.stride_in_bytes
	} else if t.Matrix.row_count == 0 {
		return 0
	}

	elem_size: i64
	if tp != nil {
		elem_size = type_size_of_internal(t.Matrix.elem, tp)
	} else {
		elem_size = type_size_of(t.Matrix.elem)
	}

	stride_in_bytes: i64 = 0

	// NOTE(bill, 2021-10-25): The alignment strategy here is to have zero padding
	// It would be better for performance to pad each column/row so that each column/row
	// could be maximally aligned but as a compromise, having no padding will be
	// beneficial to third libraries that assume no padding

	if t.Matrix.is_row_major {
		stride_in_bytes = elem_size * t.Matrix.column_count
	} else {
		stride_in_bytes = elem_size * t.Matrix.row_count
	}
	t.Matrix.stride_in_bytes = stride_in_bytes
	return stride_in_bytes
}
matrix_type_stride_in_elems :: proc(t: ^Type) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)
	stride := matrix_type_stride_in_bytes(t, nil)
	return stride / max(1, type_size_of(t.Matrix.elem))
}
matrix_align_of :: proc(t: ^Type, tp: ^TypePath) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)

	elem := t.Matrix.elem

	pop := type_path_push(tp, elem)
	if tp.failure {
		return FAILURE_ALIGNMENT
	}

	elem_align := type_align_of_internal(elem, tp)
	if pop {type_path_pop(tp)}

	// NOTE(bill): Matrices have no padding, so align to the largest power of two dividing the stride,
	// i.e. each column (row if #row_major) is aligned, capped at 16 so the layout is the same across targets
	stride := matrix_type_stride_in_bytes(t, tp)
	align := stride & -stride
	return clamp(align, elem_align, min(16, build_context.max_simd_align))
}
matrix_type_total_internal_elems :: proc(t: ^Type) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)
	size := type_size_of(t)
	elem_size := type_size_of(t.Matrix.elem)
	return size / max(elem_size, 1)
}
matrix_indices_to_offset :: proc(
	t: ^Type,
	row_index, column_index: i64,
) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)
	assert(0 <= row_index && row_index < t.Matrix.row_count)
	assert(0 <= column_index && column_index < t.Matrix.column_count)
	stride_elems := matrix_type_stride_in_elems(t)
	if t.Matrix.is_row_major {
		return column_index + stride_elems * row_index
	} else {
		// NOTE(bill): Column-major layout internally
		return row_index + stride_elems * column_index
	}
}
matrix_row_major_index_to_offset :: proc(t: ^Type, index: i64) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)

	row_index := index / t.Matrix.column_count
	column_index := index % t.Matrix.column_count
	return matrix_indices_to_offset(t, row_index, column_index)
}
matrix_column_major_index_to_offset :: proc(t: ^Type, index: i64) -> i64 {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)

	row_index := index % t.Matrix.row_count
	column_index := index / t.Matrix.row_count
	return matrix_indices_to_offset(t, row_index, column_index)
}
is_matrix_square :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	assert(t.kind == .Type_Matrix)
	return t.Matrix.row_count == t.Matrix.column_count
}
is_type_valid_for_matrix_elems :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if is_type_integer(t) {
		return true
	} else if is_type_float(t) {
		return true
	} else if is_type_complex(t) {
		return true
	}
	if t.kind == .Type_Generic {
		return true
	}
	return false
}
is_type_dynamic_array :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_DynamicArray
}
is_type_fixed_capacity_dynamic_array :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_FixedCapacityDynamicArray
}
is_type_slice :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Slice
}
is_type_proc :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Proc
}
is_type_asm_proc :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Proc && t.Proc.calling_convention == .ProcCC_InlineAsm
}
is_type_simd_vector :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_SimdVector
}
type_unsigned_equivalent :: proc(t: ^Type) -> ^Type {

	t := t
	original_type := t
	t = base_type(t)
	if is_type_simd_vector(t) {
		if is_type_unsigned(t.SimdVector.elem) {
			return original_type
		}
		return alloc_type_simd_vector(
			t.SimdVector.count,
			type_unsigned_equivalent(t.SimdVector.elem),
			nil,
		)
	}

	sz := type_size_of(t)
	switch sz {
	case 1:
		return t_u8
	case 2:
		return t_u16
	case 4:
		return t_u32
	case 8:
		return t_u64
	case 16:
		return t_u128
	}
	fmt.panicf(
		"No known equivalent unsigned integer sized for %s",
		strings.to_string(type_to_string(t)),
	)
}
type_signed_equivalent :: proc(t: ^Type) -> ^Type {

	t := t
	original_type := t
	t = base_type(t)
	if is_type_simd_vector(t) {
		if !is_type_unsigned(t.SimdVector.elem) {
			return original_type
		}
		return alloc_type_simd_vector(
			t.SimdVector.count,
			type_signed_equivalent(t.SimdVector.elem),
			nil,
		)
	}

	sz := type_size_of(t)
	switch sz {
	case 1:
		return t_i8
	case 2:
		return t_i16
	case 4:
		return t_i32
	case 8:
		return t_i64
	case 16:
		return t_i128
	}
	fmt.panicf(
		"No known equivalent signed integer sized for %s",
		strings.to_string(type_to_string(t)),
	)
}
base_array_type :: proc(t: ^Type) -> ^Type {
	bt := base_type(t)
	if is_type_array(bt) {
		return bt.Array.elem
	} else if is_type_enumerated_array(bt) {
		return bt.EnumeratedArray.elem
	} else if is_type_simd_vector(bt) {
		return bt.SimdVector.elem
	} else if is_type_fixed_capacity_dynamic_array(bt) {
		return bt.FixedCapacityDynamicArray.elem
	} else if is_type_matrix(bt) {
		return bt.Matrix.elem
	}
	return t
}
base_any_array_type :: proc(t: ^Type) -> ^Type {
	bt := base_type(t)
	if is_type_array(bt) {
		return bt.Array.elem
	} else if is_type_slice(bt) {
		return bt.Slice.elem
	} else if is_type_dynamic_array(bt) {
		return bt.DynamicArray.elem
	} else if is_type_fixed_capacity_dynamic_array(bt) {
		return bt.FixedCapacityDynamicArray.elem
	} else if is_type_enumerated_array(bt) {
		return bt.EnumeratedArray.elem
	} else if is_type_simd_vector(bt) {
		return bt.SimdVector.elem
	} else if is_type_matrix(bt) {
		return bt.Matrix.elem
	}
	return t
}
is_type_generic :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Generic
}
is_type_u8_slice :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Slice {
		return is_type_u8(t.Slice.elem)
	}
	return false
}
is_type_u8_array :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Array {
		return is_type_u8(t.Array.elem)
	}
	return false
}
is_type_u8_ptr :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Pointer {
		return is_type_u8(t.Pointer.elem)
	}
	return false
}
is_type_u8_multi_ptr :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_MultiPointer {
		return is_type_u8(t.Slice.elem)
	}
	return false
}
is_type_rune_array :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Array {
		return is_type_rune(t.Array.elem)
	}
	return false
}
is_type_u16_slice :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Slice {
		return is_type_u16(t.Slice.elem)
	}
	return false
}
is_type_u16_array :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Array {
		return is_type_u16(t.Array.elem)
	}
	return false
}
is_type_u16_ptr :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_Pointer {
		return is_type_u16(t.Pointer.elem)
	}
	return false
}
is_type_u16_multi_ptr :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	if t.kind == .Type_MultiPointer {
		return is_type_u16(t.Slice.elem)
	}
	return false
}
is_type_array_like :: proc(t: ^Type) -> bool {
	return is_type_array(t) || is_type_enumerated_array(t)
}
get_array_type_count :: proc(t: ^Type) -> i64 {
	bt := base_type(t)
	if bt.kind == .Type_Array {
		return bt.Array.count
	} else if bt.kind == .Type_EnumeratedArray {
		return bt.EnumeratedArray.count
	} else if bt.kind == .Type_SimdVector {
		return bt.SimdVector.count
	}
	assert(is_type_array_like(t))
	return -1
}
core_array_type :: proc(t: ^Type) -> ^Type {

	t := t
	for {
		t = base_array_type(t)
		#partial switch t.kind {
		case .Type_Array, .Type_EnumeratedArray, .Type_SimdVector, .Type_Matrix:
		case:
			return t
		}
	}
}
core_broadcastable_elem_type :: proc(t: ^Type) -> ^Type {

	t := t
	for is_type_array(t) {
		t = base_array_type(t)
	}
	return t
}
type_array_depth :: proc(t: ^Type) -> i32 {

	t := t
	depth: i32 = 0
	for is_type_array_like(t) {
		t = base_array_type(t)
		depth += 1
	}
	return depth
}
type_math_rank :: proc(t: ^Type) -> i32 {

	t := t
	rank: i32 = 0
	for {
		t = base_type(t)
		#partial switch t.kind {
		case .Type_Array:
			rank += 1
			t = t.Array.elem
		case .Type_Matrix:
			rank += 2
			t = t.Matrix.elem
		case:
			return rank
		}
	}
}
base_complex_elem_type :: proc(t: ^Type) -> ^Type {

	t := t
	t = core_type(t)
	if t.kind == .Type_Basic {
		#partial switch t.Basic.kind {
		case .Basic_complex32:
			return t_f16
		case .Basic_complex64:
			return t_f32
		case .Basic_complex128:
			return t_f64
		case .Basic_quaternion64:
			return t_f16
		case .Basic_quaternion128:
			return t_f32
		case .Basic_quaternion256:
			return t_f64
		case .Basic_UntypedComplex:
			return t_untyped_float
		case .Basic_UntypedQuaternion:
			return t_untyped_float
		}
	}
	panic("Invalid complex type")
}
is_type_struct :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Struct
}
is_type_union :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Union
}
is_type_soa_struct :: proc(t: ^Type) -> bool {

	t := t
	t = base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Struct && t.Struct.soa_kind != .StructSoa_None
}
// The number of data fields (columns) of an #soa type: one per field, or element, of its element type, after splitting the fields marked `#soa_split`
soa_field_count :: proc(t: ^Type) -> int {
	return int(soa_split_column_count(base_type(t).Struct.soa_elem))
}
// The fields of `#soa[N]T` and `#soa[dynamic; N]T` hold their elements inline, as `[N]T` arrays
soa_has_inline_fields :: proc(t: ^Type) -> bool {
	t := base_type(t)
	return(
		t.Struct.soa_kind == StructSoa_Fixed ||
		t.Struct.soa_kind == StructSoa_FixedCapacityDynamic \
	)
}
// The type of a column of an #soa array other than `#soa[N]T`: a slice of its `len` elements, made from its pointer or inline array
soa_column_slice_type :: proc(column_type: ^Type) -> ^Type {
	column := base_type(column_type)
	if column.kind == Type_Array {
		return alloc_type_slice(column.Array.elem)
	}
	assert(column.kind == Type_MultiPointer)
	return alloc_type_slice(column.MultiPointer.elem)
}
// A column reached through `using` is a slice of its `len` elements, as `s.x` is
soa_using_column_type :: proc(parent_type, field_type: ^Type) -> ^Type {
	soa := base_type(type_deref(parent_type))
	if soa == nil ||
	   !is_type_soa_struct(soa) ||
	   soa.Struct.soa_kind == StructSoa_Fixed {
		return nil
	}
	field := base_type(field_type)
	if field.kind != Type_MultiPointer && field.kind != Type_Array {
		return nil
	}
	return soa_column_slice_type(field)
}
is_type_soa_slice :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_Struct && t.Struct.soa_kind == StructSoa_Slice
}
// The type of a `#soa_split` field: its fields, or the elements of the array, become columns of their own
is_type_soa_splittable :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case Type_Struct:
		return !t.Struct.is_raw_union && t.Struct.soa_kind == StructSoa_None
	case Type_Array:
		return t.Array.count <= 4
	}
	return false
}
is_soa_split_field :: proc(f: ^Entity) -> bool {
	return(
		f.kind == Entity_Variable &&
		(sync.atomic_load(&f.flags) & EntityFlag_SoaSplit) != 0 &&
		is_type_soa_splittable(f.type) \
	)
}
// The #soa columns the field `f` of a split value takes
soa_field_column_count :: proc(f: ^Entity) -> i32 {
	return is_soa_split_field(f) ? soa_split_column_count(f.type) : 1
}
// The #soa columns a split value of type `t` takes: one for each of its lanes, or for each of its fields after splitting those marked `#soa_split`
soa_split_column_count :: proc(t: ^Type) -> i32 {
	t := base_type(t)
	if t.kind == Type_Array {return i32(t.Array.count)}
	count: i32
	for f in t.Struct.fields {
		count += soa_field_column_count(f)
	}
	return count
}
// The first of the #soa columns of field (or lane) `index` of the split value of type `t`
soa_split_column_offset :: proc(t: ^Type, index: i32) -> i32 {
	t := base_type(t)
	if t.kind == Type_Array {return index}
	offset: i32
	for i: i32 = 0; i < index; i += 1 {
		offset += soa_field_column_count(t.Struct.fields[i])
	}
	return offset
}
soa_column_name :: proc(prefix, name: string) -> string {
	if len(prefix) == 0 {return name}
	return strings.concatenate({prefix, ".", name}, permanent_allocator())
}
// The field of the split struct `t` whose columns hold `*column`. `*column` becomes the column within that field's value.
soa_split_column_field :: proc(t: ^Type, column: ^i32) -> i32 {
	t := base_type(t)
	assert(t.kind == Type_Struct)
	for i := 0; i < len(t.Struct.fields); i += 1 {
		count := soa_field_column_count(t.Struct.fields[i])
		if column^ < count {
			return i32(i)
		}
		column^ -= count
	}
	fmt.panicf(
		"#soa column out of range for '%s'",
		strings.to_string(type_to_string(t)),
	)
}
// Walks `sel` from `*depth` through the split value of type `t`, adding the column offset of each step to `*column`.
// Returns the type of the `#soa_split` field's value `sel` ends at, or nullptr after the first step that is not
// a `#soa_split` field, with `*depth` just past that step.
soa_split_select :: proc(
	t: ^Type,
	sel: Selection,
	depth: ^int,
	column: ^i32,
) -> ^Type {
	t := t
	for {
		bt := base_type(t)
		index := sel.index[depth^]
		depth^ += 1
		column^ += soa_split_column_offset(bt, index)
		if bt.kind != Type_Struct || !is_soa_split_field(bt.Struct.fields[index]) {
			return nil
		}
		t = bt.Struct.fields[index].type
		if depth^ == len(sel.index) {return t}
	}
}
// Whether every field along `sel` from `t` is a `#soa_split` field. The value it selects in an #soa element is then
// spread over columns.
is_soa_split_selection :: proc(t: ^Type, sel: Selection) -> bool {
	depth: int
	column: i32
	return len(sel.index) > 0 && soa_split_select(t, sel, &depth, &column) != nil
}
// Fills in the columns of the #soa struct `soa` from `*index` on with those of the split value of type `t`,
// named as fields and lanes under `prefix` (e.g. `pos.x`)
soa_columns_of :: proc(
	soa: ^Type,
	scope: ^Scope,
	t: ^Type,
	prefix: string,
	index: ^int,
) {
	lanes := [4]string{"x", "y", "z", "w"}

	t := base_type(t)
	count := t.kind == Type_Array ? int(t.Array.count) : len(t.Struct.fields)
	for i := 0; i < count; i += 1 {
		token: Token
		type: ^Type
		if t.kind == Type_Array {
			token = make_token_ident(soa_column_name(prefix, lanes[i]))
			type = t.Array.elem
		} else {
			f := t.Struct.fields[i]
			token = f.token
			token.string = soa_column_name(prefix, f.token.string)
			if is_soa_split_field(f) {
				soa_columns_of(soa, scope, f.type, token.string, index)
				continue
			}
			type = f.type
			if t.Struct.tags != nil {
				soa.Struct.tags[index^] = t.Struct.tags[i]
			}
		}

		column_type :=
			soa_has_inline_fields(soa) ? alloc_type_array(type, i64(soa.Struct.soa_count)) : alloc_type_multi_pointer(type)
		column := alloc_entity_field(scope, token, column_type, false, i32(index^))
		if soa.Struct.soa_kind != StructSoa_Fixed {
			sync.atomic_or(&column.flags, EntityFlag_SoaPtrField)
		}
		soa.Struct.fields[index^] = column
		index^ += 1
	}
}
// Allocates the fields of the #soa struct `soa` and fills in its columns, returning their number.
// The caller fills in the `extra_field_count` hidden fields after them (e.g. `__$len`) and adds the columns to `scope`.
soa_make_columns :: proc(
	soa: ^Type,
	scope: ^Scope,
	extra_field_count: int,
) -> int {
	count := soa_field_count(soa)
	soa.Struct.fields = permanent_slice_make(^Entity, count + extra_field_count)
	soa.Struct.tags = permanent_alloc_array(string, count + extra_field_count)

	index: int
	soa_columns_of(soa, scope, soa.Struct.soa_elem, "", &index)
	return count
}
// Whether the element `t` and the types of its `#soa_split` fields, at any depth, have all their fields
soa_split_types_complete :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind != Type_Struct {return true}
	if sync.atomic_load(&t.Struct.fields_wait_signal.futex) == 0 {return false}
	for f in t.Struct.fields {
		if is_soa_split_field(f) &&
		   !soa_split_types_complete(f.type) {return false}
	}
	return true
}
wait_for_soa_split_types :: proc(t: ^Type) {
	t := base_type(t)
	if t.kind != Type_Struct {return}
	wait_for_record_signal(
		&t.Struct.fields_wait_signal,
		&t.Struct.checking_thread,
	)
	for f in t.Struct.fields {
		if is_soa_split_field(f) {wait_for_soa_split_types(f.type)}
	}
}
// `soa` is `#soa[N]T` and `array` is `[N]T`, for the same `N` and `T`
is_type_soa_of_array :: proc(soa, array: ^Type) -> bool {
	soa := base_type(soa)
	array := base_type(array)
	if soa == nil || array == nil {return false}
	return(
		soa.kind == Type_Struct &&
		soa.Struct.soa_kind == StructSoa_Fixed &&
		array.kind == Type_Array &&
		array.Array.count == i64(soa.Struct.soa_count) &&
		are_types_identical(array.Array.elem, soa.Struct.soa_elem) \
	)
}
is_type_soa_dynamic_array :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_Struct && t.Struct.soa_kind == StructSoa_Dynamic
}
is_type_no_alias_data :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case Type_Basic:
		return t.Basic.kind == Basic_string || t.Basic.kind == Basic_string16
	case Type_Slice:
		return true
	case Type_DynamicArray:
		return true
	case Type_Struct:
		return(
			t.Struct.soa_kind == StructSoa_Slice ||
			t.Struct.soa_kind == StructSoa_Dynamic \
		)
	}
	return false
}
is_type_raw_union :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_Struct && t.Struct.is_raw_union
}
is_type_enum :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_Enum
}
is_type_bit_set :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_BitSet
}
is_type_bit_field :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_BitField
}
is_type_map :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == Type_Map
}
is_type_union_maybe_pointer :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	if t.kind == Type_Union {wait_for_union_variants(t)}
	if t.kind == Type_Union && len(t.Union.variants) == 1 {
		v := t.Union.variants[0]
		return is_type_internally_pointer_like(v)
	}
	return false
}
is_type_union_maybe_pointer_original_alignment :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	if t.kind == Type_Union {wait_for_union_variants(t)}
	if t.kind == Type_Union && len(t.Union.variants) == 1 {
		v := t.Union.variants[0]
		if is_type_internally_pointer_like(v) {
			return type_align_of(v) == type_align_of(t)
		}
	}
	return false
}
type_endian_kind_of :: proc(t: ^Type) -> TypeEndianKind {
	t := core_type(t)
	if t.kind == Type_Basic {
		if (t.Basic.flags & BasicFlag_EndianLittle) != 0 {return TypeEndian_Little}
		if (t.Basic.flags & BasicFlag_EndianBig) != 0 {return TypeEndian_Big}
	} else if t.kind == Type_BitSet {
		return type_endian_kind_of(bit_set_to_int(t))
	}
	return TypeEndian_Platform
}
is_type_endian_big :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		if (t.Basic.flags & BasicFlag_EndianBig) != 0 {
			return true
		} else if (t.Basic.flags & BasicFlag_EndianLittle) != 0 {
			return false
		}
		return build_context.endian_kind == TargetEndian_Big
	} else if t.kind == Type_BitSet {
		return is_type_endian_big(bit_set_to_int(t))
	} else if t.kind == Type_Pointer || t.kind == Type_MultiPointer {
		return is_type_endian_big(&basic_types[Basic_uintptr])
	}
	// a type with no endianness is neither little nor big
	return false
}
is_type_endian_little :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		if (t.Basic.flags & BasicFlag_EndianLittle) != 0 {
			return true
		} else if (t.Basic.flags & BasicFlag_EndianBig) != 0 {
			return false
		}
		return build_context.endian_kind == TargetEndian_Little
	} else if t.kind == Type_BitSet {
		return is_type_endian_little(bit_set_to_int(t))
	} else if t.kind == Type_Pointer || t.kind == Type_MultiPointer {
		return is_type_endian_little(&basic_types[Basic_uintptr])
	}
	// a type with no endianness is neither little nor big
	return false
}
is_type_endian_platform :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == nil {return false}
	if t.kind == Type_Basic {
		return(
			(t.Basic.flags & (BasicFlag_EndianLittle | BasicFlag_EndianBig)) ==
			0 \
		)
	} else if t.kind == Type_BitSet {
		return is_type_endian_platform(bit_set_to_int(t))
	} else if t.kind == Type_Pointer || t.kind == Type_MultiPointer {
		return is_type_endian_platform(&basic_types[Basic_uintptr])
	}
	return false
}
types_have_same_internal_endian :: proc(a, b: ^Type) -> bool {
	return is_type_endian_little(a) == is_type_endian_little(b)
}
is_type_endian_specific :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == nil {return false}
	if t.kind == .Type_BitSet {t = bit_set_to_int(t)}
	if t.kind == .Type_Basic {
		#partial switch t.Basic.kind {
		case .Basic_i16le,
		     .Basic_u16le,
		     .Basic_i32le,
		     .Basic_u32le,
		     .Basic_i64le,
		     .Basic_u64le,
		     .Basic_i128le,
		     .Basic_u128le:
			return true
		case .Basic_i16be,
		     .Basic_u16be,
		     .Basic_i32be,
		     .Basic_u32be,
		     .Basic_i64be,
		     .Basic_u64be,
		     .Basic_i128be,
		     .Basic_u128be:
			return true
		case .Basic_f16le,
		     .Basic_f16be,
		     .Basic_f32le,
		     .Basic_f32be,
		     .Basic_f64le,
		     .Basic_f64be:
			return true
		}
	}
	return false
}
is_type_dereferenceable :: proc(t: ^Type) -> bool {
	if is_type_rawptr(t) {return false}
	return is_type_pointer(t) || is_type_soa_pointer(t)
}
is_type_different_to_arch_endianness :: proc(t: ^Type) -> bool {
	// a type with no endianness never needs swapping
	if !is_type_endian_specific(t) {return false}
	#partial switch build_context.endian_kind {
	case .TargetEndian_Little:
		return !is_type_endian_little(t)
	case .TargetEndian_Big:
		return !is_type_endian_big(t)
	}
	return false
}
integer_endian_type_to_platform_type :: proc(t: ^Type) -> ^Type {
	t := core_type(t)
	if t.kind == .Type_BitSet {t = bit_set_to_int(t)}
	if t.kind != .Type_Basic {
		fmt.assertf(false, "%s", strings.to_string(type_to_string(t)))
	}
	#partial switch t.Basic.kind {
	// Endian Specific Types
	case .Basic_i16le:
		return t_i16
	case .Basic_u16le:
		return t_u16
	case .Basic_i32le:
		return t_i32
	case .Basic_u32le:
		return t_u32
	case .Basic_i64le:
		return t_i64
	case .Basic_u64le:
		return t_u64
	case .Basic_i128le:
		return t_i128
	case .Basic_u128le:
		return t_u128
	case .Basic_i16be:
		return t_i16
	case .Basic_u16be:
		return t_u16
	case .Basic_i32be:
		return t_i32
	case .Basic_u32be:
		return t_u32
	case .Basic_i64be:
		return t_i64
	case .Basic_u64be:
		return t_u64
	case .Basic_i128be:
		return t_i128
	case .Basic_u128be:
		return t_u128
	case .Basic_f16le:
		return t_f16
	case .Basic_f16be:
		return t_f16
	case .Basic_f32le:
		return t_f32
	case .Basic_f32be:
		return t_f32
	case .Basic_f64le:
		return t_f64
	case .Basic_f64be:
		return t_f64
	}
	return t
}
is_type_any :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Basic && t.Basic.kind == .Basic_any
}
is_type_typeid :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Basic && t.Basic.kind == .Basic_typeid
}
is_type_untyped_nil :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	// NOTE(bill): checking for `nil` or `---` at once is just to improve the error handling
	return(
		t.kind == .Type_Basic &&
		(t.Basic.kind == .Basic_UntypedNil ||
				t.Basic.kind == .Basic_UntypedUninit) \
	)
}
is_type_untyped_uninit :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == nil {return false}
	// NOTE(bill): checking for `nil` or `---` at once is just to improve the error handling
	return t.kind == .Type_Basic && t.Basic.kind == .Basic_UntypedUninit
}
is_type_empty_union :: proc(t: ^Type) -> bool {
	if t == nil {return false}
	t := base_type(t)
	if t == nil {return false}
	return t.kind == .Type_Union && len(t.Union.variants) == 0
}
is_type_valid_for_keys :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t.kind == .Type_Generic {return true}
	if is_type_untyped(t) {return false}
	return type_size_of(t) > 0 && is_type_comparable(t)
}
is_type_valid_bit_set_elem :: proc(t: ^Type) -> bool {
	if is_type_enum(t) {return true}
	t := core_type(t)
	if t.kind == .Type_Generic {return true}
	return false
}
is_valid_bit_field_backing_type :: proc(type: ^Type) -> bool {
	if type == nil {return false}
	type := base_type(type)
	if is_type_untyped(type) {return false}
	if is_type_integer(type) {return true}
	if type.kind == .Type_Array {return is_type_integer(type.Array.elem)}
	return false
}
bit_set_to_int :: proc(t: ^Type) -> ^Type {
	assert(is_type_bit_set(t))
	bt := base_type(t)
	underlying := bt.BitSet.underlying
	if underlying != nil && is_type_integer(underlying) {return underlying}
	if underlying != nil &&
	   is_valid_bit_field_backing_type(underlying) {return underlying}
	sz := type_size_of(t)
	switch sz {
	case 0:
		return t_u8
	case 1:
		return t_u8
	case 2:
		return t_u16
	case 4:
		return t_u32
	case 8:
		return t_u64
	case 16:
		return t_u128
	}
	panic("Unknown bit_set size")
}
is_type_valid_vector_elem :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind == .Type_Basic {
		if t.Basic.flags & BasicFlag_EndianLittle != 0 {return false}
		if t.Basic.flags & BasicFlag_EndianBig != 0 {return false}
		if is_type_integer(t) {return !is_type_integer_128bit(t)}
		if is_type_float(t) {return true}
		if is_type_boolean(t) {return true}
		if t.Basic.kind == .Basic_rawptr {return true}
	}
	return false
}
is_type_indexable :: proc(t: ^Type) -> bool {
	bt := base_type(t)
	#partial switch bt.kind {
	case .Type_Basic:
		return bt.Basic.kind == .Basic_string || bt.Basic.kind == .Basic_string16
	case .Type_Array,
	     .Type_Slice,
	     .Type_DynamicArray,
	     .Type_FixedCapacityDynamicArray,
	     .Type_Map:
		return true
	case .Type_MultiPointer:
		return true
	case .Type_EnumeratedArray:
		return true
	case .Type_Matrix:
		return true
	}
	return false
}
is_type_sliceable :: proc(t: ^Type) -> bool {
	bt := base_type(t)
	#partial switch bt.kind {
	case .Type_Basic:
		return bt.Basic.kind == .Basic_string || bt.Basic.kind == .Basic_string16
	case .Type_Array,
	     .Type_Slice,
	     .Type_DynamicArray,
	     .Type_FixedCapacityDynamicArray:
		return true
	case .Type_EnumeratedArray:
		return false
	case .Type_Matrix:
		return false
	}
	return false
}
type_get_polymorphic_parent :: proc(t: ^Type, params_: ^^Type) -> ^Entity {
	t := base_type(t)
	if t == nil {return nil}
	parent: ^Type
	if t.kind == .Type_Struct {
		parent = t.Struct.polymorphic_parent
		if params_ != nil {params_^ = t.Struct.polymorphic_params}
	} else if t.kind == .Type_Union {
		parent = t.Union.polymorphic_parent
		if params_ != nil {params_^ = t.Union.polymorphic_params}
	}
	if parent != nil {
		assert(parent.kind == .Type_Named)
		return parent.Named.type_name
	}
	return nil
}
is_type_polymorphic_record :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind ==
	   .Type_Struct {return t.Struct.is_polymorphic} else if t.kind == .Type_Union {return t.Union.is_polymorphic}
	return false
}
polymorphic_record_parent_scope :: proc(t: ^Type) -> ^Scope {
	t := base_type(t)
	if is_type_polymorphic_record(t) {
		if t.kind ==
		   .Type_Struct {return t.Struct.scope.parent} else if t.kind == .Type_Union {return t.Union.scope.parent}
	}
	return nil
}
is_type_polymorphic_record_specialized :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind ==
	   .Type_Struct {return t.Struct.is_poly_specialized} else if t.kind == .Type_Union {return t.Union.is_poly_specialized}
	return false
}
is_type_polymorphic_record_unspecialized :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind ==
	   .Type_Struct {return t.Struct.is_polymorphic && !t.Struct.is_poly_specialized} else if t.kind == .Type_Union {return t.Union.is_polymorphic && !t.Union.is_poly_specialized}
	return false
}
find_polymorphic_record_unspecialized :: proc(t: ^Type) -> ^Type {
	t := t
	for t != nil && base_type(t) != nil {
		if is_type_polymorphic_record_unspecialized(t) {return t}
		#partial switch t.kind {
		case .Type_Pointer:
			t = t.Pointer.elem
		case .Type_MultiPointer:
			t = t.MultiPointer.elem
		case .Type_SoaPointer:
			t = t.SoaPointer.elem
		case .Type_Array:
			t = t.Array.elem
		case .Type_EnumeratedArray:
			t = t.EnumeratedArray.elem
		case .Type_Slice:
			t = t.Slice.elem
		case .Type_DynamicArray:
			t = t.DynamicArray.elem
		case .Type_FixedCapacityDynamicArray:
			t = t.FixedCapacityDynamicArray.elem
		case .Type_SimdVector:
			t = t.SimdVector.elem
		case .Type_Matrix:
			t = t.Matrix.elem
		case .Type_BitSet:
			t = t.BitSet.elem
		case .Type_Map:
			key := find_polymorphic_record_unspecialized(t.Map.key)
			if key != nil {return key}
			t = t.Map.value
		case:
			return nil
		}
	}
	return nil
}
get_record_polymorphic_params :: proc(t: ^Type) -> ^TypeTuple {
	t := base_type(t)
	#partial switch t.kind {
	case .Type_Struct:
		wait_for_record_signal(
			&t.Struct.polymorphic_wait_signal,
			&t.Struct.checking_thread,
		)
		if t.Struct.polymorphic_params !=
		   nil {return &t.Struct.polymorphic_params.Tuple}
	case .Type_Union:
		wait_for_record_signal(
			&t.Union.polymorphic_wait_signal,
			&t.Union.checking_thread,
		)
		if t.Union.polymorphic_params !=
		   nil {return &t.Union.polymorphic_params.Tuple}
	}
	return nil
}
entity_objc_metadata :: proc(e: ^Entity) -> ^TypeNameObjCMetadata {
	assert(e.kind == .Entity_TypeName)
	mutex_lock(&global_type_name_objc_metadata_mutex)
	md := e.TypeName.objc_metadata
	original := e.TypeName.original_type_for_parapoly
	if md == nil &&
	   original != nil &&
	   original.kind == .Type_Named &&
	   original.Named.type_name != nil {
		md = original.Named.type_name.TypeName.objc_metadata
	}
	mutex_unlock(&global_type_name_objc_metadata_mutex)
	return md
}
@(thread_local)
is_type_polymorphic_named_stack: [dynamic]^Type

is_type_polymorphic :: proc(t: ^Type, or_specialized: bool = false) -> bool {
	if t == nil {return false}
	#partial switch t.kind {
	case .Type_Generic:
		return true
	case .Type_Named:
		stack := &is_type_polymorphic_named_stack
		for named in stack^ {if named == t {return false}}
		if stack.allocator.procedure == nil {stack.allocator = heap_allocator()}
		append(stack, t)
		ok := is_type_polymorphic(t.Named.base, or_specialized)
		pop(stack)
		return ok
	case .Type_Pointer:
		return is_type_polymorphic(t.Pointer.elem, or_specialized)
	case .Type_MultiPointer:
		return is_type_polymorphic(t.MultiPointer.elem, or_specialized)
	case .Type_SoaPointer:
		return is_type_polymorphic(t.SoaPointer.elem, or_specialized)
	case .Type_EnumeratedArray:
		if is_type_polymorphic(
			t.EnumeratedArray.index,
			or_specialized,
		) {return true}
		return is_type_polymorphic(t.EnumeratedArray.elem, or_specialized)
	case .Type_Array:
		if t.Array.generic_count != nil {return true}
		return is_type_polymorphic(t.Array.elem, or_specialized)
	case .Type_SimdVector:
		if t.SimdVector.generic_count != nil {return true}
		return is_type_polymorphic(t.SimdVector.elem, or_specialized)
	case .Type_DynamicArray:
		return is_type_polymorphic(t.DynamicArray.elem, or_specialized)
	case .Type_FixedCapacityDynamicArray:
		if t.FixedCapacityDynamicArray.generic_capacity != nil {return true}
		return is_type_polymorphic(
			t.FixedCapacityDynamicArray.elem,
			or_specialized,
		)
	case .Type_Slice:
		return is_type_polymorphic(t.Slice.elem, or_specialized)
	case .Type_Matrix:
		if t.Matrix.generic_row_count != nil {return true}
		if t.Matrix.generic_column_count != nil {return true}
		return is_type_polymorphic(t.Matrix.elem, or_specialized)
	case .Type_Tuple:
		for e in t.Tuple.variables {
			if e.kind == .Entity_Constant {
				if e.Constant.value.kind != .ExactValue_Invalid {return or_specialized}
			} else if is_type_polymorphic(e.type, or_specialized) {return true}
		}
	case .Type_Proc:
		if t.Proc.is_poly_specialized {return or_specialized}
		if t.Proc.is_polymorphic {return true}
		if t.Proc.param_count > 0 &&
		   is_type_polymorphic(t.Proc.params, or_specialized) {return true}
		if t.Proc.result_count > 0 &&
		   is_type_polymorphic(t.Proc.results, or_specialized) {return true}
	case .Type_Enum:
		if t.kind == .Type_Enum {
			if t.Enum.base_type !=
			   nil {return is_type_polymorphic(t.Enum.base_type, or_specialized)}
			return false
		}
	case .Type_Union:
		if t.Union.is_polymorphic {return true}
		if or_specialized && t.Union.is_poly_specialized {return true}
	// for_array(i, t->Union.variants) {
	//     if (is_type_polymorphic(t->Union.variants[i], or_specialized)) {
	//     	return true;
	//     }
	// }
	case .Type_Struct:
		if t.Struct.is_polymorphic {return true}
		if or_specialized && t.Struct.is_poly_specialized {return true}
	case .Type_Map:
		if t.Map.key == nil || t.Map.value == nil {return false}
		if is_type_polymorphic(t.Map.key, or_specialized) {return true}
		if is_type_polymorphic(t.Map.value, or_specialized) {return true}
	case .Type_BitSet:
		if is_type_polymorphic(t.BitSet.elem, or_specialized) {return true}
		if t.BitSet.underlying != nil &&
		   is_type_polymorphic(t.BitSet.underlying, or_specialized) {return true}
	case .Type_BitField:
		return is_type_polymorphic(t.BitField.backing_type, or_specialized)
	}
	return false
}
// e.g. to name a procedure after its specialization
is_type_polymorphic_or_specialized_proc :: proc(t: ^Type) -> bool {
	if t != nil &&
	   t.kind == .Type_Proc &&
	   t.Proc.is_poly_specialized {return true}
	return is_type_polymorphic(t)
}
type_has_nil :: proc(t: ^Type) -> bool {
	t := base_type(t)
	#partial switch t.kind {
	case .Type_Basic:
		#partial switch t.Basic.kind {
		case .Basic_rawptr, .Basic_any:
			return true
		case .Basic_cstring, .Basic_cstring16:
			return true
		case .Basic_typeid:
			return true
		}
		return false
	case .Type_Enum, .Type_BitSet:
		return true
	case .Type_Slice,
	     .Type_Proc,
	     .Type_Pointer,
	     .Type_SoaPointer,
	     .Type_MultiPointer,
	     .Type_DynamicArray,
	     .Type_Map:
		return true
	case .Type_FixedCapacityDynamicArray:
		// it's like a normal array, so no, similar to `#soa[N]T
		return false
	case .Type_Union:
		return t.Union.kind != .UnionType_no_nil
	case .Type_Struct:
		if is_type_soa_struct(t) {
			#partial switch t.Struct.soa_kind {
			case .StructSoa_Fixed:
				return false
			case .StructSoa_Slice:
				return true
			case .StructSoa_Dynamic:
				return true
			case .StructSoa_FixedCapacityDynamic:
				return false
			}
		}
		return false
	}
	return false
}
type_zero_value_string :: proc(t: ^Type) -> cstring {
	t := base_type(t)
	if t == nil {return "{}"}
	#partial switch t.kind {
	case .Type_Basic:
		#partial switch t.Basic.kind {
		case .Basic_string, .Basic_string16, .Basic_UntypedString:
			return "\"\""
		case .Basic_rawptr,
		     .Basic_cstring,
		     .Basic_cstring16,
		     .Basic_any,
		     .Basic_typeid,
		     .Basic_UntypedNil:
			return "nil"
		}
		if t.Basic.flags & BasicFlag_Boolean != 0 {return "false"}
		if t.Basic.flags & (BasicFlag_Numeric | BasicFlag_Rune) != 0 {return "0"}
		return "{}"
	case .Type_Pointer,
	     .Type_MultiPointer,
	     .Type_SoaPointer,
	     .Type_Slice,
	     .Type_DynamicArray,
	     .Type_Map,
	     .Type_Proc:
		return "nil"
	case .Type_Union, .Type_Struct:
		// a union without #no_nil, or a #soa slice or dynamic array
		if type_has_nil(t) {return "nil"}
		return "{}"
	}
	// an enum or bit_set may also be 'nil', but '{}' reads better
	return "{}"
}
is_type_constant_type_for_unions :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == nil {return false}
	#partial switch t.kind {
	case .Type_Basic:
		if t.Basic.kind == .Basic_typeid {return true}
		return t.Basic.flags & BasicFlag_ConstantType != 0
	case .Type_BitSet:
		return true
	case .Type_Proc:
		return true
	case .Type_Array:
		return is_type_constant_type(t.Array.elem)
	case .Type_EnumeratedArray:
		return is_type_constant_type(t.EnumeratedArray.elem)
	case .Type_FixedCapacityDynamicArray:
		return is_type_constant_type_for_unions(t.FixedCapacityDynamicArray.elem)
	case .Type_Struct:
		for field in t.Struct.fields {
			if !is_type_constant_type_for_unions(field.type) {return false}
		}
		return true
	case .Type_Union:
		return is_type_union_constantable(t)
	}
	return false
}
is_type_union_constantable :: proc(type: ^Type) -> bool {
	bt := base_type(type)
	assert(bt.kind == .Type_Union)
	use_cache := sync.atomic_load_explicit(&global_types_are_complete, .Relaxed)
	if use_cache {
		cached := sync.atomic_load_explicit(&bt.Union.constantable, .Relaxed)
		if cached != 0 {return cached == 2}
	}
	res := true
	for v in bt.Union.variants {
		if !is_type_constant_type_for_unions(v) {res = false; break}
	}
	if use_cache {sync.atomic_store_explicit(&bt.Union.constantable, 2 if res else 1, .Relaxed)}
	return res
}
is_type_raw_union_constantable :: proc(type: ^Type) -> bool {
	bt := base_type(type)
	assert(bt.kind == .Type_Struct)
	assert(bt.Struct.is_raw_union)
	for f in bt.Struct.fields {
		if !is_type_constant_type_for_unions(f.type) {return false}
	}
	// return true;
	return false // Disable raw union constants for the time being
}
elem_type_can_be_constant :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t == t_invalid {return false}
	if is_type_any(t) {return false}
	if is_type_raw_union(t) {return is_type_raw_union_constantable(t)}
	if is_type_union(t) {return is_type_union_constantable(t)}
	return true
}
elem_cannot_be_constant :: proc(t: ^Type) -> bool {
	if is_type_any(t) {return true}
	if is_type_union(t) {return !is_type_union_constantable(t)}
	if is_type_raw_union(t) {return !is_type_raw_union_constantable(t)}
	return false
}
target_max_atomic_size :: proc() -> i64 {
	#partial switch build_context.metrics.arch {
	case .TargetArch_amd64:
		if check_target_feature_is_enabled("cx16", nil) {return 16}
		return 8
	case .TargetArch_arm64:
		return 16
	case .TargetArch_wasm32,
	     .TargetArch_wasm64p32,
	     .TargetArch_i386,
	     .TargetArch_arm32,
	     .TargetArch_riscv64:
		return 8
	}
	return build_context.ptr_size
}
is_type_valid_atomic_type :: proc(elem: ^Type) -> bool {
	elem := core_type(elem)
	if is_type_internally_pointer_like(elem) {return true}
	if elem.kind == .Type_BitSet {elem = bit_set_to_int(elem)}
	if elem.kind != .Type_Basic {return false}
	return(
		(elem.Basic.flags & (BasicFlag_Boolean | BasicFlag_OrderedNumeric)) !=
		0 \
	)
}
target_atomics_are_plain :: proc() -> bool {
	return is_arch_wasm() && !check_target_feature_is_enabled("atomics", nil)
}
is_type_lock_free :: proc(t: ^Type) -> bool {
	t := core_type(t)
	if t == t_invalid {return false}
	size := type_size_of(t)
	if target_atomics_are_plain() ||
	   !is_type_valid_atomic_type(t) {return size <= build_context.max_align}
	return(
		size <= target_max_atomic_size() &&
		(size & (size - 1)) == 0 &&
		type_align_of(t) >= size \
	)
}
is_type_comparable :: proc(t: ^Type) -> bool {
	t := base_type(t)
	#partial switch t.kind {
	case .Type_Basic:
		#partial switch t.Basic.kind {
		case .Basic_UntypedNil, .Basic_any:
			return false
		case .Basic_rune:
			return true
		case .Basic_string, .Basic_cstring, .Basic_string16, .Basic_cstring16:
			return true
		case .Basic_typeid:
			return true
		}
		return true
	case .Type_Pointer:
		return true
	case .Type_SoaPointer:
		return true
	case .Type_MultiPointer:
		return true
	case .Type_Enum:
		return is_type_comparable(core_type(t))
	case .Type_EnumeratedArray:
		return is_type_comparable(t.EnumeratedArray.elem)
	case .Type_Array:
		return is_type_comparable(t.Array.elem)
	case .Type_Proc:
		return true
	case .Type_Matrix:
		return is_type_comparable(t.Matrix.elem)
	case .Type_FixedCapacityDynamicArray:
		return false
	case .Type_BitSet:
		return true
	case .Type_Struct:
		// NOTE(bill): Of the #soa arrays, only `#soa[N]T` holds just its elements, as `[N]T` does.
		if t.Struct.soa_kind != .StructSoa_None &&
		   t.Struct.soa_kind != .StructSoa_Fixed {return false}
		// an unspecialized polymorphic record has no values to compare
		if is_type_polymorphic_record_unspecialized(t) {return false}
		if t.Struct.is_raw_union {return is_type_simple_compare(t)}
		wait_for_struct_fields(t)
		for f in t.Struct.fields {if !is_type_comparable(f.type) {return false}}
		return true
	case .Type_Union:
		for v in t.Union.variants {if !is_type_comparable(v) {return false}}
		return true
	case .Type_SimdVector:
		return true
	case .Type_BitField:
		return is_type_comparable(t.BitField.backing_type)
	}
	return false
}
// NOTE(bill): type can be easily compared using memcmp
is_type_simple_compare :: proc(t: ^Type) -> bool {
	t := core_type(t)
	#partial switch t.kind {
	case .Type_Array:
		return is_type_simple_compare(t.Array.elem)
	case .Type_EnumeratedArray:
		return is_type_simple_compare(t.EnumeratedArray.elem)
	case .Type_FixedCapacityDynamicArray:
		return false
	// return is_type_simple_compare(t->FixedCapacityDynamicArray.elem);
	case .Type_Basic:
		if (t.Basic.flags & BasicFlag_SimpleCompare) != 0 {return true}
		if t.Basic.kind == .Basic_typeid {return true}
		return false
	case .Type_Pointer,
	     .Type_MultiPointer,
	     .Type_SoaPointer,
	     .Type_Proc,
	     .Type_BitSet,
	     .Type_BitField:
		return true
	case .Type_Matrix:
		return is_type_simple_compare(t.Matrix.elem)
	case .Type_Struct:
		wait_for_struct_fields(t)
		// NOTE(bill): The columns of an #soa array can have padding between them, so they are compared one at a time.
		if t.Struct.soa_kind != .StructSoa_None {return false}
		if t.Struct.is_simple {return true}
		for f in t.Struct.fields {if !is_type_simple_compare(f.type) {return false}}
		return true
	case .Type_Union:
		for v in t.Union.variants {if !is_type_simple_compare(v) {return false}}
		// make it dumb on purpose
		return len(t.Union.variants) == 1
	case .Type_SimdVector:
		return is_type_simple_compare(t.SimdVector.elem)
	case .Type_Tuple:
		if len(t.Tuple.variables) ==
		   1 {return is_type_simple_compare(t.Tuple.variables[0].type)}
	case .Type_Slice, .Type_DynamicArray, .Type_Map:
		return false
	}
	return false
}
// NOTE(bill): type can be easily compared using memcmp or contains a float
is_type_nearly_simple_compare :: proc(t: ^Type) -> bool {
	t := core_type(t)
	#partial switch t.kind {
	case .Type_Array:
		return is_type_nearly_simple_compare(t.Array.elem)
	case .Type_EnumeratedArray:
		return is_type_nearly_simple_compare(t.EnumeratedArray.elem)
	case .Type_FixedCapacityDynamicArray:
		return false
	// return is_type_nearly_simple_compare(t->FixedCapacityDynamicArray.elem);
	case .Type_Basic:
		if (t.Basic.flags & (BasicFlag_SimpleCompare | BasicFlag_Numeric)) !=
		   0 {return true}
		if t.Basic.kind == .Basic_typeid {return true}
		return false
	case .Type_Pointer,
	     .Type_MultiPointer,
	     .Type_SoaPointer,
	     .Type_Proc,
	     .Type_BitSet,
	     .Type_BitField:
		return true
	case .Type_Matrix:
		return is_type_nearly_simple_compare(t.Matrix.elem)
	case .Type_Struct:
		wait_for_struct_fields(t)
		if t.Struct.is_simple {return true}
		for f in t.Struct.fields {if !is_type_nearly_simple_compare(f.type) {return false}}
		return true
	case .Type_Union:
		for v in t.Union.variants {if !is_type_nearly_simple_compare(v) {return false}}
		// make it dumb on purpose
		return len(t.Union.variants) == 1
	case .Type_SimdVector:
		return is_type_nearly_simple_compare(t.SimdVector.elem)
	case .Type_Tuple:
		if len(t.Tuple.variables) ==
		   1 {return is_type_nearly_simple_compare(t.Tuple.variables[0].type)}
	case .Type_Slice, .Type_DynamicArray, .Type_Map:
		return false
	}
	return false
}
is_type_load_safe :: proc(type: ^Type) -> bool {
	assert(type != nil)
	type := core_type(core_array_type(type))
	#partial switch type.kind {
	case .Type_Basic:
		return(
			(type.Basic.flags &
				(BasicFlag_Boolean | BasicFlag_Numeric | BasicFlag_Rune)) !=
			0 \
		)
	case .Type_BitSet:
		if type.BitSet.underlying !=
		   nil {return is_type_load_safe(type.BitSet.underlying)}
		return true
	case .Type_Pointer,
	     .Type_MultiPointer,
	     .Type_Slice,
	     .Type_DynamicArray,
	     .Type_Proc,
	     .Type_SoaPointer,
	     .Type_FixedCapacityDynamicArray:
		return false
	case .Type_Enum,
	     .Type_EnumeratedArray,
	     .Type_Array,
	     .Type_SimdVector,
	     .Type_Matrix:
		panic("should never be hit")
	case .Type_Struct:
		for f in type.Struct.fields {if !is_type_load_safe(f.type) {return false}}
		return type_size_of(type) > 0
	case .Type_Union:
		for v in type.Union.variants {if !is_type_load_safe(v) {return false}}
		return type_size_of(type) > 0
	}
	return false
}
lookup_subtype_polymorphic_field :: proc(dst, src: ^Type) -> string {
	prev_src := src
	// Type *prev_dst = dst;
	src := base_type(type_deref(src))
	// dst = base_type(type_deref(dst));
	src_is_ptr := src != prev_src
	// bool dst_is_ptr = dst != prev_dst;
	assert(is_type_struct(src) || is_type_union(src))
	if src.kind == .Type_Struct {wait_for_struct_fields(src)}
	for f in src.Struct.fields {
		if f.kind == .Entity_Variable && (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) != 0 {
			if are_types_identical(dst, f.type) {return f.token.string}
			if src_is_ptr && is_type_pointer(dst) {
				if are_types_identical(type_deref(dst), f.type) {return f.token.string}
			}
			if (sync.atomic_load(&f.flags) & EntityFlag_Using) != 0 &&
			   is_type_struct(type_deref(f.type)) {
				name := lookup_subtype_polymorphic_field(dst, f.type)
				if len(name) > 0 {return name}
			}
		}
	}
	return ""
}
lookup_subtype_polymorphic_selection :: proc(
	dst, src: ^Type,
	sel: ^Selection,
) -> bool {
	prev_src := src
	// Type *prev_dst = dst;
	src := base_type(type_deref(src))
	// dst = base_type(type_deref(dst));
	src_is_ptr := src != prev_src
	// bool dst_is_ptr = dst != prev_dst;
	assert(is_type_struct(src) || is_type_union(src))
	if src.kind == .Type_Struct {wait_for_struct_fields(src)}
	for f, i in src.Struct.fields {
		if f.kind == .Entity_Variable && (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) != 0 {
			if are_types_identical(dst, f.type) {
				append(&sel.index, i32(i))
				sel.entity = f
				return true
			}
			if src_is_ptr && is_type_pointer(dst) {
				if are_types_identical(type_deref(dst), f.type) {
					append(&sel.index, i32(i))
					sel.indirect = true
					sel.entity = f
					return true
				}
			}
			if (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) != 0 &&
			   is_type_struct(type_deref(f.type)) {
				name := lookup_subtype_polymorphic_field(dst, f.type)
				if len(name) > 0 {
					append(&sel.index, i32(i))
					return lookup_subtype_polymorphic_selection(dst, f.type, sel)
				}
			}
		}
	}
	return false
}
are_types_identical :: proc(x, y: ^Type) -> bool {
	return are_types_identical_internal(x, y, false)
}
are_types_identical_unique_tuples :: proc(x, y: ^Type) -> bool {
	return are_types_identical_internal(x, y, true)
}
are_proc_properties_identical :: proc(x, y: ^Type) -> bool {
	return(
		x.Proc.calling_convention == y.Proc.calling_convention &&
		x.Proc.c_vararg == y.Proc.c_vararg &&
		x.Proc.variadic == y.Proc.variadic &&
		x.Proc.diverging == y.Proc.diverging &&
		x.Proc.optional_ok == y.Proc.optional_ok \
	)
}
are_types_identical_internal :: proc(
	x, y: ^Type,
	check_tuple_names: bool,
) -> bool {
	x, y := x, y
	if x == y {return true}
	if (x == nil) | (y == nil) {return false}

	// if (x->canonical_hash && y->canonical_hash && x->canonical_hash != y->canonical_hash) {
	// 	return false;
	// }

	if x.kind == .Type_Named {
		e := x.Named.type_name
		if e.TypeName.is_type_alias {x = x.Named.base}
	}
	if y.kind == .Type_Named {
		e := y.Named.type_name
		if e.TypeName.is_type_alias {y = y.Named.base}
	}
	if x == nil || y == nil || x.kind != y.kind {return false}

	#partial switch x.kind {
	case .Type_Generic:
		return are_types_identical_internal(
			x.Generic.specialized,
			y.Generic.specialized,
			check_tuple_names,
		)
	case .Type_Basic:
		return x.Basic.kind == y.Basic.kind
	case .Type_EnumeratedArray:
		return(
			x.EnumeratedArray.count == y.EnumeratedArray.count &&
			x.EnumeratedArray.is_sparse == y.EnumeratedArray.is_sparse &&
			are_types_identical_internal(
				x.EnumeratedArray.index,
				y.EnumeratedArray.index,
				check_tuple_names,
			) &&
			are_types_identical_internal(
				x.EnumeratedArray.elem,
				y.EnumeratedArray.elem,
				check_tuple_names,
			) \
		)
	case .Type_Array:
		return(
			x.Array.count == y.Array.count &&
			are_types_identical_internal(
				x.Array.elem,
				y.Array.elem,
				check_tuple_names,
			) \
		)
	case .Type_Matrix:
		return(
			x.Matrix.row_count == y.Matrix.row_count &&
			x.Matrix.column_count == y.Matrix.column_count &&
			x.Matrix.is_row_major == y.Matrix.is_row_major &&
			are_types_identical_internal(
				x.Matrix.elem,
				y.Matrix.elem,
				check_tuple_names,
			) \
		)
	case .Type_DynamicArray:
		return are_types_identical_internal(
			x.DynamicArray.elem,
			y.DynamicArray.elem,
			check_tuple_names,
		)
	case .Type_FixedCapacityDynamicArray:
		return(
			x.FixedCapacityDynamicArray.capacity ==
				y.FixedCapacityDynamicArray.capacity &&
			are_types_identical_internal(
				x.FixedCapacityDynamicArray.elem,
				y.FixedCapacityDynamicArray.elem,
				check_tuple_names,
			) \
		)
	case .Type_Slice:
		return are_types_identical_internal(
			x.Slice.elem,
			y.Slice.elem,
			check_tuple_names,
		)
	case .Type_BitSet:
		if are_types_identical_internal(
			   x.BitSet.elem,
			   y.BitSet.elem,
			   check_tuple_names,
		   ) &&
		   are_types_identical_internal(
			   x.BitSet.underlying,
			   y.BitSet.underlying,
			   check_tuple_names,
		   ) {
			if is_type_enum(x.BitSet.elem) {return true}
			return(
				x.BitSet.lower == y.BitSet.lower &&
				x.BitSet.upper == y.BitSet.upper \
			)
		}
		return false
	case .Type_Enum:
		if x == y {return true}
		if len(x.Enum.fields) != len(y.Enum.fields) {return false}
		if !are_types_identical_internal(
			x.Enum.base_type,
			y.Enum.base_type,
			check_tuple_names,
		) {return false}
		if x.Enum.min_value_index != y.Enum.min_value_index {return false}
		if x.Enum.max_value_index != y.Enum.max_value_index {return false}
		for i in 0 ..< len(x.Enum.fields) {
			a := x.Enum.fields[i]
			b := y.Enum.fields[i]
			if a.token.string != b.token.string {return false}
			assert(a.kind == b.kind)
			assert(a.kind == .Entity_Constant)
			same := compare_exact_values(
				.Token_CmpEq,
				a.Constant.value,
				b.Constant.value,
			)
			if !same {return false}
		}
		return true
	case .Type_Union:
		if len(x.Union.variants) == len(y.Union.variants) &&
		   x.Union.kind == y.Union.kind {
			if x.Union.custom_align != y.Union.custom_align {
				if type_align_of(x) != type_align_of(y) {return false}
			}
			// NOTE(bill): zeroth variant is nullptr
			for i in 0 ..< len(x.Union.variants) {
				if !are_types_identical_internal(
					x.Union.variants[i],
					y.Union.variants[i],
					check_tuple_names,
				) {return false}
			}
			return true
		}
	case .Type_Struct:
		if x.Struct.is_raw_union == y.Struct.is_raw_union &&
		   len(x.Struct.fields) == len(y.Struct.fields) &&
		   x.Struct.is_packed == y.Struct.is_packed &&
		   x.Struct.is_all_or_none == y.Struct.is_all_or_none &&
		   x.Struct.soa_kind == y.Struct.soa_kind &&
		   x.Struct.soa_count == y.Struct.soa_count &&
		   are_types_identical_internal(
			   x.Struct.soa_elem,
			   y.Struct.soa_elem,
			   check_tuple_names,
		   ) {
			if x.Struct.custom_align != y.Struct.custom_align {
				if type_align_of(x) != type_align_of(y) {return false}
			}
			for i in 0 ..< len(x.Struct.fields) {
				xf := x.Struct.fields[i]
				yf := y.Struct.fields[i]
				if xf.kind != yf.kind {return false}
				if !are_types_identical_internal(
					xf.type,
					yf.type,
					check_tuple_names,
				) {return false}
				if xf.token.string != yf.token.string {return false}
				if x.Struct.tags[i] != y.Struct.tags[i] {return false}
				xf_flags := sync.atomic_load(&xf.flags) & (EntityFlags_IsSubtype | EntityFlag_SoaSplit)
				yf_flags := sync.atomic_load(&yf.flags) & (EntityFlags_IsSubtype | EntityFlag_SoaSplit)
				if xf_flags != yf_flags {return false}
			}
			// TODO(bill): Which is the correct logic here?
			// return are_types_identical(x->Struct.polymorphic_params, y->Struct.polymorphic_params);
			return true
		}
	case .Type_Pointer:
		return are_types_identical_internal(
			x.Pointer.elem,
			y.Pointer.elem,
			check_tuple_names,
		)
	case .Type_MultiPointer:
		return are_types_identical_internal(
			x.MultiPointer.elem,
			y.MultiPointer.elem,
			check_tuple_names,
		)
	case .Type_SoaPointer:
		return are_types_identical_internal(
			x.SoaPointer.elem,
			y.SoaPointer.elem,
			check_tuple_names,
		)
	case .Type_Named:
		return x.Named.type_name == y.Named.type_name
	case .Type_Tuple:
		if len(x.Tuple.variables) == len(y.Tuple.variables) &&
		   x.Tuple.is_packed == y.Tuple.is_packed {
			for i in 0 ..< len(x.Tuple.variables) {
				xe := x.Tuple.variables[i]
				ye := y.Tuple.variables[i]
				if xe.kind != ye.kind ||
				   !are_types_identical_internal(
						   xe.type,
						   ye.type,
						   check_tuple_names,
					   ) {return false}
				if check_tuple_names {
					if xe.token.string != ye.token.string {return false}
				}
				if xe.kind == .Entity_Constant &&
				   !compare_exact_values(
						   .Token_CmpEq,
						   xe.Constant.value,
						   ye.Constant.value,
					   ) {
					// NOTE(bill): This is needed for polymorphic procedures
					return false
				}
			}
			return true
		}
	case .Type_Proc:
		return(
			are_proc_properties_identical(x, y) &&
			are_types_identical_internal(
				x.Proc.params,
				y.Proc.params,
				check_tuple_names,
			) &&
			are_types_identical_internal(
				x.Proc.results,
				y.Proc.results,
				check_tuple_names,
			) \
		)
	case .Type_Map:
		return(
			are_types_identical_internal(x.Map.key, y.Map.key, check_tuple_names) &&
			are_types_identical_internal(
				x.Map.value,
				y.Map.value,
				check_tuple_names,
			) \
		)
	case .Type_SimdVector:
		if x.SimdVector.count == y.SimdVector.count {
			return are_types_identical_internal(
				x.SimdVector.elem,
				y.SimdVector.elem,
				check_tuple_names,
			)
		}
	case .Type_BitField:
		if are_types_identical_internal(
			   x.BitField.backing_type,
			   y.BitField.backing_type,
			   check_tuple_names,
		   ) &&
		   len(x.BitField.fields) == len(y.BitField.fields) {
			for i in 0 ..< len(x.BitField.fields) {
				a := x.BitField.fields[i]
				b := y.BitField.fields[i]
				if !are_types_identical_internal(
					a.type,
					b.type,
					check_tuple_names,
				) {return false}
				if a.token.string != b.token.string {return false}
				if x.BitField.bit_sizes[i] != y.BitField.bit_sizes[i] {return false}
				if x.BitField.bit_offsets[i] !=
				   y.BitField.bit_offsets[i] {return false}
				a_tag: string
				b_tag: string
				if x.BitField.tags != nil {a_tag = x.BitField.tags[i]}
				if y.BitField.tags != nil {b_tag = y.BitField.tags[i]}
				if a_tag != b_tag {return false}
			}
			return true
		}
	}
	return false
}
default_type :: proc(type: ^Type) -> ^Type {
	if type == nil {return t_invalid}
	if type.kind == .Type_Basic {
		#partial switch type.Basic.kind {
		case .Basic_UntypedBool:
			return t_bool
		case .Basic_UntypedInteger:
			return t_int
		case .Basic_UntypedFloat:
			return t_f64
		case .Basic_UntypedComplex:
			return t_complex128
		case .Basic_UntypedQuaternion:
			return t_quaternion256
		case .Basic_UntypedString:
			return t_string
		case .Basic_UntypedRune:
			return t_rune
		}
	} else if type.kind == .Type_Generic {
		if type.Generic.specialized !=
		   nil {return default_type(type.Generic.specialized)}
	}
	return type
}
c_vararg_promote_type :: proc(type: ^Type) -> ^Type {
	assert(type != nil)
	core := core_type(type)
	assert(core.kind != .Type_BitSet)
	if core.kind == .Type_Basic {
		#partial switch core.Basic.kind {
		case .Basic_f16, .Basic_f32, .Basic_UntypedFloat:
			return t_f64
		case .Basic_f16le, .Basic_f32le:
			return t_f64le
		case .Basic_f16be, .Basic_f32be:
			return t_f64be
		case .Basic_UntypedBool,
		     .Basic_bool,
		     .Basic_b8,
		     .Basic_b16,
		     .Basic_i8,
		     .Basic_i16,
		     .Basic_u8,
		     .Basic_u16:
			return t_i32
		case .Basic_i16le, .Basic_u16le:
			return t_i32le
		case .Basic_i16be, .Basic_u16be:
			return t_i32be
		}
	}
	return type
}
union_variant_index_types_equal :: proc(v, vt: ^Type) -> bool {
	if are_types_identical(v, vt) {return true}
	if is_type_proc(v) &&
	   is_type_proc(vt) {return are_types_identical(base_type(v), base_type(vt))}
	return false
}
union_variant_index_checked :: proc(u, v: ^Type) -> i64 {
	u := base_type(u)
	assert(u.kind == .Type_Union)
	wait_for_record_signal(
		&u.Union.variants_wait_signal,
		&u.Union.checking_thread,
	)
	for i in 0 ..< len(u.Union.variants) {
		vt := u.Union.variants[i]
		if union_variant_index_types_equal(v, vt) {
			if u.Union.kind ==
			   .UnionType_no_nil {return i64(i + 0)} else {return i64(i + 1)}
		}
	}
	fmt.panicf(
		"unfound variant -> %s %s",
		strings.to_string(type_to_string(u)),
		strings.to_string(type_to_string(v)),
	)
}
union_is_variant_of :: proc(u, v: ^Type) -> bool {
	u := base_type(u)
	assert(u.kind == .Type_Union)
	wait_for_record_signal(
		&u.Union.variants_wait_signal,
		&u.Union.checking_thread,
	)
	for i in 0 ..< len(u.Union.variants) {
		vt := u.Union.variants[i]
		if union_variant_index_types_equal(v, vt) {return true}
	}
	return false
}
type_info_table_home_index :: proc(hash: u64, table_len: int) -> int {
	assert(0 < table_len && u64(table_len) <= 0xffffffff)
	if build_context.ptr_size == 8 {
		product := u128(hash << 1) * u128(table_len)
		hi := u64(product >> 64)
		return int(hi)
	}
	return int((((hash << 1) >> 32) * u64(table_len)) >> 32)
}
// NOTE(bill): deprecated `case Type_Info_X:` and `.(Type_Info_X)` on `runtime.Type_Info.variant`, which now holds `^Type_Info_X`
type_info_variant_shim_type :: proc(u, t: ^Type) -> ^Type {
	if t_type_info_variant == nil {return nil}
	if u == nil || t == nil {return nil}
	if base_type(u) != t_type_info_variant {return nil}
	if union_is_variant_of(t_type_info_variant, t) {return nil}
	for vt in t_type_info_variant.Union.variants {
		if are_types_identical(type_deref(vt), t) {return vt}
	}
	return nil
}
union_tag_size :: proc(u: ^Type) -> i64 {
	u := base_type(u)
	assert(u.kind == Type_Union)
	wait_for_union_variants(u)
	if sync.atomic_load(&u.Union.tag_size) > 0 {return i64(sync.atomic_load(&u.Union.tag_size))}
	n := u64(len(u.Union.variants))
	if n == 0 {return 0}
	max_align: i64 = 1
	if len(u.Union.variants) < 1 << 8 {
		max_align = 1
	} else if len(u.Union.variants) < 1 << 16 {
		max_align = 2
	} else if n < 1 << 32 {
		max_align = 4
	} else {
		compiler_error("how many variants do you have?! %d", len(u.Union.variants))
	}
	if u.Union.custom_align > 0 {
		max_align = max(max_align, u.Union.custom_align)
	} else {
		for i in 0 ..< len(u.Union.variants) {
			variant_type := u.Union.variants[i]
			align := type_align_of(variant_type)
			if max_align < align {max_align = align}
		}
	}
	sync.atomic_store(&u.Union.tag_size, i16(min(max_align, build_context.max_align, 8)))
	return i64(sync.atomic_load(&u.Union.tag_size))
}
union_tag_type :: proc(u: ^Type) -> ^Type {
	s := union_tag_size(u)
	switch s {
	case 0:
		return t_u8
	case 1:
		return t_u8
	case 2:
		return t_u16
	case 4:
		return t_u32
	case 8:
		return t_u64
	}
	panic("Invalid union_tag_size")
}
type_conversion_is_variant :: proc(dst, src: ^Type) -> bool {
	dst := base_type(core_broadcastable_elem_type(dst))
	if dst == nil {return false}
	#partial switch dst.kind {
	case Type_Union:
		if union_is_variant_of(dst, src) {return true}
		if len(dst.Union.variants) == 1 {
			return type_conversion_is_variant(dst.Union.variants[0], src)
		}
		return false
	}
	return false
}
matched_target_features :: proc(t: ^TypeProc) -> i32 {
	if len(t.require_target_feature) == 0 {return 0}
	matches: i32 = 0
	it := t.require_target_feature
	for str in strings.split_iterator(&it, ",") {
		if check_target_feature_is_valid_for_target_arch(str, nil) {
			matches += 1
		}
	}
	return matches
}
are_proc_types_overload_safe :: proc(x, y: ^Type) -> ProcTypeOverloadKind {
	if x == nil && y == nil {return ProcOverload_NotProcedure}
	if x == nil && y != nil {return ProcOverload_NotProcedure}
	if x != nil && y == nil {return ProcOverload_NotProcedure}
	if !is_type_proc(x) {return ProcOverload_NotProcedure}
	if !is_type_proc(y) {return ProcOverload_NotProcedure}
	px := base_type(x).Proc
	py := base_type(y).Proc

	// if (px.calling_convention != py.calling_convention) {
	// return ProcOverload_CallingConvention;
	// }

	// if (px.is_polymorphic != py.is_polymorphic) {
	// return ProcOverload_Polymorphic;
	// }
	if px.param_count != py.param_count {return ProcOverload_ParamCount}
	constant_differs := false
	for i in 0 ..< px.param_count {
		ex := px.params.Tuple.variables[i]
		ey := py.params.Tuple.variables[i]
		// `$T: typeid` and `x: $T` share the type `$T` but take a type and a value
		if (ex.kind == Entity_TypeName) !=
		   (ey.kind == Entity_TypeName) {return ProcOverload_ParamTypes}
		if !are_types_identical(ex.type, ey.type) {return ProcOverload_ParamTypes}
		if (ex.kind == Entity_Constant) !=
		   (ey.kind == Entity_Constant) {constant_differs = true}
	}
	// IMPORTANT TODO(bill): Determine the rules for overloading procedures with variadic parameters
	if px.variadic != py.variadic {return ProcOverload_ParamVariadic}
	if constant_differs {return ProcOverload_ParamConstant}
	if px.is_polymorphic != py.is_polymorphic {return ProcOverload_Polymorphic}
	if px.result_count != py.result_count {return ProcOverload_ResultCount}
	for i in 0 ..< px.result_count {
		ex := px.results.Tuple.variables[i]
		ey := py.results.Tuple.variables[i]
		if !are_types_identical(ex.type, ey.type) {return ProcOverload_ResultTypes}
	}
	if matched_target_features(&px) !=
	   matched_target_features(&py) {return ProcOverload_TargetFeatures}
	return ProcOverload_Identical
}
lookup_field :: proc(
	type_: ^Type,
	field_name: InternedString,
	is_type: bool,
	allow_blank_ident: bool = false,
) -> Selection {
	return lookup_field_with_selection(
		type_,
		field_name,
		is_type,
		empty_selection,
		allow_blank_ident,
	)
}
lookup_field_from_index :: proc(type: ^Type, index: i64) -> Selection {
	assert(is_type_struct(type) || is_type_union(type) || is_type_tuple(type))
	type := base_type(type)
	a := permanent_allocator()
	max_count: int = 0
	#partial switch type.kind {
	case Type_Struct:
		wait_for_record_signal(
			&type.Struct.fields_wait_signal,
			&type.Struct.checking_thread,
		)
		max_count = len(type.Struct.fields)
	case Type_Tuple:
		max_count = len(type.Tuple.variables)
	}
	if index >= i64(max_count) {return empty_selection}
	#partial switch type.kind {
	case Type_Struct:
		wait_for_record_signal(
			&type.Struct.fields_wait_signal,
			&type.Struct.checking_thread,
		)
		for i in 0 ..< max_count {
			f := type.Struct.fields[i]
			if f.kind == Entity_Variable {
				if i64(f.Variable.field_index) == index {
					sel_array := make([dynamic]i32, 1, a)
					sel_array[0] = i32(i)
					return make_selection(f, sel_array, false)
				}
			}
		}
	case Type_Tuple:
		for i in 0 ..< max_count {
			f := type.Tuple.variables[i]
			if i64(i) == index {
				sel_array := make([dynamic]i32, 1, a)
				sel_array[0] = i32(i)
				return make_selection(f, sel_array, false)
			}
		}
	}
	panic("Illegal index")
}
lookup_field_with_selection :: proc(
	type_: ^Type,
	field_name: InternedString,
	is_type: bool,
	sel: Selection,
	allow_blank_ident: bool = false,
) -> Selection {
	assert(type_ != nil)
	sel := sel

	if !allow_blank_ident && interned_string_is_blank(field_name) {
		return empty_selection
	}

	type := type_deref(type_)
	is_ptr := type != type_
	sel.indirect = sel.indirect || is_ptr

	original_type := type

	type = base_type(type)

	if is_type {
		if has_type_got_objc_class_attribute(original_type) &&
		   original_type.kind == Type_Named {
			e := original_type.Named.type_name
			assert(e.kind == Entity_TypeName)
			if md := entity_objc_metadata(e); md != nil {
				mutex_lock(md.mutex)
				defer mutex_unlock(md.mutex)
				for &entry in md.type_entries {
					assert(
						entry.entity.kind == Entity_Procedure ||
						entry.entity.kind == Entity_ProcGroup,
					)
					if entry.interned == field_name {
						sel.entity = entry.entity
						sel.pseudo_field = true
						return sel
					}
				}
			}
			if type.kind == Type_Struct {
				// wait_signal_until_available(&type->Struct.fields_wait_signal);
				field_count := len(type.Struct.fields)
				if field_count != 0 {
					for i in 0 ..< len(type.Struct.fields) {
						f := type.Struct.fields[i]
						if (sync.atomic_load(&f.flags) & EntityFlag_Using) != 0 {
							sel = lookup_field_with_selection(
								f.type,
								field_name,
								is_type,
								sel,
								allow_blank_ident,
							)
							if sel.entity != nil {
								return sel
							}
						}
					}
				}
			}
		}

		if is_type_enum(type) {
			// NOTE(bill): These may not have been added yet, so check in case
			for i in 0 ..< len(type.Enum.fields) {
				f := type.Enum.fields[i]
				assert(f.kind == Entity_Constant)
				str := entity_interned_name(f)

				if field_name == str {
					sel.entity = f
					// selection_add_index(&sel, i);
					return sel
				}
			}
		}

		if type.kind == Type_Struct {
			// wait_signal_until_available(&type->Struct.fields_wait_signal);
			s := type.Struct.scope
			if s != nil {
				found := scope_lookup_current(s, field_name)
				if found != nil && found.kind != Entity_Variable {
					sel.entity = found
					return sel
				}
			}
		} else if type.kind == Type_Union {
			s := type.Union.scope
			if s != nil {
				found := scope_lookup_current(s, field_name)
				if found != nil && found.kind != Entity_Variable {
					sel.entity = found
					return sel
				}
			}
		} else if type.kind == Type_BitSet {
			return lookup_field_with_selection(
				type.BitSet.elem,
				field_name,
				true,
				sel,
				allow_blank_ident,
			)
		} else if type.kind == Type_BitField {
			for i in 0 ..< len(type.BitField.fields) {
				f := type.BitField.fields[i]
				if f.kind != Entity_Variable ||
				   (sync.atomic_load(&f.flags) & EntityFlag_Field) == 0 {
					continue
				}
				str := entity_interned_name(f)
				if field_name == str {
					selection_add_index(&sel, i) // HACK(bill): Leaky memory
					sel.entity = f
					sel.is_bit_field = true
					return sel
				}
			}
		}

		if type.kind == Type_Generic && type.Generic.specialized != nil {
			specialized := type.Generic.specialized
			return lookup_field_with_selection(
				specialized,
				field_name,
				is_type,
				sel,
				allow_blank_ident,
			)
		}

	} else if type.kind == Type_Union {

	} else if type.kind == Type_Struct {
		if has_type_got_objc_class_attribute(original_type) &&
		   original_type.kind == Type_Named {
			e := original_type.Named.type_name
			assert(e.kind == Entity_TypeName)
			if md := entity_objc_metadata(e); md != nil {
				mutex_lock(md.mutex)
				defer mutex_unlock(md.mutex)
				for &entry in md.value_entries {
					assert(
						entry.entity.kind == Entity_Procedure ||
						entry.entity.kind == Entity_ProcGroup,
					)
					if entry.interned == field_name {
						sel.entity = entry.entity
						sel.pseudo_field = true
						return sel
					}
				}
			}

			objc_ivar_type := e.TypeName.objc_ivar
			if objc_ivar_type != nil {
				sel = lookup_field_with_selection(
					objc_ivar_type,
					field_name,
					false,
					sel,
					allow_blank_ident,
				)
				if sel.entity != nil {
					sel.pseudo_field = true
					return sel
				}
			}
		}

		if is_type_polymorphic(type) {
			// NOTE(bill): A polymorphic struct has no fields, this only hits in the case of an error
			return sel
		}
		wait_for_record_signal(
			&type.Struct.fields_wait_signal,
			&type.Struct.checking_thread,
		)
		field_count := len(type.Struct.fields)
		if field_count != 0 {
			for i in 0 ..< len(type.Struct.fields) {
				f := type.Struct.fields[i]
				if f.kind != Entity_Variable ||
				   (sync.atomic_load(&f.flags) & EntityFlag_Field) == 0 {
					continue
				}
				str := entity_interned_name(f)
				if field_name == str {
					selection_add_index(&sel, i) // HACK(bill): Leaky memory
					sel.entity = f
					return sel
				}

				if (sync.atomic_load(&f.flags) & EntityFlag_Using) != 0 {
					prev_count := len(sel.index)
					prev_indirect := sel.indirect
					selection_add_index(&sel, i) // HACK(bill): Leaky memory

					sel = lookup_field_with_selection(
						f.type,
						field_name,
						is_type,
						sel,
						allow_blank_ident,
					)

					if sel.entity != nil {
						if is_type_pointer(f.type) {
							sel.indirect = true
						}
						return sel
					}
					(^mem.Raw_Dynamic_Array)(&sel.index).len = prev_count
					sel.indirect = prev_indirect
				}
			}
		}

		is_soa := type.Struct.soa_kind != StructSoa_None
		is_soa_of_array := is_soa && is_type_array(type.Struct.soa_elem)

		if is_soa_of_array {
			if sel.entity == nil {
				return sel
			}

			mapped_field_name: InternedString
			n := string_interner_load(field_name)
			if n == "r" {
				mapped_field_name = string_interner_insert("x")
			} else if n == "g" {
				mapped_field_name = string_interner_insert("y")
			} else if n == "b" {
				mapped_field_name = string_interner_insert("z")
			} else if n == "a" {
				mapped_field_name = string_interner_insert("w")
			}
			return lookup_field_with_selection(
				type,
				mapped_field_name,
				is_type,
				sel,
				allow_blank_ident,
			)
		}
	} else if type.kind == Type_BitField {
		for i in 0 ..< len(type.BitField.fields) {
			f := type.BitField.fields[i]
			if f.kind != Entity_Variable ||
			   (sync.atomic_load(&f.flags) & EntityFlag_Field) == 0 {
				continue
			}
			str := entity_interned_name(f)
			if field_name == str {
				selection_add_index(&sel, i) // HACK(bill): Leaky memory
				sel.entity = f
				sel.is_bit_field = true
				return sel
			}
		}
	} else if type.kind == Type_Basic {
		#partial switch type.Basic.kind {
		case Basic_any:
			when true {
				data_str := "data"
				id_str := "id"
				@(static) entity__any_data: ^Entity
				@(static) entity__any_id: ^Entity
				if entity__any_data == nil {
					entity__any_data = alloc_entity_field(
						nil,
						make_token_ident(data_str),
						t_rawptr,
						false,
						0,
					)
					entity__any_id = alloc_entity_field(
						nil,
						make_token_ident(id_str),
						t_typeid,
						false,
						1,
					)
				}

				n := string_interner_load(field_name)
				if n == data_str {
					selection_add_index(&sel, 0)
					sel.entity = entity__any_data
					return sel
				} else if n == id_str {
					selection_add_index(&sel, 1)
					sel.entity = entity__any_id
					return sel
				}
			}

		case Basic_quaternion64:
			// @QuaternionLayout
			w :: "w"
			x :: "x"
			y :: "y"
			z :: "z"
			@(static) entity__w: ^Entity
			@(static) entity__x: ^Entity
			@(static) entity__y: ^Entity
			@(static) entity__z: ^Entity

			xyz :: "xyz"
			@(static) entity__xyz: ^Entity
			if entity__w == nil {
				entity__w = alloc_entity_field(
					nil,
					make_token_ident(w),
					t_f16,
					false,
					3,
				)
				entity__x = alloc_entity_field(
					nil,
					make_token_ident(x),
					t_f16,
					false,
					0,
				)
				entity__y = alloc_entity_field(
					nil,
					make_token_ident(y),
					t_f16,
					false,
					1,
				)
				entity__z = alloc_entity_field(
					nil,
					make_token_ident(z),
					t_f16,
					false,
					2,
				)
				entity__xyz = alloc_entity_field(
					nil,
					make_token_ident(xyz),
					alloc_type_array(t_f16, 3),
					false,
					-1,
				)
			}

			n := string_interner_load(field_name)
			if n == w {
				selection_add_index(&sel, 3)
				sel.entity = entity__w
				return sel
			} else if n == x {
				selection_add_index(&sel, 0)
				sel.entity = entity__x
				return sel
			} else if n == y {
				selection_add_index(&sel, 1)
				sel.entity = entity__y
				return sel
			} else if n == z {
				selection_add_index(&sel, 2)
				sel.entity = entity__z
				return sel
			} else if n == xyz {
				selection_add_index(&sel, -1)
				sel.entity = entity__xyz
				return sel
			}

		case Basic_quaternion128:
			// @QuaternionLayout
			w :: "w"
			x :: "x"
			y :: "y"
			z :: "z"
			@(static) entity__w: ^Entity
			@(static) entity__x: ^Entity
			@(static) entity__y: ^Entity
			@(static) entity__z: ^Entity

			xyz :: "xyz"
			@(static) entity__xyz: ^Entity
			if entity__w == nil {
				entity__w = alloc_entity_field(
					nil,
					make_token_ident(w),
					t_f32,
					false,
					3,
				)
				entity__x = alloc_entity_field(
					nil,
					make_token_ident(x),
					t_f32,
					false,
					0,
				)
				entity__y = alloc_entity_field(
					nil,
					make_token_ident(y),
					t_f32,
					false,
					1,
				)
				entity__z = alloc_entity_field(
					nil,
					make_token_ident(z),
					t_f32,
					false,
					2,
				)
				entity__xyz = alloc_entity_field(
					nil,
					make_token_ident(xyz),
					alloc_type_array(t_f32, 3),
					false,
					-1,
				)
			}

			n := string_interner_load(field_name)
			if n == w {
				selection_add_index(&sel, 3)
				sel.entity = entity__w
				return sel
			} else if n == x {
				selection_add_index(&sel, 0)
				sel.entity = entity__x
				return sel
			} else if n == y {
				selection_add_index(&sel, 1)
				sel.entity = entity__y
				return sel
			} else if n == z {
				selection_add_index(&sel, 2)
				sel.entity = entity__z
				return sel
			} else if n == xyz {
				selection_add_index(&sel, -1)
				sel.entity = entity__xyz
				return sel
			}

		case Basic_quaternion256:
			// @QuaternionLayout
			w :: "w"
			x :: "x"
			y :: "y"
			z :: "z"
			@(static) entity__w: ^Entity
			@(static) entity__x: ^Entity
			@(static) entity__y: ^Entity
			@(static) entity__z: ^Entity

			xyz :: "xyz"
			@(static) entity__xyz: ^Entity
			if entity__w == nil {
				entity__w = alloc_entity_field(
					nil,
					make_token_ident(w),
					t_f64,
					false,
					3,
				)
				entity__x = alloc_entity_field(
					nil,
					make_token_ident(x),
					t_f64,
					false,
					0,
				)
				entity__y = alloc_entity_field(
					nil,
					make_token_ident(y),
					t_f64,
					false,
					1,
				)
				entity__z = alloc_entity_field(
					nil,
					make_token_ident(z),
					t_f64,
					false,
					2,
				)
				entity__xyz = alloc_entity_field(
					nil,
					make_token_ident(xyz),
					alloc_type_array(t_f64, 3),
					false,
					-1,
				)
			}

			n := string_interner_load(field_name)
			if n == w {
				selection_add_index(&sel, 3)
				sel.entity = entity__w
				return sel
			} else if n == x {
				selection_add_index(&sel, 0)
				sel.entity = entity__x
				return sel
			} else if n == y {
				selection_add_index(&sel, 1)
				sel.entity = entity__y
				return sel
			} else if n == z {
				selection_add_index(&sel, 2)
				sel.entity = entity__z
				return sel
			} else if n == xyz {
				selection_add_index(&sel, -1)
				sel.entity = entity__xyz
				return sel
			}

		case Basic_UntypedQuaternion:
			// @QuaternionLayout
			w :: "w"
			x :: "x"
			y :: "y"
			z :: "z"
			@(static) entity__w: ^Entity
			@(static) entity__x: ^Entity
			@(static) entity__y: ^Entity
			@(static) entity__z: ^Entity
			if entity__w == nil {
				entity__w = alloc_entity_field(
					nil,
					make_token_ident(w),
					t_untyped_float,
					false,
					3,
				)
				entity__x = alloc_entity_field(
					nil,
					make_token_ident(x),
					t_untyped_float,
					false,
					0,
				)
				entity__y = alloc_entity_field(
					nil,
					make_token_ident(y),
					t_untyped_float,
					false,
					1,
				)
				entity__z = alloc_entity_field(
					nil,
					make_token_ident(z),
					t_untyped_float,
					false,
					2,
				)
			}

			n := string_interner_load(field_name)
			if n == w {
				selection_add_index(&sel, 3)
				sel.entity = entity__w
				return sel
			} else if n == x {
				selection_add_index(&sel, 0)
				sel.entity = entity__x
				return sel
			} else if n == y {
				selection_add_index(&sel, 1)
				sel.entity = entity__y
				return sel
			} else if n == z {
				selection_add_index(&sel, 2)
				sel.entity = entity__z
				return sel
			}
		}

		return sel
	} else if type.kind == Type_DynamicArray {
		assert(t_allocator != nil)
		allocator_str := "allocator"
		@(static) entity__allocator: ^Entity
		if entity__allocator == nil {
			entity__allocator = alloc_entity_field(
				nil,
				make_token_ident(allocator_str),
				t_allocator,
				false,
				3,
			)
		}

		n := string_interner_load(field_name)
		if n == allocator_str {
			selection_add_index(&sel, 3)
			sel.entity = entity__allocator
			return sel
		}
	} else if type.kind == Type_Map {
		assert(t_allocator != nil)
		allocator_str := "allocator"
		@(static) entity__allocator: ^Entity
		if entity__allocator == nil {
			entity__allocator = alloc_entity_field(
				nil,
				make_token_ident(allocator_str),
				t_allocator,
				false,
				2,
			)
		}

		n := string_interner_load(field_name)
		if n == allocator_str {
			selection_add_index(&sel, 2)
			sel.entity = entity__allocator
			return sel
		}
	} else if type.kind == Type_Array {
		n := string_interner_load(field_name)
		elem := type.Array.elem

		if type.Array.count <= 4 {
			// HACK(bill): Memory leak
			switch type.Array.count {
			case 4:
				if n == "w" {
					selection_add_index(&sel, 3)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("w"),
						elem,
						3,
					)
					return sel
				}
				if n == "a" {
					selection_add_index(&sel, 3)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("a"),
						elem,
						3,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 3:
				if n == "z" {
					selection_add_index(&sel, 2)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("z"),
						elem,
						2,
					)
					return sel
				}
				if n == "b" {
					selection_add_index(&sel, 2)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("b"),
						elem,
						2,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 2:
				if n == "y" {
					selection_add_index(&sel, 1)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("y"),
						elem,
						1,
					)
					return sel
				}
				if n == "g" {
					selection_add_index(&sel, 1)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("g"),
						elem,
						1,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 1:
				if n == "x" {
					selection_add_index(&sel, 0)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("x"),
						elem,
						0,
					)
					return sel
				}
				if n == "r" {
					selection_add_index(&sel, 0)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("r"),
						elem,
						0,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case:
			}
		}
	} else if type.kind == Type_SimdVector {
		n := string_interner_load(field_name)
		elem := type.SimdVector.elem

		if type.SimdVector.count <= 4 {
			// HACK(bill): Memory leak
			switch type.SimdVector.count {
			case 4:
				if n == "w" {
					selection_add_index(&sel, 3)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("w"),
						elem,
						3,
					)
					return sel
				}
				if n == "a" {
					selection_add_index(&sel, 3)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("a"),
						elem,
						3,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 3:
				if n == "z" {
					selection_add_index(&sel, 2)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("z"),
						elem,
						2,
					)
					return sel
				}
				if n == "b" {
					selection_add_index(&sel, 2)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("b"),
						elem,
						2,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 2:
				if n == "y" {
					selection_add_index(&sel, 1)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("y"),
						elem,
						1,
					)
					return sel
				}
				if n == "g" {
					selection_add_index(&sel, 1)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("g"),
						elem,
						1,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case 1:
				if n == "x" {
					selection_add_index(&sel, 0)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("x"),
						elem,
						0,
					)
					return sel
				}
				if n == "r" {
					selection_add_index(&sel, 0)
					sel.entity = alloc_entity_array_elem(
						nil,
						make_token_ident("r"),
						elem,
						0,
					)
					return sel
				}
				/*fallthrough*/
				fallthrough
			case:
			}
		}
	}

	return sel
}
are_struct_fields_reordered :: proc(type: ^Type) -> bool {
	type := base_type(type)
	assert(type.kind == Type_Struct)
	type_set_offsets(type)
	if len(type.Struct.fields) == 0 {return false}
	assert(type.Struct.offsets != nil)
	prev_offset: i64 = 0
	for i in 0 ..< len(type.Struct.fields) {
		offset := type.Struct.offsets[i]
		if prev_offset > offset {return true}
		prev_offset = offset
	}
	return false
}
struct_fields_index_by_increasing_offset :: proc(
	allocator: Allocator,
	type: ^Type,
) -> []i32 {
	type := base_type(type)
	assert(type.kind == Type_Struct)
	type_set_offsets(type)
	if len(type.Struct.fields) == 0 {return nil}
	assert(type.Struct.offsets != nil)
	indices := make([]i32, len(type.Struct.fields), allocator)
	prev_offset: i64 = 0
	is_ordered := true
	for i in 0 ..< len(indices) {
		indices[i] = i32(i)
		offset := type.Struct.offsets[i]
		if is_ordered && prev_offset > offset {is_ordered = false}
		prev_offset = offset
	}
	if !is_ordered {
		n := len(indices)
		for i := 1; i < n; i += 1 {
			j := i
			for j > 0 &&
			    type.Struct.offsets[indices[j - 1]] >
				    type.Struct.offsets[indices[j]] {
				indices[j - 1], indices[j] = indices[j], indices[j - 1]
				j -= 1
			}
		}
	}
	return indices
}
type_size_of_struct_pretend_is_packed :: proc(ot: ^Type) -> i64 {
	if ot == nil {return 0}
	t := core_type(ot)
	if t.kind != Type_Struct {return type_size_of(ot)}
	if t.Struct.is_packed {return type_size_of(ot)}
	count, size, align: i64 = 0, 0, 1
	fields := t.Struct.fields
	count = i64(len(fields))
	if count == 0 {return 0}
	for i in 0 ..< len(fields) {size += type_size_of(fields[i].type)}
	return align_formula(size, align)
}
type_size_of :: proc(t: ^Type) -> i64 {
	t := t
	if t != nil &&
	   t.kind == Type_Named &&
	   sync.atomic_load_explicit(&global_types_are_complete, .Relaxed) {
		t = base_type(t)
	}
	if t == nil {return 0}
	size: i64 = -1
	if t.kind == Type_Basic {
		if !is_type_typed(t) {
			fmt.assertf(false, "%s", strings.to_string(type_to_string(t)))
		}
		#partial switch t.Basic.kind {
		case Basic_string:
			size = 2 * build_context.int_size
		case Basic_cstring:
			size = build_context.ptr_size
		case Basic_string16:
			size = 2 * build_context.int_size
		case Basic_cstring16:
			size = build_context.ptr_size
		case Basic_any:
			size = 16
		case Basic_typeid:
			size = 8
		case Basic_int, Basic_uint:
			size = build_context.int_size
		case Basic_uintptr, Basic_rawptr:
			size = build_context.ptr_size
		case:
			size = t.Basic.size
		}
		sync.atomic_store(&t.cached_size, size)
		return size
	} else if t.kind != Type_Named && sync.atomic_load(&t.cached_size) >= 0 {
		return sync.atomic_load(&t.cached_size)
	} else {
		path: TypePath
		type_path_init(&path)
		{
			// MUTEX_GUARD(&g_type_mutex);
			size = type_size_of_internal(t, &path)
			sync.atomic_store(&t.cached_size, size)
		}
		type_path_free(&path)
		return size
	}
}
type_align_of :: proc(t: ^Type) -> i64 {
	t := t
	if t != nil &&
	   t.kind == Type_Named &&
	   sync.atomic_load_explicit(&global_types_are_complete, .Relaxed) {
		t = base_type(t)
	}
	if t == nil {return 1}
	if t.kind != Type_Named && sync.atomic_load(&t.cached_align) > 0 {
		return sync.atomic_load(&t.cached_align)
	}
	path: TypePath
	type_path_init(&path)
	{
		// MUTEX_GUARD(&g_type_mutex);
		sync.atomic_store(&t.cached_align, type_align_of_internal(t, &path))
	}
	type_path_free(&path)
	return sync.atomic_load(&t.cached_align)
}
// The largest alignment the target permits. The i386 System V psABI caps every scalar at 4, unlike
// Windows. Anything that derives its alignment from a COMPONENT rather than from its own size has
// to be capped here too.
type_target_max_align :: proc() -> i64 {
	max_align := build_context.max_align
	if build_context.metrics.arch == TargetArch_i386 &&
	   build_context.metrics.os != TargetOs_windows {
		max_align = min(max_align, 4)
	}
	return max_align
}
wait_for_record_signal :: proc(signal: ^Wait_Signal, checking_thread: ^Futex) {
	if sync.atomic_load(&signal.futex) == 0 {
		thread_wait_for_owner(&signal.futex, 0, sync.atomic_load(checking_thread))
	}
}
struct_fields_are_being_checked_here :: proc(t: ^Type) -> bool {
	return(
		sync.atomic_load(&t.Struct.checking_thread) ==
		i32(current_thread_index()) + 1 \
	)
}
type_path_struct_is_incomplete :: proc(path: ^TypePath, t: ^Type) -> bool {
	if !struct_fields_are_being_checked_here(t) ||
	   len(path.path) == 0 {return false}
	if !path.failure {
		e := path.path[len(path.path) - 1]
		error(
			e.token,
			"Illegal type declaration cycle of `%s`, its size is needed before all of its fields are known",
			e.token.string,
		)
		path.failure = true
	}
	return true
}
wait_for_struct_fields :: proc(t: ^Type) {
	if t.Struct.polymorphic_parent != nil {
		wait_for_record_signal(
			&t.Struct.fields_wait_signal,
			&t.Struct.checking_thread,
		)
	}
}
wait_for_union_variants :: proc(t: ^Type) {
	if t.Union.polymorphic_parent != nil {
		wait_for_record_signal(
			&t.Union.variants_wait_signal,
			&t.Union.checking_thread,
		)
	}
}
type_align_of_internal :: proc(t: ^Type, path: ^TypePath) -> i64 {
	assert(path != nil)
	if sync.atomic_load(&t.failure) {return FAILURE_ALIGNMENT}
	t := base_type(t)
	#partial switch t.kind {
	case Type_Basic:
		assert(is_type_typed(t))
		#partial switch t.Basic.kind {
		case Basic_string:
			return build_context.int_size
		case Basic_cstring:
			return build_context.ptr_size
		case Basic_string16:
			return build_context.int_size
		case Basic_cstring16:
			return build_context.ptr_size
		case Basic_any:
			return 8
		case Basic_typeid:
			return 8
		case Basic_int, Basic_uint:
			return build_context.int_size
		case Basic_uintptr, Basic_rawptr:
			return build_context.ptr_size
		// A complex aligns to one component and a quaternion to one of its four.
		case Basic_complex32, Basic_complex64, Basic_complex128:
			return min(type_size_of_internal(t, path) / 2, type_target_max_align())
		case Basic_quaternion64, Basic_quaternion128, Basic_quaternion256:
			return min(type_size_of_internal(t, path) / 4, type_target_max_align())
		}
	case Type_Array:
		elem := t.Array.elem
		pop := type_path_push(path, elem)
		if path.failure {return FAILURE_ALIGNMENT}
		align := type_align_of_internal(elem, path)
		if pop {type_path_pop(path)}
		return align
	case Type_EnumeratedArray:
		elem := t.EnumeratedArray.elem
		pop := type_path_push(path, elem)
		if path.failure {return FAILURE_ALIGNMENT}
		align := type_align_of_internal(elem, path)
		if pop {type_path_pop(path)}
		return align
	case Type_DynamicArray:
		// data, len, cap, allocator
		return build_context.int_size
	case Type_FixedCapacityDynamicArray:
		// data, len
		elem := t.FixedCapacityDynamicArray.elem
		pop := type_path_push(path, elem)
		if path.failure {return FAILURE_ALIGNMENT}
		align := type_align_of_internal(elem, path)
		if pop {type_path_pop(path)}
		return max(build_context.int_size, align)
	case Type_Slice:
		return build_context.int_size
	case Type_BitField:
		if t == t.BitField.backing_type {return FAILURE_ALIGNMENT}
		return type_align_of_internal(t.BitField.backing_type, path)
	case Type_Tuple:
		max_: i64 = 1
		for i in 0 ..< len(t.Tuple.variables) {
			align := type_align_of_internal(t.Tuple.variables[i].type, path)
			if max_ < align {max_ = align}
		}
		return max_
	case Type_Map:
		return build_context.ptr_size
	case Type_Enum:
		if t == t.Enum.base_type {return FAILURE_ALIGNMENT}
		return type_align_of_internal(t.Enum.base_type, path)
	case Type_Union:
		wait_for_union_variants(t)
		if len(t.Union.variants) == 0 {return 1}
		if t.Union.custom_align > 0 {return max(t.Union.custom_align, 1)}
		max_: i64 = 1
		for i in 0 ..< len(t.Union.variants) {
			variant := t.Union.variants[i]
			pop := type_path_push(path, variant)
			if path.failure {return FAILURE_ALIGNMENT}
			align := type_align_of_internal(variant, path)
			if pop {type_path_pop(path)}
			if max_ < align {max_ = align}
		}
		return max_
	case Type_Struct:
		wait_for_struct_fields(t)
		if type_path_struct_is_incomplete(path, t) {return FAILURE_ALIGNMENT}
		if t.Struct.custom_align > 0 {return max(t.Struct.custom_align, 1)}
		if t.Struct.is_packed {return 1}
		// Avoid forcing offset computation here. The caller's type-path state must
		// be able to detect recursive field cycles before any nested struct tries to
		// re-enter this struct's offset mutex.
		max_: i64 = 1
		for i in 0 ..< len(t.Struct.fields) {
			field_type := t.Struct.fields[i].type
			pop := type_path_push(path, field_type)
			if path.failure {return FAILURE_ALIGNMENT}
			align := type_align_of_internal(field_type, path)
			if pop {type_path_pop(path)}
			if max_ < align {max_ = align}
		}
		if t.Struct.custom_min_field_align >
		   0 {max_ = max(max_, t.Struct.custom_min_field_align)}
		if t.Struct.custom_max_field_align !=
		   0 {max_ = min(max_, t.Struct.custom_max_field_align)}
		return max_
	case Type_BitSet:
		if t.BitSet.underlying != nil {return type_align_of(t.BitSet.underlying)}
		bits := t.BitSet.upper - t.BitSet.lower + 1
		if bits <= 8 {return 1}
		if bits <= 16 {return 2}
		if bits <= 32 {return 4}
		if bits <= 64 {return 8}
		if bits <= 128 {return 16}
		return 8 // NOTE(bill): Could be an invalid range so limit it for now
	case Type_SimdVector:
		// IMPORTANT TODO(bill): Figure out the alignment of vector types
		return clamp(
			next_pow2(type_size_of_internal(t, path)),
			1,
			build_context.max_simd_align,
		)
	case Type_Matrix:
		return matrix_align_of(t, path)
	case Type_SoaPointer:
		return build_context.int_size
	}
	// NOTE(bill): Things that are bigger than build_context.ptr_size, are actually comprised of smaller types
	// TODO(bill): Is this correct for 128-bit types (integers)?
	return clamp(
		next_pow2(type_size_of_internal(t, path)),
		1,
		type_target_max_align(),
	)
}
// NOTE(bill): The inline columns of `#soa[N]T` and `#soa[dynamic; N]T` are staggered by the rule of `_soa_layout` for `#soa[dynamic]T`.
// A column starting within 128 bytes of an earlier one, modulo 4 KiB, moves forward to a 128-byte boundary that does not.
// A column moves at most its own size, and only the first 32 move.
// Fields are never reordered.
soa_stagger_column :: proc(
	offsets: ^i64,
	index: int,
	offset, align, size: i64,
) -> i64 {
	offset := offset
	PERIOD: i64 = 4096
	SLOT: i64 = 128
	if index >= int(PERIOD / SLOT) {
		return offset
	}
	step := max(align, SLOT)
	limit := min(size, PERIOD)
	start := offset
	for i := 0; i < index; i += 1 {
		apart := offset - (cast([^]i64)offsets)[i]
		residue := apart % PERIOD
		if apart >= PERIOD - SLOT && (residue < SLOT || residue > PERIOD - SLOT) {
			offset = align_formula(offset + 1, step)
			if offset - start > limit {
				return start
			}
			i = -1 // the moved column could now collide with an earlier one
		}
	}
	return offset
}
type_set_offsets_of :: proc(
	fields: []^Entity,
	is_packed, is_raw_union: bool,
	min_field_align, max_field_align: i64,
	soa_column_count: int,
) -> ^i64 {
	min_field_align := min_field_align
	offsets := permanent_alloc_array(i64, len(fields))
	curr_offset: i64 = 0
	if min_field_align == 0 {
		min_field_align = 1
	}
	path: TypePath
	type_path_init(&path)
	defer type_path_free(&path)
	if is_raw_union {
		for i in 0 ..< len(fields) {
			offsets[i] = 0
		}
	} else if is_packed {
		for i in 0 ..< len(fields) {
			if fields[i].kind != .Entity_Variable {
				offsets[i] = -1
			} else {
				size := type_size_of_internal(fields[i].type, &path)
				offsets[i] = curr_offset
				curr_offset += size
			}
		}
	} else {
		for i in 0 ..< len(fields) {
			if fields[i].kind != .Entity_Variable {
				offsets[i] = -1
			} else {
				t := fields[i].type
				align := max(type_align_of_internal(t, &path), min_field_align)
				if max_field_align != 0 {
					align = min(align, max_field_align)
				}
				size := max(type_size_of_internal(t, &path), 0)
				curr_offset = align_formula(curr_offset, align)
				if i < soa_column_count {
					curr_offset = soa_stagger_column(
						cast(^i64)offsets,
						i,
						curr_offset,
						align,
						size,
					)
				}
				offsets[i] = curr_offset
				curr_offset += size
			}
		}
	}
	return cast(^i64)offsets
}
type_set_offsets :: proc(t: ^Type) -> bool {
	t := base_type(t)
	if t.kind == .Type_Struct {
		wait_for_struct_fields(t)
		// if (t->Struct.are_offsets_being_processed.load()) {
		// 	return true;
		// }
		mutex_lock(&t.Struct.offset_mutex)
		defer mutex_unlock(&t.Struct.offset_mutex)
		if !t.Struct.are_offsets_set {
			sync.atomic_store(&t.Struct.are_offsets_being_processed, true)
			soa_column_count := 0
			if soa_has_inline_fields(t) {
				soa_column_count = soa_field_count(t)
			}
			t.Struct.offsets = type_set_offsets_of(
				t.Struct.fields[:],
				t.Struct.is_packed,
				t.Struct.is_raw_union,
				t.Struct.custom_min_field_align,
				t.Struct.custom_max_field_align,
				soa_column_count,
			)
			sync.atomic_store(&t.Struct.are_offsets_being_processed, false)
			t.Struct.are_offsets_set = !struct_fields_are_being_checked_here(t)
		}
		return true
	} else if is_type_tuple(t) {
		mutex_lock(&t.Tuple.mutex)
		defer mutex_unlock(&t.Tuple.mutex)
		if !t.Tuple.are_offsets_set {
			sync.atomic_store(&t.Tuple.are_offsets_being_processed, true)
			t.Tuple.offsets = type_set_offsets_of(
				t.Tuple.variables[:],
				t.Tuple.is_packed,
				false,
				1,
				0,
				0,
			)
			sync.atomic_store(&t.Tuple.are_offsets_being_processed, false)
			t.Tuple.are_offsets_set = true
		}
		return true
	} else {
		panic("Invalid type for setting offsets")
	}
	return false
}
type_size_of_internal :: proc(t: ^Type, path: ^TypePath) -> i64 {
	if sync.atomic_load(&t.failure) {
		return FAILURE_SIZE
	}
	#partial switch t.kind {
	case .Type_Named:
		pop := type_path_push(path, t)
		if path.failure {
			return FAILURE_ALIGNMENT
		}
		size := type_size_of_internal(t.Named.base, path)
		if pop do type_path_pop(path)
		return size
	case .Type_Basic:
		if !is_type_typed(t) {
			fmt.assertf(false, "%s", strings.to_string(type_to_string(t)))
		}
		kind := t.Basic.kind
		size := t.Basic.size
		if size > 0 {
			return size
		}
		#partial switch kind {
		case .Basic_string:
			return 2 * build_context.int_size
		case .Basic_cstring:
			return build_context.ptr_size
		case .Basic_string16:
			return 2 * build_context.int_size
		case .Basic_cstring16:
			return build_context.ptr_size
		case .Basic_any:
			return 16
		case .Basic_typeid:
			return 8
		case .Basic_int, .Basic_uint:
			return build_context.int_size
		case .Basic_uintptr, .Basic_rawptr:
			return build_context.ptr_size
		}
	case .Type_Pointer:
		return build_context.ptr_size
	case .Type_MultiPointer:
		return build_context.ptr_size
	case .Type_SoaPointer:
		return build_context.int_size * 2
	case .Type_Array:
		count := t.Array.count
		if count == 0 {return 0}
		align := type_align_of_internal(t.Array.elem, path)
		if path.failure {return FAILURE_SIZE}
		size := type_size_of_internal(t.Array.elem, path)
		alignment := align_formula(size, align)
		return alignment * (count - 1) + size
	case .Type_EnumeratedArray:
		count := t.EnumeratedArray.count
		if count == 0 {return 0}
		align := type_align_of_internal(t.EnumeratedArray.elem, path)
		if path.failure {return FAILURE_SIZE}
		size := type_size_of_internal(t.EnumeratedArray.elem, path)
		alignment := align_formula(size, align)
		return alignment * (count - 1) + size
	case .Type_Slice:
		// ptr + len
		return 2 * build_context.int_size
	case .Type_DynamicArray:
		// data + len + cap + allocator(procedure+data)
		return 3 * build_context.int_size + 2 * build_context.ptr_size
	case .Type_FixedCapacityDynamicArray:
		// data + len
		capacity := t.FixedCapacityDynamicArray.capacity
		elem := t.FixedCapacityDynamicArray.elem
		align := type_align_of_internal(elem, path)
		if path.failure {return FAILURE_SIZE}
		align = max(build_context.int_size, align)
		size := type_size_of(elem)
		size *= capacity
		old_size := size
		size = align_formula(size, build_context.int_size)
		padding := size - old_size
		t.FixedCapacityDynamicArray.padding_needed = padding
		size += 1 * build_context.int_size
		size = align_formula(size, align)
		return size
	case .Type_Map:
		/*
			struct {
				data:      uintptr,           // 1 word
				size:      uintptr,           // 1 word
				allocator: runtime.Allocator, // 2 words
			}
		*/
		return (1 + 1 + 2) * build_context.ptr_size
	case .Type_Tuple:
		count := len(t.Tuple.variables)
		if count == 0 {return 0}
		align := type_align_of_internal(t, path)
		type_set_offsets(t)
		size :=
			(cast([^]i64)t.Tuple.offsets)[count - 1] +
			type_size_of_internal(t.Tuple.variables[count - 1].type, path)
		return align_formula(size, align)
	case .Type_Enum:
		if t == t.Enum.base_type {return FAILURE_SIZE}
		return type_size_of_internal(t.Enum.base_type, path)
	case .Type_Union:
		wait_for_union_variants(t)
		if len(t.Union.variants) == 0 {return 0}
		align := type_align_of_internal(t, path)
		if path.failure {return FAILURE_SIZE}
		max_: i64 = 0
		for i in 0 ..< len(t.Union.variants) {
			variant_type := t.Union.variants[i]
			size := type_size_of_internal(variant_type, path)
			if max_ < size {max_ = size}
		}
		size: i64 = 0
		if is_type_union_maybe_pointer(t) {
			size = max_
			sync.atomic_store(&t.Union.tag_size, 0)
			sync.atomic_store(&t.Union.variant_block_size, size)
		} else {
			// NOTE(bill): Align to tag
			tag_size := union_tag_size(t)
			size = align_formula(max_, tag_size)
			// NOTE(bill): Calculate the padding between the common fields and the tag
			sync.atomic_store(&t.Union.tag_size, i16(tag_size))
			sync.atomic_store(&t.Union.variant_block_size, size)
			size += tag_size
		}
		return align_formula(size, align)
	case .Type_Struct:
		wait_for_struct_fields(t)
		if type_path_struct_is_incomplete(path, t) {return FAILURE_SIZE}
		if t.Struct.is_raw_union {
			count := len(t.Struct.fields)
			align := type_align_of_internal(t, path)
			if path.failure {return FAILURE_SIZE}
			max_: i64 = 0
			for i := 0; i < count; i += 1 {
				size := type_size_of_internal(t.Struct.fields[i].type, path)
				if max_ < size {max_ = size}
			}
			return align_formula(max_, align)
		} else {
			count := len(t.Struct.fields)
			if count == 0 {return 0}
			align := type_align_of_internal(t, path)
			if path.failure {return FAILURE_SIZE}
			{
				mutex_lock(&t.Struct.offset_mutex)
				defer mutex_unlock(&t.Struct.offset_mutex)
				if sync.atomic_load(&t.Struct.are_offsets_being_processed) &&
				   t.Struct.offsets == nil {
					type_path_print_illegal_cycle(path, len(path.path) - 1)
					return FAILURE_SIZE
				}
			}
			type_set_offsets(t)
			assert(len(t.Struct.fields) == 0 || t.Struct.offsets != nil)
			size :=
				(cast([^]i64)t.Struct.offsets)[count - 1] +
				type_size_of_internal(t.Struct.fields[count - 1].type, path)
			return align_formula(size, align)
		}
	case .Type_BitSet:
		if t.BitSet.underlying != nil {return type_size_of(t.BitSet.underlying)}
		bits := t.BitSet.upper - t.BitSet.lower + 1
		if bits <= 8 {return 1}
		if bits <= 16 {return 2}
		if bits <= 32 {return 4}
		if bits <= 64 {return 8}
		if bits <= 128 {return 16}
		return 8 // NOTE(bill): Could be an invalid range so limit it for now
	case .Type_SimdVector:
		count := t.SimdVector.count
		elem := t.SimdVector.elem
		return count * type_size_of_internal(elem, path)
	case .Type_Matrix:
		stride_in_bytes := matrix_type_stride_in_bytes(t, path)
		if t.Matrix.is_row_major {
			return stride_in_bytes * t.Matrix.row_count
		} else {
			return stride_in_bytes * t.Matrix.column_count
		}
	case .Type_BitField:
		// a self-referential backing type is an illegal cycle; this prevents the
		// tail call below from spinning
		if t == t.BitField.backing_type {return FAILURE_SIZE}
		return type_size_of_internal(t.BitField.backing_type, path)
	}
	// Catch all
	return build_context.ptr_size
}
type_offset_of :: proc(
	t: ^Type,
	index: i64,
	field_type_: ^^Type = nil,
) -> i64 {
	t := base_type(t)
	#partial switch t.kind {
	case .Type_Struct:
		type_set_offsets(t)
		if index >= 0 && index < i64(len(t.Struct.fields)) {
			assert(t.Struct.offsets != nil)
			if field_type_ != nil {field_type_^ = t.Struct.fields[index].type}
			return t.Struct.offsets[index]
		}
	case .Type_Tuple:
		type_set_offsets(t)
		if index >= 0 && index < i64(len(t.Tuple.variables)) {
			assert(t.Tuple.offsets != nil)
			if field_type_ != nil {field_type_^ = t.Tuple.variables[index].type}
			offset := t.Tuple.offsets[index]
			assert(offset >= 0)
			return offset
		}
	case .Type_Array:
		assert(0 <= index && index < t.Array.count)
		return index * type_size_of(t.Array.elem)
	case .Type_Basic:
		if t.Basic.kind == .Basic_string {
			switch index {
			case 0:
				if field_type_ != nil {field_type_^ = t_u8_ptr}
				return 0 // data
			case 1:
				if field_type_ != nil {field_type_^ = t_int}
				return build_context.int_size // len
			}
		} else if t.Basic.kind == .Basic_string16 {
			switch index {
			case 0:
				if field_type_ != nil {field_type_^ = t_u16_ptr}
				return 0 // data
			case 1:
				if field_type_ != nil {field_type_^ = t_int}
				return build_context.int_size // len
			}
		} else if t.Basic.kind == .Basic_any {
			switch index {
			case 0:
				if field_type_ != nil {field_type_^ = t_rawptr}
				return 0 // data
			case 1:
				if field_type_ != nil {field_type_^ = t_typeid}
				return 8 // id
			case:
				panic("index > 1")
			}
		}
	case .Type_Slice:
		switch index {
		case 0:
			if field_type_ !=
			   nil {field_type_^ = alloc_type_multi_pointer(t.Slice.elem)}
			return 0 // data
		case 1:
			if field_type_ != nil {field_type_^ = t_int}
			return 1 * build_context.int_size // len
		}
	case .Type_DynamicArray:
		switch index {
		case 0:
			if field_type_ !=
			   nil {field_type_^ = alloc_type_multi_pointer(t.DynamicArray.elem)}
			return 0 // data
		case 1:
			if field_type_ != nil {field_type_^ = t_int}
			return 1 * build_context.int_size // len
		case 2:
			if field_type_ != nil {field_type_^ = t_int}
			return 2 * build_context.int_size // cap
		case 3:
			if field_type_ != nil {field_type_^ = t_allocator}
			return 3 * build_context.int_size // allocator
		}
	case .Type_FixedCapacityDynamicArray:
		switch index {
		case 0:
			if field_type_ !=
			   nil {field_type_^ = alloc_type_array(t.FixedCapacityDynamicArray.elem, t.FixedCapacityDynamicArray.capacity)}
			return 0 // data
		case 1:
			// len
			if field_type_ != nil {field_type_^ = t_int}
			elem_size := type_size_of(t.FixedCapacityDynamicArray.elem)
			offset: i64 = 0
			offset = elem_size * t.FixedCapacityDynamicArray.capacity
			result := offset + build_context.int_size - 1
			offset = result - i64(u64(result) % u64(build_context.int_size))
			return offset
		}
	case .Type_Union:
		if !is_type_union_maybe_pointer(t) {
			/* i64 s = */type_size_of(t)
			switch index {
			case -1:
				if field_type_ != nil {field_type_^ = union_tag_type(t)}
				union_tag_size(t)
				return sync.atomic_load(&t.Union.variant_block_size)
			}
		}
	}
	assert(index == 0)
	return 0
}
type_offset_of_from_selection :: proc(type: ^Type, sel: Selection) -> i64 {
	assert(sel.indirect == false)
	t := type
	offset: i64 = 0
	for i in 0 ..< len(sel.index) {
		index := sel.index[i]
		t = base_type(t)
		offset += type_offset_of(t, i64(index))
		if t.kind == .Type_Struct {
			t = t.Struct.fields[index].type
		} else if t.kind == .Type_Array {
			t = t.Array.elem
		} else {
			// NOTE(bill): No need to worry about custom types, just need the alignment
			#partial switch t.kind {
			case .Type_Basic:
				if t.Basic.kind == .Basic_string {
					switch index {
					case 0:
						t = t_rawptr
					case 1:
						t = t_int
					}
				} else if t.Basic.kind == .Basic_string16 {
					switch index {
					case 0:
						t = t_rawptr
					case 1:
						t = t_int
					}
				} else if t.Basic.kind == .Basic_any {
					switch index {
					case 0:
						t = t_rawptr
					case 1:
						t = t_typeid
					case:
						panic("index > 1")
					}
				}
			case .Type_Slice:
				switch index {
				case 0:
					t = t_rawptr
				case 1:
					t = t_int
				case 2:
					t = t_int
				}
			case .Type_DynamicArray:
				switch index {
				case 0:
					t = t_rawptr
				case 1:
					t = t_int
				case 2:
					t = t_int
				case 3:
					t = t_allocator
				}
			case .Type_FixedCapacityDynamicArray:
				switch index {
				case 0:
					t = alloc_type_array(
						t.FixedCapacityDynamicArray.elem,
						t.FixedCapacityDynamicArray.capacity,
					)
				case 1:
					t = t_int
				}
			}
		}
	}
	return offset
}
check_is_assignable_to_using_subtype :: proc(
	src, dst: ^Type,
	level: int = 0,
	src_is_ptr: bool = false,
	allow_polymorphic: bool = false,
) -> int {
	src := src
	src_is_ptr := src_is_ptr
	prev_src := src
	src = type_deref(src)
	if !src_is_ptr {
		src_is_ptr = src != prev_src
	}
	src = base_type(src)
	if !is_type_struct(src) {
		return 0
	}
	// a polymorphic record is published for reuse before its fields are checked
	wait_for_struct_fields(src)
	dst_is_polymorphic := is_type_polymorphic(dst)
	for i in 0 ..< len(src.Struct.fields) {
		f := src.Struct.fields[i]
		if f.kind != .Entity_Variable || (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) == 0 {
			continue
		}
		if allow_polymorphic && dst_is_polymorphic {
			fb := base_type(type_deref(f.type))
			if fb.kind == .Type_Struct {
				if fb.Struct.polymorphic_parent == dst {
					return 1
				}
			}
		}
		if are_types_identical(f.type, dst) {
			return level + 1
		}
		if src_is_ptr && is_type_pointer(dst) {
			if are_types_identical(f.type, type_deref(dst)) {
				return level + 1
			}
		}
		if (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) != 0 {
			nested_level := check_is_assignable_to_using_subtype(
				f.type,
				dst,
				level + 1,
				src_is_ptr,
				allow_polymorphic,
			)
			if nested_level > 0 {
				return nested_level
			}
		}
	}
	return 0
}
check_is_assignable_to_using_offset_zero_subtype :: proc(
	src, dst: ^Type,
) -> bool {
	src_struct := base_type(src)
	if !is_type_struct(src_struct) {
		return false
	}
	wait_for_struct_fields(src_struct)
	// We check multiple fields in case of #raw_union,
	// but exit on the first field that is not at offset 0.
	for i in 0 ..< len(src_struct.Struct.fields) {
		f := src_struct.Struct.fields[i]
		if f.kind != .Entity_Variable || (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) == 0 {
			continue
		}
		field_type: ^Type
		offset := type_offset_of(src_struct, i64(i), &field_type)
		// Only allowed if the subtype field shared the same address as its container
		if offset != 0 {
			return false
		}
		if are_types_identical(field_type, dst) {
			return true
		}
		// Check parent if the field type is a struct
		if check_is_assignable_to_using_offset_zero_subtype(field_type, dst) {
			return true
		}
	}
	return false
}
is_type_subtype_of :: proc(src, dst: ^Type) -> bool {
	if are_types_identical(src, dst) {
		return true
	}
	return(
		0 <
		check_is_assignable_to_using_subtype(src, dst, 0, is_type_pointer(src)) \
	)
}
is_type_subtype_of_and_allow_polymorphic :: proc(src, dst: ^Type) -> bool {
	if are_types_identical(src, dst) {
		return true
	}
	return(
		0 <
		check_is_assignable_to_using_subtype(
			src,
			dst,
			0,
			is_type_pointer(src),
			true,
		) \
	)
}
has_type_got_objc_class_attribute :: proc(t: ^Type) -> bool {
	return(
		t.kind == .Type_Named &&
		t.Named.type_name != nil &&
		t.Named.type_name.TypeName.objc_class_name != "" \
	)
}
is_type_objc_object :: proc(t: ^Type) -> bool {
	return internal_check_is_assignable_to(t, t_objc_object)
}
is_type_objc_ptr_to_object :: proc(t: ^Type) -> bool {
	// NOTE (harold): is_type_objc_object() returns true if it's a pointer to an object or the object itself.
	//                This returns true ONLY if Type is a shallow pointer to an Objective-C object.
	elem := type_deref(t)
	return elem != t && elem.kind == .Type_Named && is_type_objc_object(elem)
}
get_struct_field_type :: proc(t: ^Type, index: int) -> ^Type {
	t := base_type(type_deref(t))
	assert(t.kind == .Type_Struct)
	return t.Struct.fields[index].type
}
reduce_tuple_to_single_type :: proc(original_type: ^Type) -> ^Type {
	if original_type != nil {
		t := core_type(original_type)
		if t.kind == .Type_Tuple && len(t.Tuple.variables) == 1 {
			return t.Tuple.variables[0].type
		}
	}
	return original_type
}
alloc_type_tuple_from_field_types :: proc(
	field_types: ^^Type,
	field_count: int,
	is_packed, must_be_tuple: bool,
) -> ^Type {
	if field_count == 0 {
		return nil
	}
	if !must_be_tuple && field_count == 1 {
		return field_types^
	}
	t := alloc_type_tuple()
	t.Tuple.variables = make([]^Entity, field_count, permanent_allocator())
	scope: ^Scope
	for i in 0 ..< len(t.Tuple.variables) {
		t.Tuple.variables[i] = alloc_entity_param(
			scope,
			blank_token,
			(cast([^]^Type)field_types)[i],
			false,
			false,
		)
	}
	t.Tuple.is_packed = is_packed
	return t
}
alloc_type_proc_from_types :: proc(
	param_types: ^^Type,
	param_count: u32,
	results: ^Type,
	is_c_vararg: bool,
	calling_convention: ProcCallingConvention,
) -> ^Type {
	results := results
	params := alloc_type_tuple_from_field_types(
		param_types,
		int(param_count),
		false,
		true,
	)
	results_count := 0
	if results != nil {
		if results.kind != .Type_Tuple {
			results = alloc_type_tuple_from_field_types(&results, 1, false, true)
		}
		results_count = len(results.Tuple.variables)
	}
	scope: ^Scope
	t := alloc_type_proc(
		scope,
		params,
		int(param_count),
		results,
		results_count,
		false,
		calling_convention,
	)
	t.Proc.c_vararg = is_c_vararg
	return t
}
// Index a type that is internally a struct or array.
type_internal_index :: proc(t: ^Type, index: int) -> ^Type {
	t := t
	bt := base_type(t)
	if bt == nil {
		return nil
	}

	#partial switch bt.kind {
	case .Type_Basic:
		#partial switch bt.Basic.kind {
		case .Basic_complex32:
			return t_f16
		case .Basic_complex64:
			return t_f32
		case .Basic_complex128:
			return t_f64
		case .Basic_quaternion64:
			return t_f16
		case .Basic_quaternion128:
			return t_f32
		case .Basic_quaternion256:
			return t_f64
		case .Basic_string:
			assert(index == 0 || index == 1)
			return index == 0 ? t_u8_ptr : t_int
		case .Basic_string16:
			assert(index == 0 || index == 1)
			return index == 0 ? t_u16_ptr : t_int
		case .Basic_any:
			assert(index == 0 || index == 1)
			return index == 0 ? t_rawptr : t_typeid
		}
	case .Type_Array:
		return bt.Array.elem
	case .Type_EnumeratedArray:
		return bt.EnumeratedArray.elem
	case .Type_SimdVector:
		return bt.SimdVector.elem
	case .Type_Slice:
		assert(index == 0 || index == 1)
		return index == 0 ? t_rawptr : t_int
	case .Type_DynamicArray:
		switch index {
		case 0:
			return t_rawptr
		case 1:
			return t_int
		case 2:
			return t_int
		case 3:
			return t_allocator
		case:
			panic("invalid raw dynamic array index")
		}
	case .Type_FixedCapacityDynamicArray:
		switch index {
		case 0:
			t = alloc_type_array(
				t.FixedCapacityDynamicArray.elem,
				t.FixedCapacityDynamicArray.capacity,
			)
		case 1:
			return t_int
		case:
			panic("invalid raw fixed capacity dynamic array index")
		}
		fallthrough
	case .Type_Struct:
		return get_struct_field_type(bt, index)
	case .Type_Union:
		if index < len(bt.Union.variants) {
			return bt.Union.variants[index]
		}
		return union_tag_type(bt)
	case .Type_Tuple:
		return bt.Tuple.variables[index].type
	case .Type_Matrix:
		return bt.Matrix.elem
	case .Type_SoaPointer:
		assert(index == 0 || index == 1)
		return index == 0 ? t_rawptr : t_int
	case .Type_Map:
		return type_internal_index(bt.Map.debug_metadata_type, index)
	case .Type_BitField:
		return type_internal_index(bt.BitField.backing_type, index)
	case .Type_Generic:
		return type_internal_index(bt.Generic.specialized, index)
	}

	fmt.panicf("Unhandled type %s", strings.to_string(type_to_string(bt)))
}
write_type_to_string :: proc(
	str: gbString,
	type: ^Type,
	shorthand: bool = false,
	allow_polymorphic: bool = false,
) -> gbString {
	str := str
	if type == nil {
		return gb_string_appendc(str, "<no type>")
	}

	#partial switch type.kind {
	case Type_Basic:
		str = gb_string_appendc(str, type.Basic.name)
	case Type_Generic:
		if len(type.Generic.name) == 0 {
			if type.Generic.entity != nil {
				name := type.Generic.entity.token.string
				str = gb_string_append_rune(str, '$')
				str = gb_string_appendc(str, name)
			} else {
				str = gb_string_appendc(str, "type")
			}
		} else {
			name := type.Generic.name
			str = gb_string_append_rune(str, '$')
			str = gb_string_appendc(str, name)
			if type.Generic.specialized != nil {
				str = gb_string_append_rune(str, '/')
				str = write_type_to_string(
					str,
					type.Generic.specialized,
					shorthand,
					allow_polymorphic,
				)
			}
		}
	case Type_Pointer:
		str = gb_string_append_rune(str, '^')
		str = write_type_to_string(
			str,
			type.Pointer.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_SoaPointer:
		str = gb_string_appendc(str, "#soa ^")
		str = write_type_to_string(
			str,
			type.SoaPointer.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_MultiPointer:
		str = gb_string_appendc(str, "[^]")
		str = write_type_to_string(
			str,
			type.Pointer.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_EnumeratedArray:
		if type.EnumeratedArray.is_sparse {
			str = gb_string_appendc(str, "#sparse")
		}
		str = gb_string_append_rune(str, '[')
		str = write_type_to_string(
			str,
			type.EnumeratedArray.index,
			shorthand,
			allow_polymorphic,
		)
		str = gb_string_append_rune(str, ']')
		str = write_type_to_string(
			str,
			type.EnumeratedArray.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_Array:
		str = gb_string_append_fmt(str, "[%d]", type.Array.count)
		str = write_type_to_string(
			str,
			type.Array.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_Slice:
		str = gb_string_appendc(str, "[]")
		str = write_type_to_string(
			str,
			type.Array.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_DynamicArray:
		str = gb_string_appendc(str, "[dynamic]")
		str = write_type_to_string(
			str,
			type.DynamicArray.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_FixedCapacityDynamicArray:
		str = gb_string_appendc(str, "[dynamic; ")
		str = gb_string_append_fmt(
			str,
			"%d",
			type.FixedCapacityDynamicArray.capacity,
		)
		str = gb_string_appendc(str, "]")
		str = write_type_to_string(
			str,
			type.FixedCapacityDynamicArray.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_Enum:
		str = gb_string_appendc(str, "enum")
		if type.Enum.base_type != nil {
			str = gb_string_appendc(str, " ")
			str = write_type_to_string(
				str,
				type.Enum.base_type,
				shorthand,
				allow_polymorphic,
			)
		}
		str = gb_string_appendc(str, " {")
		for i := 0; i < len(type.Enum.fields); i += 1 {
			f := type.Enum.fields[i]
			assert(f.kind == Entity_Constant)
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = gb_string_appendc(str, f.token.string)
			// str = gb_string_appendc(str, " = ");
		}
		str = gb_string_append_rune(str, '}')
	case Type_Union:
		str = gb_string_appendc(str, "union")
		if allow_polymorphic && type.Union.polymorphic_params != nil {
			str = gb_string_appendc(str, "(")
			str = write_type_to_string(
				str,
				type.Union.polymorphic_params,
				shorthand,
				allow_polymorphic,
			)
			str = gb_string_appendc(str, ")")
		}
		#partial switch type.Union.kind {
		case UnionType_no_nil:
			str = gb_string_appendc(str, " #no_nil")
		case UnionType_shared_nil:
			str = gb_string_appendc(str, " #shared_nil")
		}
		if type.Union.custom_align != 0 {
			str = gb_string_append_fmt(
				str,
				" #align %d",
				i32(type.Union.custom_align),
			)
		}
		str = gb_string_appendc(str, " {")
		for i := 0; i < len(type.Union.variants); i += 1 {
			t := type.Union.variants[i]
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = write_type_to_string(str, t, shorthand, allow_polymorphic)
		}
		str = gb_string_append_rune(str, '}')
	case Type_Struct:
		if type.Struct.soa_kind != StructSoa_None {
			#partial switch type.Struct.soa_kind {
			case StructSoa_Fixed:
				str = gb_string_append_fmt(str, "#soa[%d]", i32(type.Struct.soa_count))
			case StructSoa_Slice:
				str = gb_string_appendc(str, "#soa[]")
			case StructSoa_Dynamic:
				str = gb_string_appendc(str, "#soa[dynamic]")
			case StructSoa_FixedCapacityDynamic:
				str = gb_string_append_fmt(
					str,
					"#soa[dynamic; %d]",
					i32(type.Struct.soa_count),
				)
			case:
				panic("Unknown StructSoaKind")
			}
			str = write_type_to_string(
				str,
				type.Struct.soa_elem,
				shorthand,
				allow_polymorphic,
			)
			break
		}
		str = gb_string_appendc(str, "struct")
		if allow_polymorphic && type.Struct.polymorphic_params != nil {
			str = gb_string_appendc(str, "(")
			str = write_type_to_string(
				str,
				type.Struct.polymorphic_params,
				shorthand,
				allow_polymorphic,
			)
			str = gb_string_appendc(str, ")")
		}
		if type.Struct.is_packed {
			str = gb_string_appendc(str, " #packed")
		}
		if type.Struct.is_raw_union {
			str = gb_string_appendc(str, " #raw_union")
		}
		if type.Struct.custom_align != 0 {
			str = gb_string_append_fmt(
				str,
				" #align %d",
				i32(type.Struct.custom_align),
			)
		}
		if type.Struct.is_all_or_none {
			str = gb_string_appendc(str, " #all_or_none")
		}
		if type.Struct.is_simple {
			str = gb_string_appendc(str, " #simple")
		}
		str = gb_string_appendc(str, " {")
		if shorthand && len(type.Struct.fields) > 16 {
			str = gb_string_append_fmt(
				str,
				"%d fields...",
				i64(len(type.Struct.fields)),
			)
		} else {
			for i := 0; i < len(type.Struct.fields); i += 1 {
				f := type.Struct.fields[i]
				assert(f.kind == Entity_Variable)
				if i > 0 {
					str = gb_string_appendc(str, ", ")
				}
				str = gb_string_appendc(str, f.token.string)
				str = gb_string_appendc(str, ": ")
				str = write_type_to_string(str, f.type, shorthand, allow_polymorphic)
			}
		}
		str = gb_string_append_rune(str, '}')
	case Type_Map:
		str = gb_string_appendc(str, "map[")
		str = write_type_to_string(str, type.Map.key, shorthand, allow_polymorphic)
		str = gb_string_append_rune(str, ']')
		str = write_type_to_string(
			str,
			type.Map.value,
			shorthand,
			allow_polymorphic,
		)
	case Type_Named:
		if type.Named.type_name != nil {
			str = gb_string_appendc(str, type.Named.name)
		} else {
			// NOTE(bill): Just in case
			str = gb_string_appendc(str, "<named type>")
		}
	case Type_Tuple:
		if len(type.Tuple.variables) > 0 {
			comma_index := 0
			for i := 0; i < len(type.Tuple.variables); i += 1 {
				var_ := type.Tuple.variables[i]
				if var_ == nil {
					continue
				}
				old_comma_index := comma_index
				comma_index += 1
				if old_comma_index > 0 {
					str = gb_string_appendc(str, ", ")
				}
				name := var_.token.string
				if var_.kind == Entity_Constant {
					str = gb_string_appendc(str, "$")
					str = gb_string_appendc(str, name)
					if !is_type_untyped(var_.type) {
						str = gb_string_appendc(str, ": ")
						str = write_type_to_string(
							str,
							var_.type,
							shorthand,
							allow_polymorphic,
						)
						if var_.Constant.value.kind != ExactValue_Invalid {
							str = gb_string_appendc(str, " = ")
							str = write_exact_value_to_string(str, var_.Constant.value)
						}
					} else {
						str = gb_string_appendc(str, " := ")
						str = write_exact_value_to_string(str, var_.Constant.value)
					}
					continue
				}
				if var_.kind == Entity_Variable {
					if (sync.atomic_load(&var_.flags) & EntityFlag_CVarArg) != 0 {
						str = gb_string_appendc(str, "#c_vararg ")
					}
					if (sync.atomic_load(&var_.flags) & EntityFlag_Ellipsis) != 0 {
						slice := base_type(var_.type)
						str = gb_string_appendc(str, "..")
						assert(var_.type.kind == Type_Slice)
						str = write_type_to_string(
							str,
							slice.Slice.elem,
							shorthand,
							allow_polymorphic,
						)
					} else {
						str = write_type_to_string(
							str,
							var_.type,
							shorthand,
							allow_polymorphic,
						)
					}
				} else {
					assert(var_.kind == Entity_TypeName)
					if var_.type.kind == Type_Generic {
						if len(var_.token.string) != 0 {
							name := var_.token.string
							str = gb_string_appendc(str, "$")
							str = gb_string_appendc(str, name)
							str = gb_string_appendc(str, ": typeid")
							if var_.type.Generic.specialized != nil {
								str = gb_string_appendc(str, "/")
								str = write_type_to_string(
									str,
									var_.type.Generic.specialized,
									shorthand,
									allow_polymorphic,
								)
							}
						} else {
							str = gb_string_appendc(str, "typeid/")
							str = write_type_to_string(
								str,
								var_.type,
								shorthand,
								allow_polymorphic,
							)
						}
					} else {
						str = gb_string_appendc(str, "$")
						str = gb_string_appendc(str, name)
						str = gb_string_appendc(str, "=")
						str = write_type_to_string(
							str,
							var_.type,
							shorthand,
							allow_polymorphic,
						)
					}
				}
			}
		}
	case Type_Proc:
		str = gb_string_appendc(str, "proc")
		if type.Proc.calling_convention != default_calling_convention() {
			str = gb_string_appendc(str, " \"")
			str = gb_string_appendc(
				str,
				string(proc_calling_convention_strings[type.Proc.calling_convention]),
			)
			str = gb_string_appendc(str, "\" ")
		}
		str = gb_string_appendc(str, "(")
		if type.Proc.params != nil {
			str = write_type_to_string(
				str,
				type.Proc.params,
				shorthand,
				allow_polymorphic,
			)
		}
		str = gb_string_appendc(str, ")")
		if type.Proc.results != nil {
			str = gb_string_appendc(str, " -> ")
			if len(type.Proc.results.Tuple.variables) > 1 {
				str = gb_string_appendc(str, "(")
			}
			str = write_type_to_string(
				str,
				type.Proc.results,
				shorthand,
				allow_polymorphic,
			)
			if len(type.Proc.results.Tuple.variables) > 1 {
				str = gb_string_appendc(str, ")")
			}
		}
	case Type_BitSet:
		str = gb_string_appendc(str, "bit_set[")
		if type.BitSet.elem == nil {
			str = gb_string_appendc(str, "<unresolved>")
		} else if is_type_enum(type.BitSet.elem) {
			str = write_type_to_string(
				str,
				type.BitSet.elem,
				shorthand,
				allow_polymorphic,
			)
		} else {
			str = gb_string_append_fmt(str, "%d", type.BitSet.lower)
			str = gb_string_append_fmt(str, "..=")
			str = gb_string_append_fmt(str, "%d", type.BitSet.upper)
		}
		if type.BitSet.underlying != nil {
			str = gb_string_appendc(str, "; ")
			str = write_type_to_string(
				str,
				type.BitSet.underlying,
				shorthand,
				allow_polymorphic,
			)
		}
		str = gb_string_appendc(str, "]")
	case Type_SimdVector:
		str = gb_string_append_fmt(str, "#simd[%d]", i32(type.SimdVector.count))
		str = write_type_to_string(
			str,
			type.SimdVector.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_Matrix:
		if type.Matrix.is_row_major {
			str = gb_string_appendc(str, "#row_major ")
		}
		str = gb_string_append_fmt(
			str,
			"matrix[%d, %d]",
			i32(type.Matrix.row_count),
			i32(type.Matrix.column_count),
		)
		str = write_type_to_string(
			str,
			type.Matrix.elem,
			shorthand,
			allow_polymorphic,
		)
	case Type_BitField:
		str = gb_string_appendc(str, "bit_field ")
		str = write_type_to_string(
			str,
			type.BitField.backing_type,
			shorthand,
			allow_polymorphic,
		)
		str = gb_string_appendc(str, " {")
		for i := 0; i < len(type.BitField.fields); i += 1 {
			f := type.BitField.fields[i]
			if i > 0 {
				str = gb_string_appendc(str, ", ")
			}
			str = gb_string_appendc(str, f.token.string)
			str = gb_string_appendc(str, ": ")
			str = write_type_to_string(str, f.type, shorthand, allow_polymorphic)
			str = gb_string_append_fmt(str, " | %d", type.BitField.bit_sizes[i])
		}
		str = gb_string_appendc(str, " }")
	}
	return str
}
type_to_string_Type_allocator :: proc(
	type: ^Type,
	allocator: Allocator,
	shorthand: bool = true,
) -> gbString {
	return write_type_to_string(gb_string_make(allocator, ""), type, shorthand)
}
type_to_string_Type :: proc(type: ^Type, shorthand: bool = true) -> gbString {
	return write_type_to_string(
		gb_string_make(heap_allocator(), ""),
		type,
		shorthand,
	)
}
type_to_string :: proc {
	type_to_string_Type_allocator,
	type_to_string_Type,
}
type_to_string_polymorphic :: proc(type: ^Type) -> gbString {
	return write_type_to_string(
		gb_string_make(heap_allocator(), ""),
		type,
		false,
		true,
	)
}
type_to_string_shorthand :: proc(type: ^Type) -> gbString {
	return type_to_string(type, true)
}
