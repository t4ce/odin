package backend

import "../checker"
import "../vendored/odin-son/bac"
import "core:fmt"
import "core:math/big"
import "core:strings"
import "core:sync"

// Module constants may require a data symbol and relocations before a
// procedure can materialize their value.
lb_emit_const_value :: proc(
	p: ^lbProcedure,
	type: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext = LB_CONST_CONTEXT_DEFAULT,
) -> lbValue {
	if checker.is_type_untyped_nil(type) do return {type = type}
	t := checker.base_type(type)
	// Slice backing for a global initializer must outlive the startup procedure.
	allow_local := cc.allow_local && len(p.global_variables) == 0
	if allow_local &&
	   t.kind == .Type_Slice &&
	   value.kind == .ExactValue_Compound {
		cl := &value.value_compound.CompoundLit
		count := max(i64(len(cl.elems)), cl.max_count)
		if count > 0 {
			array_type := checker.alloc_type_array(t.Slice.elem, count)
			array := lb_emit_const_value(p, array_type, value, cc)
			backing := lb_add_local_generated(p, array_type, false)
			lb_addr_store(p, backing, array)
			slice := lb_add_local_generated(p, type, false)
			ptr := lb_addr_get_ptr(p, backing)
			ptr.type = checker.alloc_type_pointer(t.Slice.elem)
			lb_fill_slice(p, slice, ptr, lb_const_int(p, checker.t_int, count))
			return lb_addr_load(p, slice)
		}
	}
	if allow_local &&
	   checker.is_type_soa_struct(t) &&
	   t.Struct.soa_kind == .StructSoa_Slice &&
	   value.kind == .ExactValue_Compound {
		cl := &value.value_compound.CompoundLit
		if len(cl.elems) != 0 && cl.soa_backing != nil {
			backing_type := cl.soa_backing
			array := lb_emit_const_value(p, backing_type, value, cc)
			backing := lb_add_local_generated(p, backing_type, false)
			lb_addr_store(p, backing, array)
			slice := lb_add_local_generated(p, type, false)
			lb_fill_soa_slice(
				p,
				slice,
				lb_addr_get_ptr(p, backing),
				i64(checker.base_type(backing_type).Struct.soa_count),
			)
			return lb_addr_load(p, slice)
		}
	}
	return lb_materialize_static_value(
		p,
		lb_const_value(p.module, type, value, cc),
	)
}

lb_emit_const_nil :: proc(p: ^lbProcedure, type: ^Type) -> lbValue {
	if checker.is_type_untyped_nil(type) do return {type = type}
	return lb_materialize_static_value(p, lb_const_nil(p.module, type))
}

lb_emit_const_undef :: proc(p: ^lbProcedure, type: ^Type) -> lbValue {
	return lb_materialize_static_value(p, lb_const_undef(p.module, type))
}

lb_emit_const_address :: proc(
	p: ^lbProcedure,
	type: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext,
) -> lbAddr {
	constant := lb_const_value(p.module, type, value, cc)
	storage := lb_data_storage(p.module, constant)
	return {node = lb_emit_symbol_value(p, storage).node, type = constant.type}
}

// E6 must distinguish a relocatable address from a load of mutable data.
lb_value_has_static_initializer :: proc(
	p: ^lbProcedure,
	value: lbValue,
) -> bool {
	if value.static_value != nil do return true
	return(
		value.node != 0 &&
		!value.is_address &&
		bac.get_extra(&p.ir, value.node, bac.CInt) != nil \
	)
}

// Odin/src/llvm_backend_const.cpp at 709b1cf51.

// Lines 1–8.
lb_const_low_bits_mask :: proc(
	type: ^Type,
	bit_count: u64,
) -> checker.ExactValue {
	assert(bit_count <= 64 && checker.type_size_of(type) <= 16)
	mask := max(u64) if bit_count == 64 else (u64(1) << bit_count) - 1
	return checker.exact_value_u64(mask)
}

// Lines 10–20.
// TODO(bill): Is this correct behaviour?
lb_is_const :: proc(value: lbValue) -> bool {
	return(
		value.static_value != nil ||
		(value.type != nil && checker.is_type_untyped_nil(value.type)) \
	)
}

// Lines 22–27.
lb_is_const_or_global :: proc(value: lbValue) -> bool {
	return lb_is_const(value)
}

// Lines 30–44.
lb_is_elem_const :: proc(elem: ^checker.Ast, elem_type: ^Type) -> bool {
	if !checker.elem_type_can_be_constant(elem_type) do return false
	elem := elem.FieldValue.value if elem.kind == .Ast_FieldValue else elem
	tav := checker.type_and_value_of_expr(elem)
	assert(tav.mode != .Addressing_Invalid)
	if tav.type != nil &&
	   !checker.are_types_identical(tav.type, elem_type) &&
	   checker.check_is_assignable_to_using_subtype(tav.type, elem_type) > 0 {
		return false
	}
	return tav.value.kind != .ExactValue_Invalid
}

// Lines 47–57.
lb_is_const_nil :: proc(value: lbValue) -> bool {
	if value.type == nil do return false
	if checker.is_type_untyped_nil(value.type) do return true
	if value.static_value == nil || len(value.static_value.image.relocs) > 0 do return false
	if !checker.type_has_nil(value.type) && !lb_type_is_address(value.type) do return false
	for byte in value.static_value.image.bytes {
		if byte != 0 do return false
	}
	return true
}

// Lines 60–67.
lb_is_expr_constant_zero :: proc(expr: ^checker.Ast) -> bool {
	assert(expr != nil)
	v := checker.exact_value_to_integer(
		checker.AstTypeAndValue_value(&expr.tav)^,
	)
	return(
		v.kind == .ExactValue_Integer &&
		checker.big_int_cmp_zero(&v.value_integer) == 0 \
	)
}

// Lines 69–101.
// NOTE: an empty string has no data
lb_get_const_string :: proc(m: ^lbModule, value: lbValue) -> string {
	assert(
		value.static_value != nil &&
		checker.are_types_identical(
			checker.base_type(value.type),
			checker.t_string,
		),
	)
	image := value.static_value.image
	length := int(lb_data_read_bits(image.bytes[8:16]))
	if length == 0 do return ""
	assert(len(image.relocs) == 1)
	reloc := image.relocs[0]
	assert(reloc.offset == 0 && reloc.kind == .Data && reloc.addend >= 0)
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	return(
		transmute(string)m.elf_data[reloc.id].bytes[int(reloc.addend):][:length] \
	)
}

// Lines 351–354.
lb_const_nil :: proc(m: ^lbModule, type: ^Type) -> lbValue {
	if checker.is_type_untyped_nil(type) do return {type = type}
	type := checker.default_type(type)
	return lb_static_value(m, type, lb_data_image(m, type))
}

// Lines 356–359.
lb_const_undef :: proc(m: ^lbModule, type: ^Type) -> lbValue {
	value := lb_const_nil(m, type)
	value.static_value.is_undef = true
	return value
}

// Lines 370–372.
lb_const_string_String :: proc(m: ^lbModule, value: string) -> lbValue {
	return lb_const_value(m, checker.t_string, checker.exact_value_string(value))
}

// Lines 374–376.
lb_const_string_String16 :: proc(
	m: ^lbModule,
	value: checker.String16,
) -> lbValue {
	return lb_const_value(
		m,
		checker.t_string16,
		checker.exact_value_string16(value),
	)
}

lb_const_string :: proc {
	lb_const_string_String,
	lb_const_string_String16,
}

// Lines 379–384.
lb_const_bool :: proc(m: ^lbModule, type: ^Type, value: bool) -> lbValue {
	return lb_const_value(m, type, checker.exact_value_bool(value))
}

// Lines 410–416.
lb_is_expr_untyped_const :: proc(expr: ^checker.Ast) -> bool {
	tv := checker.type_and_value_of_expr(expr)
	return(
		checker.is_type_untyped(tv.type) &&
		tv.value.kind != .ExactValue_Invalid \
	)
}

// Lines 419–423.
lb_expr_untyped_const_to_typed :: proc(
	m: ^lbModule,
	expr: ^checker.Ast,
	t: ^Type,
) -> lbValue {
	assert(checker.is_type_typed(t))
	return lb_const_value(m, t, checker.type_and_value_of_expr(expr).value)
}

// Lines 426–466.
lb_const_source_code_location_const :: proc(
	m: ^lbModule,
	procedure_: string,
	pos: checker.TokenPos,
) -> lbValue {
	file := checker.get_file_path_string(pos.file_id)
	procedure := procedure_
	line, column := pos.line, pos.column
	switch checker.build_context.source_code_location_info {
	case .SourceCodeLocationInfo_Normal:
		file = checker.path_prefix_map_apply(file)
	case .SourceCodeLocationInfo_Obfuscated:
		file = checker.obfuscate_string(file, "F")
		procedure = checker.obfuscate_string(procedure, "P")
		line = checker.obfuscate_i32(line)
		column = checker.obfuscate_i32(column)
	case .SourceCodeLocationInfo_Filename:
		file = file[strings.last_index(file, "/") + 1:]
	case .SourceCodeLocationInfo_None:
		file, procedure = "", ""
		line, column = 0, 0
	}

	type := checker.t_source_code_location
	image := lb_data_image(m, type)
	lb_data_write_string(
		m,
		&image,
		int(checker.type_offset_of(type, 0)),
		transmute([]u8)file,
		checker.t_u8,
		false,
	)
	lb_data_write_bits(
		&image,
		int(checker.type_offset_of(type, 1)),
		4,
		u128(u32(line)),
	)
	lb_data_write_bits(
		&image,
		int(checker.type_offset_of(type, 2)),
		4,
		u128(u32(column)),
	)
	lb_data_write_string(
		m,
		&image,
		int(checker.type_offset_of(type, 3)),
		transmute([]u8)procedure,
		checker.t_u8,
		false,
	)
	return lb_static_value(m, type, image)
}

// Lines 469–472.
lb_emit_source_code_location_const_TokenPos :: proc(
	p: ^lbProcedure,
	procedure: string,
	pos: checker.TokenPos,
) -> lbValue {
	return lb_materialize_static_value(
		p,
		lb_const_source_code_location_const(p.module, procedure, pos),
	)
}

// Lines 474–484.
lb_emit_source_code_location_const_Ast :: proc(
	p: ^lbProcedure,
	node: ^checker.Ast,
) -> lbValue {
	procedure: string
	if p.entity != nil do procedure = p.entity.token.string
	pos: checker.TokenPos
	if node != nil do pos = checker.ast_token(node).pos
	return lb_emit_source_code_location_const(p, procedure, pos)
}

lb_emit_source_code_location_const :: proc {
	lb_emit_source_code_location_const_TokenPos,
	lb_emit_source_code_location_const_Ast,
}

// Lines 486–498.
lb_source_code_location_gen_name_TokenPos :: proc(
	procedure: string,
	pos: checker.TokenPos,
) -> string {
	context.allocator = checker.permanent_allocator()
	if pos.offset != 0 do return fmt.aprintf("scl$[%s%d]", procedure, pos.offset)
	return fmt.aprintf("scl$[%s%d_%d]", procedure, pos.line, pos.column)
}

// Lines 500–510.
lb_source_code_location_gen_name_Ast :: proc(
	p: ^lbProcedure,
	node: ^checker.Ast,
) -> string {
	procedure: string
	if p.entity != nil do procedure = p.entity.token.string
	pos: checker.TokenPos
	if node != nil do pos = checker.ast_token(node).pos
	return lb_source_code_location_gen_name(procedure, pos)
}

lb_source_code_location_gen_name :: proc {
	lb_source_code_location_gen_name_TokenPos,
	lb_source_code_location_gen_name_Ast,
}

// Lines 514–528.
// NOTE(bill): every polymorphic instance of a procedure produces the same location under the same name.
// Reuse it rather than letting LLVM rename the duplicate, as which instance got the new name depended
// on the order the instances were generated in.
lb_source_code_location_global_ptr :: proc(
	m: ^lbModule,
	loc: lbValue,
	name: string,
) -> lbValue {
	symbol := lb_source_code_location_global_symbol(m, loc, name)
	return lb_static_symbol(m, checker.alloc_type_pointer(loc.type), symbol)
}

// The first global with the same name and image is reused, exactly as a scan of
// all data in declaration order would find it.
lb_source_code_location_global_symbol :: proc(
	m: ^lbModule,
	loc: lbValue,
	name: string,
) -> lbSymbol {
	image := loc.static_value.image
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	context.allocator = m.allocator
	if ids, found := m.location_names[name]; found {
		for id in ids {
			if lb_data_images_equal(m.elf_data[id], image) {
				return {kind = .Data, id = id, type = loc.type}
			}
		}
	}
	storage := lb_data_declare(m, loc.type, name, image = &image)
	ids := m.location_names[m.elf_data[storage.id].name]
	append(&ids, storage.id)
	m.location_names[m.elf_data[storage.id].name] = ids
	return storage
}

// The procedure name is keyed by its storage; equal names in other buffers only
// miss the shortcut.
lbLocationKey :: struct {
	procedure_data: uintptr,
	procedure_len:  int,
	pos:            checker.TokenPos,
}

// Lines 530–533.
lb_emit_source_code_location_as_global_ptr_TokenPos :: proc(
	p: ^lbProcedure,
	procedure: string,
	pos: checker.TokenPos,
) -> lbValue {
	return lb_materialize_static_value(
		p,
		lb_const_source_code_location_as_global_ptr(p.module, procedure, pos),
	)
}

// Lines 535–538.
// The name and image only depend on the procedure and position, so a known
// location skips building both.
lb_const_source_code_location_as_global_ptr :: proc(
	m: ^lbModule,
	procedure: string,
	pos: checker.TokenPos,
) -> lbValue {
	key := lbLocationKey{uintptr(raw_data(procedure)), len(procedure), pos}
	lb_lock_symbols(m)
	symbol, found := m.location_globals[key]
	lb_unlock_symbols(m)
	if !found {
		loc := lb_const_source_code_location_const(m, procedure, pos)
		symbol = lb_source_code_location_global_symbol(
			m,
			loc,
			lb_source_code_location_gen_name(procedure, pos),
		)
		lb_lock_symbols(m)
		context.allocator = m.allocator
		m.location_globals[key] = symbol
		lb_unlock_symbols(m)
	}
	return lb_static_symbol(m, checker.alloc_type_pointer(symbol.type), symbol)
}

// Lines 540–543.
lb_emit_source_code_location_as_global_ptr_Ast :: proc(
	p: ^lbProcedure,
	node: ^checker.Ast,
) -> lbValue {
	procedure: string
	if p.entity != nil do procedure = p.entity.token.string
	pos: checker.TokenPos
	if node != nil do pos = checker.ast_token(node).pos
	return lb_emit_source_code_location_as_global_ptr_TokenPos(p, procedure, pos)
}

lb_emit_source_code_location_as_global_ptr :: proc {
	lb_emit_source_code_location_as_global_ptr_TokenPos,
	lb_emit_source_code_location_as_global_ptr_Ast,
}

// Lines 547–549.
lb_emit_source_code_location_as_global_TokenPos :: proc(
	p: ^lbProcedure,
	procedure: string,
	pos: checker.TokenPos,
) -> lbValue {
	ptr := lb_emit_source_code_location_as_global_ptr(p, procedure, pos)
	return lb_emit_load_ptr(p, ptr)
}

// Lines 551–553.
lb_emit_source_code_location_as_global_Ast :: proc(
	p: ^lbProcedure,
	node: ^checker.Ast,
) -> lbValue {
	ptr := lb_emit_source_code_location_as_global_ptr(p, node)
	return lb_emit_load_ptr(p, ptr)
}

lb_emit_source_code_location_as_global :: proc {
	lb_emit_source_code_location_as_global_TokenPos,
	lb_emit_source_code_location_as_global_Ast,
}

// Lines 706–730.
lb_is_nested_possibly_constant :: proc(
	ft: ^Type,
	sel: checker.Selection,
	elem: ^checker.Ast,
) -> bool {
	assert(!sel.indirect)
	ft := ft
	for index in sel.index {
		bt := checker.base_type(ft)
		#partial switch bt.kind {
		case .Type_Struct:
			if bt.Struct.is_raw_union do return false
			ft = bt.Struct.fields[index].type
		case .Type_Array:
			ft = bt.Array.elem
		case:
			return false
		}
	}
	return !checker.is_type_raw_union(ft) && lb_is_elem_const(elem, ft)
}

// Lines 946–958.
// A value assigned to an array is broadcast to every element, and the checker peels every array
// level before matching it, so the literal may be for a type below the immediate element type.
lb_const_value_is_broadcast :: proc(elem_type, lit_type: ^Type) -> bool {
	for elem := elem_type; elem != nil; elem = checker.base_array_type(elem) {
		if checker.are_types_identical(elem, lit_type) do return true
		if !checker.is_type_array(elem) do return false
	}
	return false
}

// Lines 1031–1040.
lb_fill_soa_slice :: proc(
	p: ^lbProcedure,
	slice: lbAddr,
	array: lbValue,
	count: i64,
) {
	type := checker.base_type(lb_addr_type(slice))
	column_count := i32(checker.soa_field_count(type))
	slice_ptr := lb_addr_get_ptr(p, slice)
	for i: i32 = 0; i < column_count; i += 1 {
		column := lb_emit_array_epi(p, lb_emit_struct_ep(p, array, i), 0)
		field := lb_emit_struct_ep(p, slice_ptr, i)
		field_type := checker.type_deref(field.type)
		lb_emit_store(
			p,
			{node = field.node, type = field_type},
			lb_emit_conv(p, column, field_type),
		)
	}
	field := lb_emit_struct_ep(p, slice_ptr, column_count)
	lb_emit_store(
		p,
		{node = field.node, type = checker.type_deref(field.type)},
		lb_const_int(p, checker.t_int, count),
	)
}

// Lines 1098–2591.
lb_const_value :: proc(
	m: ^lbModule,
	type: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext = LB_CONST_CONTEXT_DEFAULT,
) -> lbValue {
	if checker.is_type_untyped_nil(type) do return {type = type}
	type := checker.default_type(type)
	image := lb_data_image(m, type)
	lb_write_exact(m, &image, 0, type, value, cc)
	return lb_static_value(m, type, image)
}

lb_write_exact :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	type: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext,
) {
	t := checker.core_type(type)
	value := value
	for value.kind == .ExactValue_Variant &&
	    (value.variant_type == nil ||
			    checker.are_types_identical(value.variant_type, type)) {
		value = checker.AstTypeAndValue_value(&value.value_variant.tav)^
	}
	if t.kind == .Type_Union &&
	   value.variant_type != nil &&
	   !checker.are_types_identical(value.variant_type, type) {
		variant := value.variant_type
		if checker.is_type_untyped_nil(variant) do return
		if value.kind == .ExactValue_Variant do value = checker.AstTypeAndValue_value(&value.value_variant.tav)^
		lb_write_exact(m, image, offset, variant, value, cc)
		if size := checker.union_tag_size(t); size != 0 {
			tag := checker.union_variant_index_checked(t, variant)
			tag_offset := (sync.atomic_load(&t.Union.variant_block_size) + size - 1) &~ (size - 1)
			lb_data_write_bits(image, offset + int(tag_offset), int(size), u128(tag))
		}
		return
	}
	if value.kind == .ExactValue_Invalid do return
	if value.kind == .ExactValue_Compound {
		lb_write_compound(m, image, offset, type, value, cc)
		return
	}
	if t.kind == .Type_Array {
		lb_write_array_constant(m, image, offset, t, value, cc)
		return
	}
	if t.kind == .Type_SimdVector {
		elem := t.SimdVector.elem
		stride := int(checker.type_size_of(elem))
		for i in 0 ..< int(t.SimdVector.count) {
			lb_write_exact(m, image, offset + i * stride, elem, value, cc)
		}
		return
	}
	if value.kind == .ExactValue_Procedure {
		for {
			expr := checker.unparen_expr(value.value_procedure)
			assert(expr != nil)
			if expr.kind == .Ast_ProcLit {
				lb_generate_anonymous_proc_lit(m, expr)
				entity := sync.atomic_load(&expr.ProcLit.decl.entity)
				assert(entity != nil)
				symbol := lb_find_symbol_from_entity(m, entity)
				assert(symbol.kind == .Proc && symbol.type != nil)
				lb_data_write_reloc(image, offset, symbol)
				return
			}
			e := checker.entity_from_expr(expr)
			assert(e != nil)
			if e.kind != .Entity_Constant {
				symbol := lb_find_symbol_from_entity(m, e)
				if symbol.type != nil do lb_data_write_reloc(image, offset, symbol)
				return
			}
			value = e.Constant.value
			assert(value.kind == .ExactValue_Procedure)
		}
	}

	value = checker.convert_exact_value_for_type(value, t)
	width := int(checker.type_size_of(t))
	endian := checker.type_endian_kind_of(t)
	bits: u128
	#partial switch value.kind {
	case .ExactValue_Bool:
		bits = u128(value.value_bool)
	case .ExactValue_Integer:
		n := &value.value_integer
		magnitude := u128(checker.mp_get_mag_u64(n))
		if width > 8 && checker.mp_count_bits(n) > 64 {
			high, err := big.int_bitfield_extract(n, 64, 64)
			assert(err == nil)
			magnitude |= u128(high) << 64
		}
		bits = -magnitude if checker.mp_isneg(n) else magnitude
	case .ExactValue_Pointer:
		bits = u128(value.value_pointer)
	case .ExactValue_Typeid:
		bits = u128(lb_typeid(value.value_typeid))
	case .ExactValue_Float, .ExactValue_Rational:
		bits = lb_const_float_bits(checker.exact_value_to_f64(value), width)
	case .ExactValue_Complex, .ExactValue_Quaternion:
		parts: [4]checker.ExactValue
		count := 2
		if value.kind == .ExactValue_Complex {
			parts[0], parts[1] = value.value_complex.real, value.value_complex.imag
		} else {
			parts = {
				value.value_quaternion.real,
				value.value_quaternion.imag,
				value.value_quaternion.jmag,
				value.value_quaternion.kmag,
			}
			count = 4
		}
		stride := width / count
		for component, i in parts[:count] {
			lb_data_write_bits(
				image,
				offset + i * stride,
				stride,
				lb_const_float_bits(checker.exact_value_to_f64(component), stride),
			)
		}
		return
	case .ExactValue_String:
		lb_data_write_string(
			m,
			image,
			offset,
			transmute([]u8)value.value_string,
			checker.t_u8,
			checker.is_type_cstring(t),
			cc.link_section != "",
		)
		return
	case .ExactValue_String16:
		s := value.value_string16
		lb_data_write_string(
			m,
			image,
			offset,
			([^]u8)(s.text)[:2 * s.len],
			checker.t_u16,
			checker.is_type_cstring16(t),
			cc.link_section != "",
		)
		return
	case:
		fmt.panicf(
			"Cannot serialize constant %v of type %s",
			value.kind,
			strings.to_string(checker.type_to_string(type)),
		)
	}
	lb_data_write_bits(image, offset, width, bits, endian)

	lb_const_float_bits :: proc(value: f64, width: int) -> u128 {
		switch width {
		case 2:
			return u128(checker.f32_to_f16(f32(value)))
		case 4:
			return u128(transmute(u32)f32(value))
		case 8:
			return u128(transmute(u64)value)
		}
		unreachable()
	}
}

lb_write_array_constant :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	t: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext,
) {
	elem := t.Array.elem
	stride := int(checker.type_size_of(elem))
	if value.kind == .ExactValue_String &&
	   (checker.is_type_u8_array(t) ||
			   checker.is_type_u16_array(t) ||
			   checker.is_type_rune_array(t)) {
		s := value.value_string
		if stride == 1 {
			assert(i64(len(s)) <= t.Array.count)
			copy(image.bytes[offset:][:len(s)], transmute([]u8)s)
		} else if stride == 2 {
			s16 := checker.string_to_string16(m.allocator, s)
			assert(i64(s16.len) <= t.Array.count)
			copy(image.bytes[offset:][:2 * s16.len], ([^]u8)(s16.text)[:2 * s16.len])
		} else {
			i := 0
			for r in s {
				assert(i64(i) < t.Array.count)
				lb_data_write_bits(image, offset + i * stride, stride, u128(r))
				i += 1
			}
		}
		return
	}
	if value.kind == .ExactValue_String16 && checker.is_type_u16_array(t) {
		s := value.value_string16
		assert(stride == 2 && i64(s.len) <= t.Array.count)
		copy(image.bytes[offset:][:2 * s.len], ([^]u8)(s.text)[:2 * s.len])
		return
	}
	for i in 0 ..< int(t.Array.count) {
		lb_write_exact(m, image, offset + i * stride, elem, value, cc)
	}
}

lb_write_compound :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	type: ^Type,
	value: checker.ExactValue,
	cc: lbConstContext,
) {
	assert(value.value_compound.kind == .Ast_CompoundLit)
	t := checker.base_type(type)
	cl := &value.value_compound.CompoundLit
	if len(cl.elems) == 0 do return
	literal_type := checker.type_of_expr(value.value_compound)
	if literal_type != nil &&
	   !checker.are_types_identical(literal_type, type) &&
	   checker.check_is_assignable_to_using_subtype(literal_type, type) > 0 {
		sel: checker.Selection
		sel.index.allocator = context.temp_allocator
		found := checker.lookup_subtype_polymorphic_selection(
			type,
			literal_type,
			&sel,
		)
		assert(found && sel.entity != nil)
		if sel.indirect {
			checker.error(
				value.value_compound,
				"Cannot convert the constant '%s' to '%s' at compile time, its 'using' field '%s' is reached through a pointer",
				strings.to_string(checker.type_to_string(literal_type)),
				strings.to_string(checker.type_to_string(type)),
				sel.entity.token.string,
			)
			return
		}
		src := lb_const_value(m, literal_type, value, cc)
		src_offset: i64
		for i in sel.index do src_offset += checker.type_offset_of(literal_type, i64(i), &literal_type)
		lb_data_copy_range(
			image,
			offset,
			src.static_value.image,
			int(src_offset),
			int(checker.type_size_of(type)),
		)
		return
	}
	if t.kind == .Type_Array {
		if literal_type != nil &&
		   lb_const_value_is_broadcast(t.Array.elem, literal_type) {
			lb_write_array_constant(m, image, offset, t, value, cc)
			return
		}
	}
	if t.kind == .Type_BitSet {
		bits: u128
		for elem in cl.elems {
			tav := checker.type_and_value_of_expr(elem)
			if tav.mode == .Addressing_Constant {
				index := checker.exact_value_to_i64(tav.value) - t.BitSet.lower
				assert(0 <= index && index < 128)
				bits |= u128(1) << u64(index)
			}
		}
		lb_data_write_bits(
			image,
			offset,
			int(checker.type_size_of(t)),
			bits,
			checker.type_endian_kind_of(checker.bit_set_to_int(t)),
		)
		return
	}
	if t.kind == .Type_Slice {
		count := max(i64(len(cl.elems)), cl.max_count)
		array_type := checker.alloc_type_array(t.Slice.elem, count)
		backing := lb_const_value(m, array_type, value, cc)
		lb_data_write_reloc(image, offset, lb_data_storage(m, backing))
		lb_data_write_bits(image, offset + 8, 8, u128(count))
		return
	}
	if t.kind == .Type_BitField {
		lb_write_bitfield_compound(m, image, offset, t, cl, cc)
		return
	}
	if checker.is_type_soa_struct(t) {
		lb_write_soa_compound(m, image, offset, t, cl, cc)
		return
	}

	array_elem: ^Type
	array_count, index_base: i64
	#partial switch t.kind {
	case .Type_Array:
		array_elem, array_count = t.Array.elem, t.Array.count
	case .Type_EnumeratedArray:
		array_elem, array_count = t.EnumeratedArray.elem, t.EnumeratedArray.count
		index_base = checker.exact_value_to_i64(t.EnumeratedArray.min_value^)
	case .Type_SimdVector:
		array_elem, array_count = t.SimdVector.elem, t.SimdVector.count
	case .Type_Matrix:
		array_elem, array_count =
			t.Matrix.elem, t.Matrix.row_count * t.Matrix.column_count
	case .Type_FixedCapacityDynamicArray:
		array_elem, array_count =
			t.FixedCapacityDynamicArray.elem, t.FixedCapacityDynamicArray.capacity
	}
	if array_elem != nil {
		stride := checker.type_size_of(array_elem)
		count: i64
		position: i64
		for elem in cl.elems {
			expr, lo, hi := lb_const_array_entry(elem, position, index_base)
			tav := checker.type_and_value_of_expr(expr)
			if elem.kind != .Ast_FieldValue {
				if checker.is_type_tuple(tav.type) do hi = lo + i64(len(tav.type.Tuple.variables))
				position = hi
			}
			assert(0 <= lo && lo <= hi && hi <= array_count)
			count = max(count, hi)
			if tav.value.kind == .ExactValue_Invalid do continue
			for index in lo ..< hi {
				index := index
				if t.kind == .Type_Matrix do index = checker.matrix_row_major_index_to_offset(t, index)
				lb_write_exact(
					m,
					image,
					offset + int(index * stride),
					array_elem,
					tav.value,
					cc,
				)
			}
		}
		if t.kind == .Type_FixedCapacityDynamicArray {
			len_type: ^Type
			len_offset := checker.type_offset_of(t, 1, &len_type)
			lb_data_write_bits(
				image,
				offset + int(len_offset),
				int(checker.type_size_of(len_type)),
				u128(count),
			)
		}
		return
	}

	if checker.is_type_any(t) {
		fields := [2]^Type{checker.t_rawptr, checker.t_typeid}
		for elem, i in cl.elems {
			elem, index := elem, i
			if elem.kind == .Ast_FieldValue {
				fv := &elem.FieldValue
				index = 1 if checker.ast_token(fv.field).string == "id" else 0
				elem = fv.value
			}
			tav := checker.type_and_value_of_expr(elem)
			if tav.value.kind != .ExactValue_Invalid {
				lb_write_exact(
					m,
					image,
					offset + 8 * index,
					fields[index],
					tav.value,
					cc,
				)
			}
		}
		return
	}
	assert(t.kind == .Type_Struct)
	for elem, i in cl.elems {
		elem := elem
		field_offset := i64(0)
		field_type: ^Type
		if elem.kind == .Ast_FieldValue {
			name := checker.ast_token(elem.FieldValue.field).string
			sel := checker.lookup_field(
				t,
				checker.string_interner_insert(name),
				false,
			)
			assert(sel.entity != nil && !sel.indirect)
			field_type = t
			holder: ^Type
			for index in sel.index {
				// A field promoted out of a `using` bit_field has no byte offset.
				if bf := checker.base_type(field_type); bf.kind == .Type_BitField {
					holder = bf
					break
				}
				field_offset += checker.type_offset_of(
					field_type,
					i64(index),
					&field_type,
				)
			}
			elem = elem.FieldValue.value
			if holder != nil {
				tav := checker.type_and_value_of_expr(elem)
				if tav.mode == .Addressing_Constant {
					lb_write_bitfield_value(
						m,
						image,
						offset + int(field_offset),
						holder,
						int(sel.index[len(sel.index) - 1]),
						tav.value,
						cc,
					)
				}
				continue
			}
		} else {
			field_offset = checker.type_offset_of(t, i64(i), &field_type)
		}
		tav := checker.type_and_value_of_expr(elem)
		// The literal lowerer stores dynamic elements separately.
		if tav.value.kind != .ExactValue_Invalid do lb_write_exact(m, image, offset + int(field_offset), field_type, tav.value, cc)
	}
}

lb_const_array_entry :: proc(
	elem: ^checker.Ast,
	position, index_base: i64,
) -> (
	expr: ^checker.Ast,
	lo, hi: i64,
) {
	if elem.kind != .Ast_FieldValue do return elem, position, position + 1
	field := elem.FieldValue.field
	expr = elem.FieldValue.value
	if checker.is_ast_range(field) {
		range := &field.BinaryExpr
		lo =
			checker.exact_value_to_i64(
				checker.type_and_value_of_expr(range.left).value,
			) -
			index_base
		hi =
			checker.exact_value_to_i64(
				checker.type_and_value_of_expr(range.right).value,
			) -
			index_base
		if range.op.kind != .Token_RangeHalf do hi += 1
	} else {
		lo =
			checker.exact_value_to_i64(checker.type_and_value_of_expr(field).value) -
			index_base
		hi = lo + 1
	}
	return
}

lb_write_bitfield_compound :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	t: ^Type,
	cl: ^checker.AstCompoundLit,
	cc: lbConstContext,
) {
	for elem in cl.elems {
		assert(elem.kind == .Ast_FieldValue)
		name := checker.ast_token(elem.FieldValue.field).string
		sel := checker.lookup_field(t, checker.string_interner_insert(name), false)
		assert(sel.entity != nil && sel.is_bit_field && len(sel.index) == 1)
		tav := checker.type_and_value_of_expr(elem.FieldValue.value)
		if tav.mode != .Addressing_Constant do continue
		lb_write_bitfield_value(
			m,
			image,
			offset,
			t,
			int(sel.index[0]),
			tav.value,
			cc,
		)
	}
}

lb_write_bitfield_value :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	t: ^Type,
	index: int,
	value: checker.ExactValue,
	cc: lbConstContext,
) {
	backing := checker.core_type(t.BitField.backing_type)
	word := backing.Array.elem if backing.kind == .Type_Array else backing
	word_size := int(checker.type_size_of(word))
	big_endian := checker.type_endian_kind_of(word) == .TypeEndian_Big
	field_type := t.BitField.fields[index].type
	field := lb_const_value(m, field_type, value, cc)
	bytes := field.static_value.image.bytes
	field_big_endian :=
		checker.type_endian_kind_of(field_type) == .TypeEndian_Big
	for bit in 0 ..< int(t.BitField.bit_sizes[index]) {
		src := bit / 8
		if field_big_endian do src = len(bytes) - 1 - src
		if bytes[src] & (u8(1) << uint(bit % 8)) == 0 do continue
		dst_bit := int(t.BitField.bit_offsets[index]) + bit
		dst := dst_bit / 8
		if big_endian do dst = (dst / word_size + 1) * word_size - 1 - dst % word_size
		image.bytes[offset + dst] |= u8(1) << uint(dst_bit % 8)
	}
}

lb_write_soa_compound :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	t: ^Type,
	cl: ^checker.AstCompoundLit,
	cc: lbConstContext,
) {
	count := i64(t.Struct.soa_count)
	storage := t
	if t.Struct.soa_kind == .StructSoa_Slice {
		if cl.soa_backing == nil do return
		storage = checker.base_type(cl.soa_backing)
		count = i64(storage.Struct.soa_count)
	}
	assert(storage.Struct.soa_kind == .StructSoa_Fixed)
	backing: lbDataImage
	target := image
	base_offset := offset
	if storage != t {
		backing = lb_data_image(m, storage)
		target = &backing
		base_offset = 0
	}
	columns := checker.soa_field_count(storage)
	for elem, i in cl.elems {
		expr, lo, hi := lb_const_array_entry(elem, i64(i), 0)
		assert(0 <= lo && lo <= hi && hi <= count)
		tav := checker.type_and_value_of_expr(expr)
		if tav.value.kind == .ExactValue_Invalid do continue
		elem_type := t.Struct.soa_elem
		value := lb_const_value(m, elem_type, tav.value, cc)
		for index in lo ..< hi {
			for column in 0 ..< int(columns) {
				col_type := storage.Struct.fields[column].type
				field_type := checker.base_type(col_type).Array.elem
				src_offset := column_offset(elem_type, i32(column))
				size := checker.type_size_of(field_type)
				dst_offset :=
					checker.type_offset_of(storage, i64(column)) + index * size
				lb_data_copy_range(
					target,
					base_offset + int(dst_offset),
					value.static_value.image,
					int(src_offset),
					int(size),
				)
			}
		}
	}
	if storage != t {
		symbol := lb_data_declare_image(m, storage, backing)
		for column in 0 ..< int(columns) {
			lb_data_write_reloc(
				image,
				offset + int(checker.type_offset_of(t, i64(column))),
				symbol,
				checker.type_offset_of(storage, i64(column)),
			)
		}
		lb_data_write_bits(
			image,
			offset + int(checker.type_offset_of(t, i64(columns))),
			8,
			u128(count),
		)
	}

	column_offset :: proc(elem: ^Type, column: i32) -> i64 {
		offset: i64
		column := column
		elem := checker.base_type(elem)
		for {
			if elem.kind == .Type_Array do return offset + checker.type_offset_of(elem, i64(column))
			i := checker.soa_split_column_field(elem, &column)
			offset += checker.type_offset_of(elem, i64(i))
			field := elem.Struct.fields[i]
			if !checker.is_soa_split_field(field) do return offset
			elem = checker.base_type(field.type)
		}
	}
}
