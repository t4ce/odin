package backend

import "../checker"
import "core:sync"
import "../vendored/odin-son/bac"
import "core:strings"

lbDataImage :: struct {
	bytes:  []u8,
	relocs: [dynamic]Elf_Data_Reloc,
}

lbStaticValue :: struct {
	image:    lbDataImage,
	storage:  lbSymbol,
	is_undef: bool,
}

lb_init_data :: proc(m: ^lbModule) {
	assert(m.allocator.procedure != nil)
	m.elf_data.allocator = m.allocator
	m.global_variables.allocator = m.allocator
}

lb_register_module_globals :: proc(m: ^lbModule) {
	lb_init_data(m)
	assert(len(m.global_variables) == 0)
	info := m.info
	for decl in info.variable_init_order {
		e := sync.atomic_load(&decl.entity)
		assert(e.kind == .Entity_Variable)
		if sync.atomic_load(&e.scope.flags) & checker.ScopeFlag_File == 0 || sync.atomic_load(&e.min_dep_count) == 0 do continue
		register(m, decl)
	}

	// The wrapper and RTTI pass take these addresses outside the checked AST.
	if !checker.build_context.no_entry_point {
		e := checker.scope_lookup_current(
			info.runtime_package.scope,
			checker.string_interner_insert("args__"),
		)
		assert(e != nil)
		register(m, checker.decl_info_of_entity(e))
	}
	if !checker.build_context.no_rtti {
		e := checker.scope_lookup_current(
			info.runtime_package.scope,
			checker.string_interner_insert("type_table"),
		)
		assert(e != nil)
		register(m, checker.decl_info_of_entity(e))
	}

	register :: proc(m: ^lbModule, decl: ^checker.DeclInfo) {
		if checker.map_get(&m.values, sync.atomic_load(&decl.entity)) != nil do return
		var := new(lbGlobalVariable, m.allocator)
		var.decl = decl
		lb_create_global_variable(m, var)
		append(&m.global_variables, var)
	}
}

lb_initialize_module_data :: proc(m: ^lbModule) {
	for var in m.global_variables {
		decl := var.decl
		e := sync.atomic_load(&decl.entity)
		if e.Variable.is_foreign || decl.init_expr == nil {
			var.is_initialized = true
			continue
		}
		if !lb_global_variable_has_constant_init(e, decl) {
			lb_add_global_variable_to_initialize(m, var)
			continue
		}

		tav := checker.type_and_value_of_expr(decl.init_expr)
		if tav.value.kind != .ExactValue_Invalid {
			cc := lbConstContext {
				is_rodata    = e.Variable.is_rodata,
				link_section = e.Variable.link_section,
			}
			value := lb_const_value(m, e.type, tav.value, cc)
			lb_data_write_initializer(m, var.var, value)
		}
		var.is_initialized = true
	}
	lb_setup_type_info_data(m)
}

lb_data_image :: proc(m: ^lbModule, t: ^Type) -> lbDataImage {
	size := int(checker.type_size_of(t))
	assert(size >= 0 && u64(size) <= u64(max(u32)))
	image := lbDataImage {
		bytes = make([]u8, size, m.allocator),
	}
	image.relocs.allocator = m.allocator
	return image
}

lb_data_declare :: proc(
	m: ^lbModule,
	t: ^Type,
	name := "",
	binding: Elf_Binding = .Local,
	image: ^lbDataImage = nil,
	thread_local := false,
) -> lbSymbol {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	assert(len(m.elf_data) < int(ELF_LIBCALL_BASE))
	context.allocator = m.allocator
	// An anonymous item is named once `lb_canonical_symbols` orders it.
	assert(name != "" || binding == .Local)
	name := strings.clone(name)

	symbol := lbSymbol{.Data, u32(len(m.elf_data)), t, thread_local}
	item := Elf_Data {
		name         = name,
		binding      = binding,
		thread_local = thread_local,
	}
	if binding != .Undefined {
		item.align = int(checker.type_align_of(t))
		if image != nil {
			assert(len(image.bytes) == int(checker.type_size_of(t)))
			item.bytes = image.bytes
			item.relocs = image.relocs[:]
		} else {
			item.bytes = lb_data_image(m, t).bytes
		}
	}
	append(&m.elf_data, item)
	return symbol
}

lb_data_set_image :: proc(m: ^lbModule, symbol: lbSymbol, image: lbDataImage) {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	assert(symbol.kind == .Data)
	item := &m.elf_data[symbol.id]
	assert(item.binding != .Undefined && len(item.bytes) == len(image.bytes))
	item.bytes = image.bytes
	item.relocs = image.relocs[:]
}

lb_data_declare_image :: proc(m: ^lbModule, t: ^Type, image: lbDataImage, name := "") -> lbSymbol {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	image := image
	return lb_data_declare(m, t, name, image = &image)
}

lb_data_write_bits :: proc(
	image: ^lbDataImage,
	offset, width: int,
	bits: u128,
	endian := checker.TypeEndianKind.TypeEndian_Little,
) {
	bytes := image.bytes[offset:][:width]
	assert(width <= size_of(bits))
	for &byte, i in bytes {
		index := width - 1 - i if endian == .TypeEndian_Big else i
		byte = u8(bits >> uint(8 * index))
	}
}

lb_data_read_bits :: proc(bytes: []u8) -> u64 {
	assert(len(bytes) <= size_of(u64))
	bits: u64
	for byte, i in bytes do bits |= u64(byte) << uint(8 * i)
	return bits
}

lb_data_images_equal :: proc(item: Elf_Data, image: lbDataImage) -> bool {
	if len(item.bytes) != len(image.bytes) || len(item.relocs) != len(image.relocs) do return false
	for byte, i in item.bytes {
		if byte != image.bytes[i] do return false
	}
	for reloc, i in item.relocs {
		if reloc != image.relocs[i] do return false
	}
	return true
}

lb_data_string_backing :: proc(
	m: ^lbModule,
	bytes: []u8,
	elem: ^Type,
	custom_link_section := false,
) -> lbSymbol {
	context.allocator = m.allocator
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	cache := &m.const_strings if elem == checker.t_u8 else &m.const_string16s
	key := transmute(string)bytes
	if !custom_link_section {
		if symbol := checker.string_map_get(cache, key); symbol != nil do return symbol^
	}

	width := int(checker.type_size_of(elem))
	assert(len(bytes) % width == 0)
	symbol := lb_data_declare(
		m,
		checker.alloc_type_array(elem, i64(len(bytes) / width + 1)),
	)
	storage := m.elf_data[symbol.id].bytes
	copy(storage, bytes)
	if !custom_link_section do checker.string_map_set(cache, transmute(string)storage[:len(bytes)], symbol)
	return symbol
}

lb_data_write_string :: proc(
	m: ^lbModule,
	image: ^lbDataImage,
	offset: int,
	bytes: []u8,
	elem: ^Type,
	c_string: bool,
	custom_link_section := false,
) {
	// Empty Odin strings have a null data pointer. C strings still need the terminator.
	if len(bytes) == 0 && !c_string do return
	storage := lb_data_string_backing(m, bytes, elem, custom_link_section)
	lb_data_write_reloc(image, offset, storage)
	if !c_string {
		count := len(bytes) / int(checker.type_size_of(elem))
		lb_data_write_bits(image, offset + 8, 8, u128(count))
	}
}

lb_data_write_reloc :: proc(
	image: ^lbDataImage,
	offset: int,
	symbol: lbSymbol,
	addend: i64 = 0,
) {
	assert(symbol.type != nil)
	for &byte in image.bytes[offset:][:8] do byte = 0
	append(
		&image.relocs,
		Elf_Data_Reloc {
			offset = u32(offset),
			id = symbol.id,
			kind = symbol.kind,
			addend = addend,
		},
	)
}

lb_data_copy_image :: proc(dst: ^lbDataImage, offset: int, src: lbDataImage) {
	lb_data_copy_range(dst, offset, src, 0, len(src.bytes))
}

lb_data_copy_range :: proc(
	dst: ^lbDataImage,
	offset: int,
	src: lbDataImage,
	src_offset, size: int,
) {
	copy(dst.bytes[offset:][:size], src.bytes[src_offset:][:size])
	for reloc in src.relocs {
		start := int(reloc.offset)
		if start < src_offset || start >= src_offset + size do continue
		assert(start + 8 <= src_offset + size)
		reloc := reloc
		reloc.offset = u32(offset + start - src_offset)
		append(&dst.relocs, reloc)
	}
}

lb_static_value :: proc(
	m: ^lbModule,
	type: ^Type,
	image: lbDataImage,
) -> lbValue {
	data := new(lbStaticValue, m.allocator)
	data.image = image
	return {type = type, static_value = data}
}

lb_static_symbol :: proc(
	m: ^lbModule,
	type: ^Type,
	symbol: lbSymbol,
	addend: i64 = 0,
) -> lbValue {
	image := lb_data_image(m, type)
	assert(len(image.bytes) == 8)
	lb_data_write_reloc(&image, 0, symbol, addend)
	return lb_static_value(m, type, image)
}

lb_static_ptr_add :: proc(
	m: ^lbModule,
	ptr: lbValue,
	type: ^Type,
	offset: i64,
) -> lbValue {
	assert(ptr.static_value != nil)
	old := ptr.static_value.image
	assert(len(old.bytes) == 8)
	image := lb_data_image(m, type)
	lb_data_copy_image(&image, 0, old)
	if len(image.relocs) == 0 {
		bits := lb_data_read_bits(old.bytes) + transmute(u64)offset
		lb_data_write_bits(&image, 0, 8, u128(bits))
	} else {
		assert(len(image.relocs) == 1 && image.relocs[0].offset == 0)
		image.relocs[0].addend += offset
	}
	return lb_static_value(m, type, image)
}

lb_data_write_initializer :: proc(
	m: ^lbModule,
	symbol: lbSymbol,
	value: lbValue,
) {
	assert(value.static_value != nil)
	assert(checker.are_types_identical(symbol.type, value.type))
	lb_data_set_image(m, symbol, value.static_value.image)
}

lb_capture_static_value :: proc(p: ^lbProcedure, value: lbValue) -> lbValue {
	if value.static_value != nil do return value
	assert(lb_value_has_static_initializer(p, value))
	image := lb_data_image(p.module, value.type)
	bits := u64(bac.get_extra(&p.ir, value.node, bac.CInt).value)
	if bac.get_node(&p.ir, value.node).dt == .F32 {
		bits = u64(transmute(u32)f32(transmute(f64)bits))
	}
	lb_data_write_bits(&image, 0, len(image.bytes), u128(bits))
	return lb_static_value(p.module, value.type, image)
}

lb_data_storage :: proc(m: ^lbModule, value: lbValue) -> lbSymbol {
	lb_lock_symbols(m)
	defer lb_unlock_symbols(m)
	data := value.static_value
	assert(data != nil)
	if data.storage.type == nil {
		data.storage = lb_data_declare(m, value.type, image = &data.image)
	}
	return data.storage
}

lb_emit_symbol_addend :: proc(
	p: ^lbProcedure,
	symbol: lbSymbol,
	addend: i64,
	type: ^Type,
) -> lbValue {
	value := lb_emit_symbol_value(p, symbol)
	if addend != 0 {
		bits := lb_const_int(p, checker.t_int, addend)
		value.node = lb_retain(
			p,
			bac.add_bin_op(
				&p.ir,
				"symbol.addend",
				.Add,
				.I64,
				value.node,
				bits.node,
			),
		)
	}
	value.type = type
	return value
}

lb_materialize_static_value :: proc(
	p: ^lbProcedure,
	value: lbValue,
) -> lbValue {
	assert(value.type != nil && value.static_value != nil)
	if value.node != 0 do return value

	result := value
	image := value.static_value.image
	if lb_type_is_address(value.type) {
		symbol := lb_data_storage(p.module, value)
		result.node = lb_emit_symbol_value(p, symbol).node
		result.is_address = true
	} else if len(image.relocs) > 0 {
		assert(
			len(image.relocs) == 1 &&
			image.relocs[0].offset == 0 &&
			len(image.bytes) == 8,
		)
		reloc := image.relocs[0]
		node: bac.Node_ID
		switch reloc.kind {
		case .Data:
			global := bac.add_global(&p.ir, "global", {idx = reloc.id})
			node = bac.add_global_addr(&p.ir, "address", global)
		case .Proc:
			node = bac.add_proc_addr(&p.ir, "proc", reloc.id)
		}
		if reloc.addend != 0 {
			bits := lb_const_int(p, checker.t_int, reloc.addend)
			node = bac.add_bin_op(
				&p.ir,
				"symbol.addend",
				.Add,
				.I64,
				node,
				bits.node,
			)
		}
		result.node = lb_retain(p, node)
	} else {
		dt := lb_scalar_dt(value.type)
		bits := lb_data_read_bits(image.bytes)
		if dt == .F32 {
			bits = transmute(u64)f64(transmute(f32)u32(bits))
		}
		result.node = lb_retain(p, bac.add_c_int(&p.ir, "constant", dt, i64(bits)))
	}
	return result
}
