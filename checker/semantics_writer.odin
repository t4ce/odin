package checker

import "../host"
import "core:fmt"
import "core:strings"
import "core:sync"

// `-export-semantics`: what each identifier of the exported files refers to, for editors and other tools
//
// {
//     "version":  1,
//     "files":    [path, ...],
//     "types":    [type, ...],
//     "entities": [{"name", "kind", "pkg", "file", "offset", "type", "value"?, "size"?, "align"?, "fields"?, "attributes"?}, ...],
//     "exported": [{"file", "uses": [offset, entity, ...], "definitions": [offset, entity, ...], "inactive": [from, to, ...]}, ...],
// }
//
// `file`, `type`, and `entity` are indices into their tables, -1 when there is none, and offsets are in bytes
//
// `attributes` are the ones written on the entity's own declaration, in order: [{"name", "value"?}, ...].
// A `value` is its expression as text. Attributes of an enclosing `foreign` block are not included.
//
// The copies of a declaration made by each instantiation of a generic are one entity, keeping only what they agree on,
// otherwise the generic's own type, if any, and no value or layout

sw_bytes :: proc(w: ^SemanticsWriter, data: rawptr, len: int) {
	append(&w.buf, ..(cast([^]u8)data)[:len])
}

sw_cbor_head :: proc(w: ^SemanticsWriter, major: CborMajor, value: u64) {
	head: [9]u8
	size := 0
	if value < 24 {
		head[0] = u8((u64(major) << 5) | value)
	} else if value <= 0xff {
		head[0] = u8((u64(major) << 5) | 24)
		size = 1
	} else if value <= 0xffff {
		head[0] = u8((u64(major) << 5) | 25)
		size = 2
	} else if value <= 0xffffffff {
		head[0] = u8((u64(major) << 5) | 26)
		size = 4
	} else {
		head[0] = u8((u64(major) << 5) | 27)
		size = 8
	}
	for i in 0 ..< size {
		head[1 + i] = u8(value >> uint(8 * (size - 1 - i)))
	}
	sw_bytes(w, &head[0], 1 + size)
}

sw_json_value :: proc(w: ^SemanticsWriter) {
	if w.after_key {
		w.after_key = false
		return
	}
	if len(w.items) > 0 {
		index := len(w.items) - 1
		old := w.items[index]
		w.items[index] += 1
		if old > 0 {
			sw_bytes(w, raw_data(string(",")), 1)
		}
	}
}

sw_open :: proc(
	w: ^SemanticsWriter,
	cbor_major: CborMajor,
	open: u8,
	count: int,
) {
	#partial switch w.format {
	case SemanticsFormat_Json:
		sw_json_value(w)
		open := open
		sw_bytes(w, &open, 1)
		append(&w.items, 0)
	case SemanticsFormat_Cbor:
		sw_cbor_head(w, cbor_major, u64(count))
	case:
		fmt.panicf("Unhandled SemanticsFormat %d", i32(w.format))
	}
}

sw_close :: proc(w: ^SemanticsWriter, close: u8) {
	#partial switch w.format {
	case SemanticsFormat_Json:
		pop(&w.items)
		close := close
		sw_bytes(w, &close, 1)
	case SemanticsFormat_Cbor:
	case:
		fmt.panicf("Unhandled SemanticsFormat %d", i32(w.format))
	}
}

sw_map :: proc(w: ^SemanticsWriter, count: int) {
	sw_open(w, CborMajor_Map, '{', count)
}

sw_map_end :: proc(w: ^SemanticsWriter) {
	sw_close(w, '}')
}

sw_array :: proc(w: ^SemanticsWriter, count: int) {
	sw_open(w, CborMajor_Array, '[', count)
}

sw_array_end :: proc(w: ^SemanticsWriter) {
	sw_close(w, ']')
}

sw_string :: proc(w: ^SemanticsWriter, s: string) {
	#partial switch w.format {
	case SemanticsFormat_Json:
		sw_json_value(w)
		sw_bytes(w, raw_data(string("\"")), 1)
		run := 0
		for i in 0 ..< len(s) {
			c := s[i]
			if c >= 0x20 && c != '"' && c != '\\' {
				continue
			}
			sw_bytes(w, raw_data(s[run:]), i - run)
			run = i + 1
			switch c {
			case '"':
				sw_bytes(w, raw_data(string("\\\"")), 2)
			case '\\':
				sw_bytes(w, raw_data(string("\\\\")), 2)
			case '\n':
				sw_bytes(w, raw_data(string("\\n")), 2)
			case '\r':
				sw_bytes(w, raw_data(string("\\r")), 2)
			case '\t':
				sw_bytes(w, raw_data(string("\\t")), 2)
			case:
				escape: [8]u8
				digits := "0123456789abcdef"
				escape[0] = '\\'
				escape[1] = 'u'
				escape[2] = '0'
				escape[3] = '0'
				escape[4] = digits[c >> 4]
				escape[5] = digits[c & 15]
				sw_bytes(w, &escape[0], 6)
			}
		}
		sw_bytes(w, raw_data(s[run:]), len(s) - run)
		sw_bytes(w, raw_data(string("\"")), 1)
	case SemanticsFormat_Cbor:
		sw_cbor_head(w, CborMajor_Text, u64(len(s)))
		sw_bytes(w, raw_data(s), len(s))
	case:
		fmt.panicf("Unhandled SemanticsFormat %d", i32(w.format))
	}
}

sw_key :: proc(w: ^SemanticsWriter, key: cstring) {
	sw_string(w, string(key))
	#partial switch w.format {
	case SemanticsFormat_Json:
		sw_bytes(w, raw_data(string(":")), 1)
		w.after_key = true
	case SemanticsFormat_Cbor:
	case:
		fmt.panicf("Unhandled SemanticsFormat %d", i32(w.format))
	}
}

sw_int :: proc(w: ^SemanticsWriter, value: i64) {
	#partial switch w.format {
	case SemanticsFormat_Json:
		sw_json_value(w)
		digits: [32]u8
		s := fmt.bprintf(digits[:], "%d", value)
		sw_bytes(w, raw_data(s), len(s))
	case SemanticsFormat_Cbor:
		if value >= 0 {
			sw_cbor_head(w, CborMajor_Unsigned, u64(value))
		} else {
			sw_cbor_head(w, CborMajor_Negative, u64(-1 - value))
		}
	case:
		fmt.panicf("Unhandled SemanticsFormat %d", i32(w.format))
	}
}

semantics_range_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := cast(^SemanticsRange)a
	y := cast(^SemanticsRange)b
	if x.file != y.file {return x.file < y.file ? -1 : +1}
	if x.from != y.from {return x.from < y.from ? -1 : +1}
	return 0
}

semantics_file_id_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	return i32(
		strings.compare(
			get_file_path_string((cast(^i32)a)^),
			get_file_path_string((cast(^i32)b)^),
		),
	)
}

semantics_entity_position_cmp :: proc(
	x: ^SemanticsEntity,
	y: ^SemanticsEntity,
) -> int {
	if x.file_rank != y.file_rank {return x.file_rank < y.file_rank ? -1 : +1}
	if x.offset != y.offset {return x.offset < y.offset ? -1 : +1}
	if x.kind != y.kind {return x.kind < y.kind ? -1 : +1}
	return strings.compare(x.e.token.string, y.e.token.string)
}

semantics_entity_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := cast(^SemanticsEntity)a
	y := cast(^SemanticsEntity)b
	c := semantics_entity_position_cmp(x, y)
	if c != 0 {return i32(c)}
	return i32(strings.compare(x.type, y.type))
}

semantics_entity_kind :: proc(e: ^Entity) -> cstring {
	#partial switch e.kind {
	case Entity_Constant:
		return "Constant"
	case Entity_Variable:
		if sync.atomic_load(&e.flags) & EntityFlag_Field != 0 {return "Field"}
		if sync.atomic_load(&e.flags) & EntityFlag_Param != 0 {return "Parameter"}
		return "Variable"
	case Entity_TypeName:
		return "Type"
	case Entity_Procedure:
		return "Procedure"
	case Entity_ProcGroup:
		return "Group"
	case Entity_Builtin:
		return "Builtin"
	case Entity_ImportName:
		return "Import"
	case Entity_LibraryName:
		return "Library"
	case Entity_Nil:
		return "Nil"
	case Entity_Label:
		return "Label"
	case Entity_AsmTemplate:
		return "Asm"
	}
	return "Invalid"
}

semantics_has_layout :: proc(e: ^Entity) -> bool {
	if e.kind != Entity_TypeName || e.type == nil || e.type == t_invalid {
		return false
	}
	bt := base_type(e.type)
	if bt == nil || bt == t_invalid || is_type_polymorphic(e.type) {
		return false
	}
	#partial switch bt.kind {
	case Type_Struct:
		return bt.Struct.soa_kind == StructSoa_None
	case Type_Union,
	     Type_Enum,
	     Type_BitSet,
	     Type_BitField,
	     Type_Array,
	     Type_Matrix:
		return true
	}
	return false
}

semantics_details :: proc(e: ^Entity) -> SemanticsDetails {
	d: SemanticsDetails
	if e.kind == Entity_Constant && e.Constant.value.kind != ExactValue_Invalid {
		d.value = strings.to_string(exact_value_to_string(e.Constant.value))
	}
	if semantics_has_layout(e) {
		bt := base_type(e.type)
		d.has_layout = true
		d.size = type_size_of(e.type)
		d.align = type_align_of(e.type)
		if bt.kind == Type_Struct && bt.Struct.offsets != nil {
			d.fields = bt
		}
	}
	return d
}

semantics_same_details :: proc(
	x: ^SemanticsDetails,
	y: ^SemanticsDetails,
) -> bool {
	if x.value != y.value ||
	   x.has_layout != y.has_layout ||
	   x.size != y.size ||
	   x.align != y.align {
		return false
	}
	if x.fields == nil || y.fields == nil {
		return x.fields == y.fields
	}
	if len(x.fields.Struct.fields) != len(y.fields.Struct.fields) {
		return false
	}
	for i in 0 ..< len(x.fields.Struct.fields) {
		if x.fields.Struct.fields[i].token.string !=
			   y.fields.Struct.fields[i].token.string ||
		   x.fields.Struct.offsets[i] != y.fields.Struct.offsets[i] {
			return false
		}
	}
	return true
}

semantics_declared_entity :: proc(e: ^Entity) -> ^Entity {
	if e.kind == Entity_Procedure &&
	   e.Procedure.generated_from_polymorphic &&
	   e.decl_info != nil &&
	   e.decl_info.proc_.para_poly_original != nil {
		return e.decl_info.proc_.para_poly_original
	}
	return e
}

semantics_attributes :: proc(
	e: ^Entity,
	without_decl: ^PtrMap(^Entity, ^[dynamic]^Ast),
) -> ^[dynamic]^Ast {
	attributes: ^[dynamic]^Ast
	found := map_get(without_decl, e)
	if found != nil {
		attributes = found^
	} else if d := semantics_declared_entity(e).decl_info; d != nil {
		attributes = &d.attributes
	}
	if attributes == nil || len(attributes^) == 0 {
		return nil
	}
	return attributes
}

semantics_attribute_elems :: proc(
	elems: ^[dynamic]SemanticsAttribute,
	attributes: ^[dynamic]^Ast,
) {
	clear(elems)
	if attributes == nil {
		return
	}
	for i := len(attributes^) - 1; i >= 0; i -= 1 {
		attr := attributes^[i]
		if attr.kind != Ast_Attribute {
			continue
		}
		for elem in attr.Attribute.elems {
			a: SemanticsAttribute
			field := elem
			if elem.kind == Ast_FieldValue {
				field = elem.FieldValue.field
				a.value = elem.FieldValue.value
			}
			if field.kind == Ast_Ident {
				a.name = field.Ident.token.string
			} else if field.kind == Ast_Implicit {
				a.name = field.Implicit.string
			}
			if len(a.name) > 0 {
				append(elems, a)
			}
		}
	}
}

semantics_type_strings :: proc(items: [^]SemanticsEntity, count: int) {
	for i in 0 ..< count {
		e := items[i].e
		type := semantics_declared_entity(e).type
		if e.kind == Entity_TypeName && type != nil {
			type = base_type(type)
		}
		if type != nil && type != t_invalid {
			items[i].type = strings.to_string(
				type_to_string(type, permanent_allocator()),
			)
		}
	}
}

semantics_file_exported :: proc(exported: ^[]bool, file_id: i32) -> bool {
	return file_id > 0 && int(file_id) < len(exported^) && exported^[file_id]
}

export_semantics :: proc(c: ^Checker) {
	info := &c.info

	idents := make([dynamic]SemanticIdent, heap_allocator())
	whens := make([dynamic]SemanticWhen, heap_allocator())
	attributes := make([dynamic]SemanticAttributes, heap_allocator())
	defer delete(idents)
	defer delete(whens)
	defer delete(attributes)

	per_thread_array_gather(&info.semantic_ident_queue, &idents)
	per_thread_array_gather(&info.semantic_when_queue, &whens)
	per_thread_array_gather(&info.semantic_attributes_queue, &attributes)

	attributes_without_decl: PtrMap(^Entity, ^[dynamic]^Ast)
	map_init(&attributes_without_decl)
	defer map_destroy(&attributes_without_decl)
	for sa in attributes {
		map_set(&attributes_without_decl, sa.entity, sa.attributes)
	}

	exported := make([dynamic]bool, len(global_files), heap_allocator())
	defer delete(exported)
	exported_slice := exported[:]
	for pkg in c.parser.packages {
		for f in pkg.files {
			if f.id <= 0 || int(f.id) >= len(exported) {
				continue
			}
			if len(build_context.export_semantics_for) == 0 {
				exported[f.id] = pkg.kind == Package_Init || pkg.is_extra
				continue
			}
			for path in build_context.export_semantics_for {
				if overlay_path_eq(path, f.fullpath) {
					exported[f.id] = true
				}
			}
		}
	}

	file_index := make([dynamic]i32, len(global_files), heap_allocator())
	files := make([dynamic]i32, heap_allocator())
	defer delete(file_index)
	defer delete(files)

	for i in 0 ..< len(file_index) {
		file_index[i] = -1
		if exported[i] {
			append(&files, i32(i))
		}
	}
	gb_sort(raw_data(files), len(files), size_of(i32), semantics_file_id_cmp)
	exported_count := len(files)
	for i in 0 ..< len(files) {
		file_index[files[i]] = i32(i)
	}

	entity_index: PtrMap(^Entity, i32)
	map_init(&entity_index, 1024)
	defer map_destroy(&entity_index)

	entities := make([dynamic]SemanticsEntity, heap_allocator())
	exported_idents := make(
		[dynamic]SemanticsIdent,
		0,
		len(idents),
		heap_allocator(),
	)
	defer delete(entities)
	defer delete(exported_idents)

	for si in idents {
		e := si.entity
		if !semantics_file_exported(&exported_slice, si.file_id) ||
		   e == nil ||
		   e.kind == Entity_Invalid {
			continue
		}
		index := i32(len(entities))
		if found := map_get(&entity_index, e); found != nil {
			index = found^
		} else {
			map_set(&entity_index, e, index)
			se: SemanticsEntity
			se.e = e
			se.kind = e.kind
			se.file_rank = -1
			se.offset = e.token.pos.offset
			se.index = index
			if e.token.flags & u8(TokenFlag_Synthesized) == 0 &&
			   e.token.pos.file_id > 0 &&
			   int(e.token.pos.file_id) < len(file_index) {
				se.file_id = e.token.pos.file_id
			}
			append(&entities, se)
		}
		ident: SemanticsIdent
		ident.file = file_index[si.file_id]
		ident.offset = si.offset
		ident.entity = index
		ident.definition = si.definition
		append(&exported_idents, ident)
	}

	thread_pool_for_chunks(
		raw_data(entities),
		len(entities),
		256,
		semantics_type_strings,
	)

	{ 	// rank the entities' files by path
		file_rank := make([dynamic]i32, len(global_files), heap_allocator())
		ranked := make([dynamic]i32, heap_allocator())
		defer delete(file_rank)
		defer delete(ranked)
		for se in entities {
			if se.file_id > 0 && file_rank[se.file_id] == 0 {
				file_rank[se.file_id] = 1
				append(&ranked, se.file_id)
			}
		}
		gb_sort(raw_data(ranked), len(ranked), size_of(i32), semantics_file_id_cmp)
		for i in 0 ..< len(ranked) {
			file_rank[ranked[i]] = i32(i)
		}
		for &se in entities {
			if se.file_id > 0 {
				se.file_rank = file_rank[se.file_id]
			}
		}
	}
	gb_sort(
		raw_data(entities),
		len(entities),
		size_of(SemanticsEntity),
		semantics_entity_cmp,
	)

	type_index: StringMap(i32)
	string_map_init(&type_index)
	defer string_map_destroy(&type_index)
	types := make([dynamic]string, heap_allocator())
	unique := make([dynamic]SemanticsEntity, heap_allocator())
	remap := make([dynamic]i32, len(entities), heap_allocator())
	defer delete(types)
	defer delete(unique)
	defer delete(remap)

	for i := 0; i < len(entities); {
		end := i + 1
		for end < len(entities) &&
		    semantics_entity_position_cmp(&entities[i], &entities[end]) == 0 {
			end += 1
		}
		u := entities[i]
		u.type_index = -1
		type := u.type
		if type != entities[end - 1].type {
			type = ""
			for j := i; j < end; j += 1 {
				if is_type_polymorphic(entities[j].e.type) {
					type = entities[j].type
					break
				}
			}
		}
		if end - i > 1 {
			details := semantics_details(u.e)
			for j := i + 1; j < end && !u.varies; j += 1 {
				other := semantics_details(entities[j].e)
				u.varies = !semantics_same_details(&details, &other)
			}
		}
		for j := i; j < end && u.attributes == nil; j += 1 {
			u.attributes = semantics_attributes(
				entities[j].e,
				&attributes_without_decl,
			)
		}
		if u.file_id > 0 && file_index[u.file_id] < 0 {
			file_index[u.file_id] = i32(len(files))
			append(&files, u.file_id)
		}
		if len(type) > 0 {
			if found := string_map_get(&type_index, type); found != nil {
				u.type_index = found^
			} else {
				u.type_index = i32(len(types))
				string_map_set(&type_index, type, u.type_index)
				append(&types, type)
			}
		}
		for j := i; j < end; j += 1 {
			remap[entities[j].index] = i32(len(unique))
		}
		append(&unique, u)
		i = end
	}

	file_starts := make([dynamic]int, exported_count + 1, heap_allocator())
	keys := make([dynamic]u64, len(exported_idents), heap_allocator())
	temp := make([dynamic]u64, len(exported_idents), heap_allocator())
	defer delete(file_starts)
	defer delete(keys)
	defer delete(temp)
	for x in exported_idents {
		file_starts[x.file + 1] += 1
	}
	for i in 0 ..< exported_count {
		file_starts[i + 1] += file_starts[i]
	}
	{
		next := make([dynamic]int, exported_count, heap_allocator())
		defer delete(next)
		for i in 0 ..< exported_count {
			next[i] = file_starts[i]
		}
		for x in exported_idents {
			key := (u64(x.offset) << 32) | u64(remap[x.entity])
			if x.definition {
				key |= SEMANTICS_KEY_DEFINITION
			}
			index := next[x.file]
			next[x.file] += 1
			keys[index] = key
		}
	}
	for i in 0 ..< exported_count {
		start := file_starts[i]
		gb_radix_sort_u64(
			raw_data(keys[start:]),
			raw_data(temp[start:]),
			file_starts[i + 1] - start,
		)
	}

	when_taken: PtrMap(^AstWhenStmt, u8)
	map_init(&when_taken, 64)
	defer map_destroy(&when_taken)
	for sw in whens {
		taken: u8
		if found := map_get(&when_taken, sw.ws); found != nil {
			taken = found^
		}
		if sw.taken {
			taken |= 1
		} else {
			taken |= 2
		}
		map_set(&when_taken, sw.ws, taken)
	}

	inactive := make([dynamic]SemanticsRange, heap_allocator())
	defer delete(inactive)
	for entry in when_taken.entries {
		ws := entry.key
		branches := [2]^Ast{ws.body, ws.else_stmt}
		branch_taken := [2]bool{entry.value & 1 != 0, entry.value & 2 != 0}
		for i in 0 ..< 2 {
			if branches[i] == nil || branch_taken[i] {
				continue
			}
			from := ast_token(branches[i]).pos
			to := ast_end_pos(branches[i])
			if semantics_file_exported(&exported_slice, from.file_id) {
				append(
					&inactive,
					SemanticsRange{file_index[from.file_id], from.offset, to.offset},
				)
			}
		}
	}
	gb_sort(
		raw_data(inactive),
		len(inactive),
		size_of(SemanticsRange),
		semantics_range_cmp,
	)

	w: SemanticsWriter
	w.format = build_context.export_semantics_format
	w.buf = make([dynamic]u8, 0, 1 << 20, heap_allocator())
	w.items = make([dynamic]i32, heap_allocator())
	defer delete(w.buf)
	defer delete(w.items)

	sw_map(&w, 5)
	sw_key(&w, "version")
	sw_int(&w, SEMANTICS_VERSION)

	sw_key(&w, "files")
	sw_array(&w, len(files))
	for file_id in files {
		sw_string(&w, get_file_path_string(file_id))
	}
	sw_array_end(&w)

	sw_key(&w, "types")
	sw_array(&w, len(types))
	for type in types {
		sw_string(&w, type)
	}
	sw_array_end(&w)

	sw_key(&w, "entities")
	sw_array(&w, len(unique))
	attribute_elems := make([dynamic]SemanticsAttribute, heap_allocator())
	defer delete(attribute_elems)
	for se in unique {
		e := se.e
		d: SemanticsDetails
		if !se.varies {
			d = semantics_details(e)
		}
		semantics_attribute_elems(&attribute_elems, se.attributes)
		file: i32 = -1
		offset: i32 = -1
		if se.file_id > 0 {
			file = file_index[se.file_id]
			offset = e.token.pos.offset
		}
		pkg: string
		if e.pkg != nil {
			pkg = e.pkg.name
		}
		sw_map(
			&w,
			6 +
			int(len(d.value) > 0) +
			2 * int(d.has_layout) +
			int(d.fields != nil) +
			int(len(attribute_elems) > 0),
		)
		sw_key(&w, "name"); sw_string(&w, e.token.string)
		sw_key(&w, "kind"); sw_string(&w, string(semantics_entity_kind(e)))
		sw_key(&w, "pkg"); sw_string(&w, pkg)
		sw_key(&w, "file"); sw_int(&w, i64(file))
		sw_key(&w, "offset"); sw_int(&w, i64(offset))
		sw_key(&w, "type"); sw_int(&w, i64(se.type_index))
		if len(d.value) > 0 {
			sw_key(&w, "value"); sw_string(&w, d.value)
		}
		if d.has_layout {
			sw_key(&w, "size"); sw_int(&w, d.size)
			sw_key(&w, "align"); sw_int(&w, d.align)
		}
		if d.fields != nil {
			sw_key(&w, "fields")
			sw_array(&w, len(d.fields.Struct.fields))
			for j in 0 ..< len(d.fields.Struct.fields) {
				sw_map(&w, 2)
				sw_key(
					&w,
					"name",
				); sw_string(&w, d.fields.Struct.fields[j].token.string)
				sw_key(&w, "offset"); sw_int(&w, d.fields.Struct.offsets[j])
				sw_map_end(&w)
			}
			sw_array_end(&w)
		}
		if len(attribute_elems) > 0 {
			sw_key(&w, "attributes")
			sw_array(&w, len(attribute_elems))
			for a in attribute_elems {
				sw_map(&w, 1 + int(a.value != nil))
				sw_key(&w, "name"); sw_string(&w, a.name)
				if a.value != nil {
					value := expr_to_string_exact(a.value)
					sw_key(&w, "value"); sw_string(&w, strings.to_string(value))
					gb_string_free(value)
				}
				sw_map_end(&w)
			}
			sw_array_end(&w)
		}
		sw_map_end(&w)
	}
	sw_array_end(&w)

	sw_key(&w, "exported")
	sw_array(&w, exported_count)
	next_range := 0
	for file: i32 = 0; int(file) < exported_count; file += 1 {
		first_ident := file_starts[file]
		end_ident := file_starts[file + 1]
		use_count := 0
		definition_count := 0
		for i := first_ident; i < end_ident; i += 1 {
			if i > first_ident && keys[i] == keys[i - 1] {
				continue
			}
			if keys[i] & SEMANTICS_KEY_DEFINITION != 0 {
				definition_count += 1
			} else {
				use_count += 1
			}
		}
		first_range := next_range
		for next_range < len(inactive) && inactive[next_range].file == file {
			next_range += 1
		}
		sw_map(&w, 4)
		sw_key(&w, "file")
		sw_int(&w, i64(file))
		for pass in 0 ..< 2 {
			definitions := pass == 1
			if definitions {
				sw_key(&w, "definitions")
				sw_array(&w, 2 * definition_count)
			} else {
				sw_key(&w, "uses")
				sw_array(&w, 2 * use_count)
			}
			for i := first_ident; i < end_ident; i += 1 {
				definition := keys[i] & SEMANTICS_KEY_DEFINITION != 0
				if definition != definitions ||
				   (i > first_ident && keys[i] == keys[i - 1]) {
					continue
				}
				sw_int(&w, i64(keys[i] >> 32))
				sw_int(&w, i64(keys[i] & SEMANTICS_KEY_ENTITY))
			}
			sw_array_end(&w)
		}
		sw_key(&w, "inactive")
		sw_array(&w, 2 * (next_range - first_range))
		for i := first_range; i < next_range; i += 1 {
			sw_int(&w, i64(inactive[i].from))
			sw_int(&w, i64(inactive[i].to))
		}
		sw_array_end(&w)
		sw_map_end(&w)
	}
	sw_array_end(&w)
	sw_map_end(&w)

	kind := host.Artifact_Kind.Semantics_JSON
	if build_context.export_semantics_format == SemanticsFormat_Cbor do kind = .Semantics_CBOR
	if !host.emit_artifact(kind, w.buf[:]) {
		error(
			TokenPos{},
			"Unable to emit the semantics artifact",
		)
		return
	}
}
