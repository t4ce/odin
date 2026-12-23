package checker

import "../host"
import core_fmt "core:fmt"
import "core:mem"
import "core:strings"
import "core:sync"

type_info_pair_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := cast(^TypeInfoPair)a
	y := cast(^TypeInfoPair)b
	if x.hash == y.hash {
		return 0
	}
	return -1 if x.hash < y.hash else 1
}

type_set_allocator :: heap_allocator

type_set_begin :: proc(set: ^TypeSet) -> TypeSetIterator {
	it := TypeSetIterator{set, 0}
	for it.index < set.capacity {
		hash := set.keys[it.index].hash
		if hash != 0 && hash != TYPE_SET_TOMBSTONE {
			break
		}
		it.index += 1
	}
	return it
}

type_set_end :: proc(set: ^TypeSet) -> TypeSetIterator {
	return {set, set.capacity}
}

type_set_init :: proc(s: ^TypeSet, capacity: int = 16) {
	assert(s.keys == nil && capacity >= 0)
	if capacity != 0 {
		cap := 16
		for cap < capacity {
			assert(cap <= max(int) / 2)
			cap *= 2
		}
		keys, err := make([]TypeInfoPair, cap, type_set_allocator())
		shim_alloc_assert(err)
		s.keys = raw_data(keys)
		s.capacity = uint(cap)
	}
}

type_set_destroy :: proc(s: ^TypeSet) {
	delete(s.keys[:s.capacity], type_set_allocator())
	s^ = {}
}

type_set__find_TypeInfoPair :: proc(s: ^TypeSet, pair: TypeInfoPair) -> int {
	assert(pair.type != nil && pair.hash != 0 && pair.hash != TYPE_SET_TOMBSTONE)
	if s.count == 0 {
		return -1
	}

	mask := s.capacity - 1
	index := uint(pair.hash) & mask
	for _ in 0 ..< s.capacity {
		e := &s.keys[index]
		if e.hash == 0 {
			break
		}
		if e.hash == pair.hash &&
		   (e.type == pair.type ||
				   are_types_identical_unique_tuples(e.type, pair.type)) {
			return int(index)
		}
		index = (index + 1) & mask
	}
	return -1
}

type_set__find_Type :: proc(s: ^TypeSet, ptr: ^Type) -> int {
	assert(ptr != nil)
	if s.count == 0 {
		return -1
	}
	return type_set__find_TypeInfoPair(
		s,
		TypeInfoPair{ptr, type_hash_canonical_type(ptr)},
	)
}

type_set__full :: proc(s: ^TypeSet) -> bool {
	return s.count >= s.capacity - s.capacity / 4
}

type_set_grow :: proc(old_set: ^TypeSet) {
	new_set: TypeSet
	type_set_init(&new_set, max(16, 2 * int(old_set.capacity)))
	for pair in old_set.keys[:old_set.capacity] {
		if pair.hash != 0 && pair.hash != TYPE_SET_TOMBSTONE {
			was_new := type_set_update_TypeInfoPair(&new_set, pair)
			assert(!was_new)
		}
	}
	assert(old_set.count == new_set.count)
	type_set_destroy(old_set)
	old_set^ = new_set
}

type_set_exists_Type :: proc(s: ^TypeSet, ptr: ^Type) -> bool {
	return type_set__find_Type(s, ptr) >= 0
}

type_set_exists_TypeInfoPair :: proc(s: ^TypeSet, pair: TypeInfoPair) -> bool {
	return type_set__find_TypeInfoPair(s, pair) >= 0
}

type_set_retrieve :: proc(s: ^TypeSet, type: ^Type) -> ^TypeInfoPair {
	index := type_set__find_Type(s, type)
	return &s.keys[index] if index >= 0 else nil
}

type_set_update_TypeInfoPair :: proc(
	s: ^TypeSet,
	pair: TypeInfoPair,
) -> bool { 	// returns true if it previously existed
	if type_set_exists_TypeInfoPair(s, pair) {
		return true
	}
	if type_set__full(s) {
		type_set_grow(s)
	}

	mask := s.capacity - 1
	index := uint(pair.hash) & mask
	for _ in 0 ..< s.capacity {
		key := &s.keys[index]
		if key.hash == TYPE_SET_TOMBSTONE || key.hash == 0 {
			key^ = pair
			s.count += 1
			return false
		}
		index = (index + 1) & mask
	}
	panic("ptr set out of memory")
}

type_set_update_Type :: proc(s: ^TypeSet, ptr: ^Type) -> bool { 	// returns true if it previously existed
	return type_set_update_TypeInfoPair(
		s,
		TypeInfoPair{ptr, type_hash_canonical_type(ptr)},
	)
}

type_set_update_with_mutex_TypeInfoPair :: proc(
	s: ^TypeSet,
	pair: TypeInfoPair,
	m: ^RWSpinLock,
) -> bool {
	rwlock_acquire_write(m)
	defer rwlock_release_write(m)
	return type_set_update_TypeInfoPair(s, pair)
}

type_set_update_with_mutex_Type :: proc(
	s: ^TypeSet,
	ptr: ^Type,
	m: ^RWSpinLock,
) -> bool {
	return type_set_update_with_mutex_TypeInfoPair(
		s,
		TypeInfoPair{ptr, type_hash_canonical_type(ptr)},
		m,
	)
}

type_set_add_Type :: proc(s: ^TypeSet, ptr: ^Type) -> ^Type {
	type_set_update_Type(s, ptr)
	return ptr
}

type_set_add_TypeInfoPair :: proc(s: ^TypeSet, pair: TypeInfoPair) -> ^Type {
	type_set_update_TypeInfoPair(s, pair)
	return pair.type
}

type_set_remove :: proc(s: ^TypeSet, ptr: ^Type) {
	index := type_set__find_Type(s, ptr)
	if index >= 0 {
		s.keys[index] = TypeInfoPair {
			hash = TYPE_SET_TOMBSTONE,
		}
		s.count -= 1
	}
}

type_set_clear :: proc(s: ^TypeSet) {
	for &key in s.keys[:s.capacity] {
		key = {}
	}
	s.count = 0
}

typeid_hash_context_init :: proc(hash_ctx: ^TypeidHashContext) {
	sip := &hash_ctx.sip
	sip.c_rounds = 2
	sip.d_rounds = 4

	// some random numbers to act as the seed
	sip.k0 = 0xa6592ea25e04ac3c
	sip.k1 = 0xba3cba04ed28a9ae

	//
	sip.v0 = 0x736f6d6570736575 ~ sip.k0
	sip.v1 = 0x646f72616e646f6d ~ sip.k1
	sip.v2 = 0x6c7967656e657261 ~ sip.k0
	sip.v3 = 0x7465646279746573 ~ sip.k1
	sip.last_block = 0
	sip.total_length = 0
	sip.is_initialized = true
}

rotate_left64 :: proc(x: u64, k: u64) -> u64 {
	n: u64 : 64
	s := k & (n - 1)
	return (x << s) | (x >> (n - s))
}

sip_compress :: proc(sip: ^SipHashContext) {
	sip.v0 += sip.v1
	sip.v1 = rotate_left64(sip.v1, 13)
	sip.v1 ~= sip.v0
	sip.v0 = rotate_left64(sip.v0, 32)
	sip.v2 += sip.v3
	sip.v3 = rotate_left64(sip.v3, 16)
	sip.v3 ~= sip.v2
	sip.v0 += sip.v3
	sip.v3 = rotate_left64(sip.v3, 21)
	sip.v3 ~= sip.v0
	sip.v2 += sip.v1
	sip.v1 = rotate_left64(sip.v1, 17)
	sip.v1 ~= sip.v2
	sip.v2 = rotate_left64(sip.v2, 32)
}

sip_block :: proc(sip: ^SipHashContext, ptr: rawptr, len: int) {
	data := cast([^]u8)ptr
	len := len
	for len >= SIP_BLOCK_SIZE {
		m: u64
		mem.copy(&m, data, 8)
		sip.v3 ~= m
		for i := 0; i < sip.c_rounds; i += 1 {
			sip_compress(sip)
		}
		sip.v0 ~= m
		data = &data[SIP_BLOCK_SIZE]
		len -= SIP_BLOCK_SIZE
	}
}

typeid_hash_context_update :: proc(
	ctx: ^TypeidHashContext,
	ptr: rawptr,
	len: int,
) {
	assert(ctx.sip.is_initialized)
	sip := &ctx.sip
	data := cast([^]u8)ptr
	len := len
	sip.total_length += len
	if sip.last_block > 0 {
		n := min(SIP_BLOCK_SIZE - sip.last_block, len)
		mem.copy(&sip.buf[sip.last_block], data, n)
		sip.last_block += n
		if sip.last_block == SIP_BLOCK_SIZE {
			sip_block(sip, &sip.buf[0], SIP_BLOCK_SIZE)
			sip.last_block = 0
		}
		data = &data[n]
		len -= n
	}
	if len >= SIP_BLOCK_SIZE {
		n := len &~ (SIP_BLOCK_SIZE - 1)
		sip_block(sip, data, n)
		data = &data[n]
		len -= n
	}
	if len > 0 {
		n := min(SIP_BLOCK_SIZE, len)
		mem.copy(&sip.buf[0], data, n)
		sip.last_block = n
	}
}

typeid_hash_context_fini :: proc(ctx: ^TypeidHashContext) -> u64 {
	assert(ctx.sip.is_initialized)
	sip := &ctx.sip
	tmp: [SIP_BLOCK_SIZE]u8
	mem.copy(&tmp[0], &sip.buf[0], min(sip.last_block, SIP_BLOCK_SIZE))
	tmp[7] = u8(sip.total_length & 0xff)
	sip_block(sip, &tmp[0], SIP_BLOCK_SIZE)
	sip.v2 ~= 0xff
	for i := 0; i < sip.d_rounds; i += 1 {
		sip_compress(sip)
	}
	res := sip.v0 ~ sip.v1 ~ sip.v2 ~ sip.v3
	sip^ = {}
	return res if res != 0 else 1
}

type_writer_append :: proc(w: ^TypeWriter, ptr: rawptr, len: int) -> bool {
	return w.proc_(w, ptr, len)
}

type_writer_appendb :: proc(w: ^TypeWriter, b: u8) -> bool {
	b := b
	return w.proc_(w, &b, 1)
}

type_writer_appendc :: proc(w: ^TypeWriter, str: cstring) -> bool {
	s := string(str)
	return w.proc_(w, raw_data(s), len(s))
}

type_writer_append_fmt :: proc(
	w: ^TypeWriter,
	fmt: cstring,
	args: ..any,
) -> bool {
	str := core_fmt.aprintf(
		string(fmt),
		..args,
		allocator = temporary_allocator(),
	)
	defer delete(str, temporary_allocator())
	return type_writer_append(w, raw_data(str), len(str))
}

type_writer_string_writer_proc :: proc(
	w: ^TypeWriter,
	ptr: rawptr,
	len: int,
) -> bool {
	s := cast(^gbString)w.user_data
	s^ = gb_string_append_length(s^, ptr, len)
	return true
}

type_writer_make_string :: proc(w: ^TypeWriter, allocator: Allocator) {
	s, err := new(gbString, allocator)
	shim_alloc_assert(err)
	s^ = gb_string_make(allocator, "")
	w.user_data = s
	w.proc_ = type_writer_string_writer_proc
}

type_writer_destroy_string :: proc(w: ^TypeWriter) {
	s := cast(^gbString)w.user_data
	allocator := s.buf.allocator
	gb_string_free(s^)
	free(s, allocator)
}

type_writer_hasher_writer_proc :: proc(
	w: ^TypeWriter,
	ptr: rawptr,
	len: int,
) -> bool {
	ctx := cast(^TypeidHashContext)w.user_data
	typeid_hash_context_update(ctx, ptr, len)
	return true
}

type_writer_make_hasher :: proc(w: ^TypeWriter, ctx: ^TypeidHashContext) {
	typeid_hash_context_init(ctx)
	w.user_data = ctx
	w.proc_ = type_writer_hasher_writer_proc
}

write_canonical_params :: proc(w: ^TypeWriter, params: ^Type) {
	type_writer_appendc(w, "(")
	defer type_writer_appendc(w, ")")

	if params == nil {
		return
	}
	assert(params.kind == Type_Tuple)
	for i in 0 ..< len(params.Tuple.variables) {
		v := params.Tuple.variables[i]
		if i > 0 {
			type_writer_appendc(w, CANONICAL_PARAM_SEPARATOR)
		}
		type_writer_append(w, raw_data(v.token.string), len(v.token.string))
		type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
		#partial switch v.kind {
		case Entity_Variable:
			if (sync.atomic_load(&v.flags) & EntityFlag_CVarArg) != 0 {
				type_writer_appendc(w, CANONICAL_PARAM_C_VARARG)
			}
			if (sync.atomic_load(&v.flags) & EntityFlag_Ellipsis) != 0 {
				slice := base_type(v.type)
				type_writer_appendc(w, CANONICAL_PARAM_VARARG)
				assert(v.type.kind == Type_Slice)
				write_type_to_canonical_string(w, slice.Slice.elem)
			} else {
				write_type_to_canonical_string(w, v.type)
			}
			if is_in_doc_writer() {
				// NOTE(bill): This just exists to make sure the entities default values exist when
				// writing to the odin doc format
				expr := v.Variable.init_expr
				if expr == nil {
					expr = v.Variable.param_value.original_ast_expr
				}
				if expr != nil {
					type_writer_appendc(w, "=")
					s := write_expr_to_string(
						gb_string_make(temporary_allocator(), ""), // Minor leak
						expr,
						build_context.cmd_doc_flags & CmdDocFlag_Short,
					)
					type_writer_append(w, raw_data(s.buf), gb_string_length(s))
				}
			}
		case Entity_TypeName:
			type_writer_appendc(w, CANONICAL_PARAM_TYPEID)
			write_type_to_canonical_string(w, v.type)
		case Entity_Constant:
			type_writer_appendc(w, CANONICAL_PARAM_CONST)
			if v.Constant.value.kind == ExactValue_Procedure {
				// NOTE: a procedure is named by its declaration, as different procedures can be spelt the same (See #5318)
				expr := unparen_expr(v.Constant.value.value_procedure)
				proc_ := strip_entity_wrapping(expr)
				if proc_ != nil {
					write_canonical_entity_name(w, proc_)
					continue
				}
				if expr.kind == Ast_ProcLit {
					parent := expr.ProcLit.decl.parent
					if parent != nil && sync.atomic_load(&parent.entity) != nil {
						write_canonical_entity_name(w, sync.atomic_load(&parent.entity))
						type_writer_appendc(w, CANONICAL_NAME_SEPARATOR)
					}
				}
			}
			write_canonical_exact_value(w, v.Constant.value)
		case:
			panic("TODO(bill): handle non type/const parapoly parameter values")
		}
	}
	return
}

write_canonical_constant_expr :: proc(w: ^TypeWriter, expr: ^Ast) {
	if expr.tav.mode == Addressing_Constant {
		write_canonical_exact_value(w, AstTypeAndValue_value(&expr.tav)^)
		return
	}
	s := write_expr_to_string(gb_string_make(heap_allocator(), ""), expr, 0)
	type_writer_append(w, raw_data(s.buf), gb_string_length(s))
	gb_string_free(s)
}

write_canonical_exact_value :: proc(w: ^TypeWriter, v: ExactValue) {
	if v.kind == ExactValue_Compound &&
	   v.value_compound != nil &&
	   v.value_compound.kind == Ast_CompoundLit {
		cl := &v.value_compound.CompoundLit
		type_writer_appendb(w, '{')
		for i in 0 ..< len(cl.elems) {
			if i > 0 {
				type_writer_appendc(w, CANONICAL_FIELD_SEPARATOR)
			}
			elem := cl.elems[i]
			if elem.kind == Ast_FieldValue {
				field := elem.FieldValue.field
				if field.kind == Ast_Ident {
					type_writer_append(
						w,
						raw_data(field.Ident.token.string),
						len(field.Ident.token.string),
					)
				} else if is_ast_range(field) {
					write_canonical_constant_expr(w, field.BinaryExpr.left)
					type_writer_append(
						w,
						raw_data(field.BinaryExpr.op.string),
						len(field.BinaryExpr.op.string),
					)
					write_canonical_constant_expr(w, field.BinaryExpr.right)
				} else {
					write_canonical_constant_expr(w, field)
				}
				type_writer_appendc(w, "=")
				elem = elem.FieldValue.value
			}
			write_canonical_constant_expr(w, elem)
		}
		type_writer_appendb(w, '}')
		return
	}
	if v.kind == ExactValue_Variant && v.value_variant != nil {
		expr := v.value_variant
		is_self :=
			AstTypeAndValue_value(&expr.tav).kind == ExactValue_Variant &&
			AstTypeAndValue_value(&expr.tav).value_variant == expr
		if expr.tav.mode == Addressing_Constant && !is_self {
			write_type_to_canonical_string(w, expr.tav.type)
			type_writer_appendc(w, "=")
			write_canonical_exact_value(w, AstTypeAndValue_value(&expr.tav)^)
			return
		}
	}
	if v.kind == ExactValue_Typeid {
		write_type_to_canonical_string(w, v.value_typeid)
		return
	}
	s := exact_value_to_string(v, 1 << 16)
	len := gb_string_length(s)
	start := 0
	for i := 0; i < len; i += 1 {
		if s.buf[i] == '@' {
			type_writer_append(w, &raw_data(s.buf)[start], i - start)
			type_writer_appendc(w, "\\x40")
			start = i + 1
		}
	}
	type_writer_append(w, &raw_data(s.buf)[start], len - start)
	gb_string_free(s)
}

type_hash_canonical_type :: proc(type: ^Type) -> u64 {
	if type == nil {
		return 0
	}
	prev_hash := sync.atomic_load_explicit(&type.canonical_hash, .Relaxed)
	if prev_hash != 0 {
		return prev_hash
	}

	// NOTE(tf2spi): Unwrap type aliases similar to are_types_identical*
	type_unaliased := type
	if type.kind == Type_Named {
		e := type.Named.type_name
		if e.TypeName.is_type_alias {
			type_unaliased = type.Named.base
		}
	}
	w: TypeWriter
	type_writer_make_hasher(&w, &w.hash_ctx)
	write_type_to_canonical_string(&w, type_unaliased)
	hash := typeid_hash_context_fini(&w.hash_ctx)
	if build_context.webkit_switch_workaround {
		// Clear the top bit so every `typeid` is in [1, 2^63). A `switch` over a
		// typeid (e.g. a type switch over `any` in core:fmt) then has a case-value
		// span < 2^63. WebKit's B3/OMG wasm JIT computes a switch's value range as
		// a signed i64 (max - min); a span >= 2^63 overflows and makes it build a
		// pathologically-sized jump table, OOM-crashing the tab.
		// WebKit bug: https://bugs.webkit.org/show_bug.cgi?id=317022
		// Odin issue/PR: https://github.com/odin-lang/Odin/issues/6810
		hash &= 0x7fffffffffffffff
		hash = hash if hash != 0 else 1
	}
	sync.atomic_store_explicit(&type.canonical_hash, hash, .Relaxed)
	return hash
}

type_to_canonical_string :: proc(allocator: Allocator, type: ^Type) -> string {
	w: TypeWriter
	type_writer_make_string(&w, allocator)
	write_type_to_canonical_string(&w, type)
	s := cast(^gbString)w.user_data
	result := strings.to_string(s^)
	free(s, allocator)
	return result
}

temp_canonical_string :: proc(type: ^Type) -> gbString {
	w: TypeWriter
	type_writer_make_string(&w, temporary_allocator())
	write_type_to_canonical_string(&w, type)
	s := cast(^gbString)w.user_data
	result := s^
	free(s, temporary_allocator())
	return result
}

string_canonical_entity_name :: proc(
	allocator: Allocator,
	e: ^Entity,
) -> gbString {
	w: TypeWriter
	type_writer_make_string(&w, allocator)
	write_canonical_entity_name(&w, e)
	s := cast(^gbString)w.user_data
	result := s^
	free(s, allocator)
	return result
}

write_canonical_parent_prefix :: proc(w: ^TypeWriter, e: ^Entity) {
	assert(e != nil)
	if e.kind == Entity_Procedure ||
	   e.kind == Entity_AsmTemplate ||
	   e.kind == Entity_TypeName ||
	   e.kind == Entity_Variable {
		if e.kind == Entity_Procedure &&
		   (e.Procedure.is_export || e.Procedure.is_foreign) {
			// no prefix
			return
		}
		interned := entity_interned_name(e)
		if sync.atomic_load_explicit(&e.parent_proc_decl, .Relaxed) != nil {
			p := sync.atomic_load(&sync.atomic_load_explicit(&e.parent_proc_decl, .Relaxed).entity)
			write_canonical_parent_prefix(w, p)
			type_writer_append(w, raw_data(p.token.string), len(p.token.string))
			if is_type_polymorphic_or_specialized_proc(proc_entity_full_type(p)) {
				type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
				write_type_to_canonical_string(w, proc_entity_full_type(p))
			}
			type_writer_appendc(w, CANONICAL_NAME_SEPARATOR)
		} else if e.pkg != nil &&
		   scope_lookup_current(e.pkg.scope, interned) == e {
			type_writer_append(w, raw_data(e.pkg.name), len(e.pkg.name))
			if e.pkg.name == "llvm" {
				type_writer_appendc(w, "$")
			}
			type_writer_appendc(w, CANONICAL_NAME_SEPARATOR)
		} else {
			file_name := filename_without_directory(e.file.fullpath)
			type_writer_append(w, raw_data(e.pkg.name), len(e.pkg.name))
			if e.pkg.name == "llvm" {
				type_writer_appendc(w, "$")
			}
			type_writer_append_fmt(w, "::%s::", file_name)
		}
	} else {
		core_fmt.panicf("TODO(bill): handle entity kind: %d", e.kind)
	}
	if e.kind == Entity_Procedure && e.Procedure.is_anonymous {
		file_name := filename_without_directory(e.file.fullpath)
		type_writer_append_fmt(w, "$anon_%s:%d", file_name, e.token.pos.offset)
	} else {
		type_writer_append(w, raw_data(e.token.string), len(e.token.string))
	}
	if is_type_polymorphic_or_specialized_proc(proc_entity_full_type(e)) {
		type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
		write_type_to_canonical_string(w, proc_entity_full_type(e))
	}
	type_writer_appendc(w, CANONICAL_NAME_SEPARATOR)
	return
}

write_canonical_entity_name :: proc(w: ^TypeWriter, e: ^Entity) {
	assert(e != nil)
	if e.token.string == "_" {
		panic("_ string")
	}
	if len(e.token.string) == 0 {
		panic("empty string")
	}
	if e.kind == Entity_Variable {
		is_foreign := e.Variable.is_foreign
		is_export := e.Variable.is_export
		if len(e.Variable.link_name) > 0 {
			type_writer_append(
				w,
				raw_data(e.Variable.link_name),
				len(e.Variable.link_name),
			)
			return
		} else if is_foreign || is_export {
			type_writer_append(w, raw_data(e.token.string), len(e.token.string))
			return
		}
	} else if e.kind == Entity_Procedure && len(e.Procedure.link_name) > 0 {
		type_writer_append(
			w,
			raw_data(e.Procedure.link_name),
			len(e.Procedure.link_name),
		)
		return
	} else if e.kind == Entity_Procedure && e.Procedure.is_export {
		type_writer_append(w, raw_data(e.token.string), len(e.token.string))
		return
	}
	write_scope_index_suffix := false
	prefix: {
		if (sync.atomic_load(&e.scope.flags) & ScopeFlag_Builtin) != 0 {
			break prefix
		} else if (sync.atomic_load(&e.scope.flags) &
				   (ScopeFlag_File | ScopeFlag_Pkg)) ==
			   0 ||
		   (sync.atomic_load(&e.flags) & EntityFlag_NotExported) != 0 {
			s := e.scope
			for (sync.atomic_load(&s.flags) & (ScopeFlag_Proc | ScopeFlag_File)) ==
				    0 &&
			    s.decl_info == nil {
				if s.parent == nil {
					break
				}
				s = s.parent
			}
			if s.decl_info != nil && sync.atomic_load(&s.decl_info.entity) != nil {
				parent := sync.atomic_load(&s.decl_info.entity)
				write_canonical_parent_prefix(w, parent)
				if e.scope.index > 0 {
					write_scope_index_suffix = true
				}
				break prefix
			} else if s.decl_info != nil && s.decl_info.proc_lit != nil {
				proc_lit := s.decl_info.proc_lit
				file_name := filename_without_directory(Ast_file(proc_lit).fullpath)
				type_writer_append(w, raw_data(e.pkg.name), len(e.pkg.name))
				type_writer_append_fmt(
					w,
					"::$anon_%s:%d::",
					file_name,
					ast_token(proc_lit).pos.offset,
				)
				if e.scope.index > 0 {
					write_scope_index_suffix = true
				}
				break prefix
			} else if (sync.atomic_load(&s.flags) & ScopeFlag_File) != 0 &&
			   s.file != nil {
				file_name := filename_without_directory(s.file.fullpath)
				type_writer_append(w, raw_data(e.pkg.name), len(e.pkg.name))
				if e.pkg.name == "llvm" {
					type_writer_appendc(w, "$")
				}
				type_writer_append_fmt(w, "::[%s]::", file_name)
				break prefix
			} else if (sync.atomic_load(&s.flags) & ScopeFlag_Builtin) != 0 {
				break prefix
			}
			if e.kind == Entity_TypeName {
				break prefix
			}
			host.eprintf(
				"%s WEIRD ENTITY TYPE %s %d %p\n",
				token_pos_to_string(e.token.pos),
				strings.to_string(type_to_string(e.type)),
				sync.atomic_load(&s.flags),
				s.decl_info,
			)
			print_scope_flags(s)
			core_fmt.panicf(
				"weird entity %s (%s)",
				e.token.string,
				entity_strings[e.kind],
			)
		}
		if e.pkg != nil {
			type_writer_append(w, raw_data(e.pkg.name), len(e.pkg.name))
			type_writer_appendc(w, CANONICAL_NAME_SEPARATOR)
		}
	}
	#partial switch e.kind {
	case Entity_TypeName:
		params: ^Type
		parent := type_get_polymorphic_parent(e.type, &params)
		if parent != nil && e.token.string == parent.token.string {
			// Check for `distinct` forms
			type_writer_append(
				w,
				raw_data(parent.token.string),
				len(parent.token.string),
			)
			write_canonical_params(w, params)
		} else if parent != nil &&
		   strings.has_prefix(e.token.string, parent.token.string) &&
		   string_contains_char(e.token.string, '(') {
			// Check for named specialization forms
			type_writer_append(
				w,
				raw_data(parent.token.string),
				len(parent.token.string),
			)
			write_canonical_params(w, params)
		} else {
			type_writer_append(w, raw_data(e.token.string), len(e.token.string))
		}
	case Entity_Constant, Entity_Procedure, Entity_AsmTemplate, Entity_Variable:
		// For debug symbols only
		/*fallthrough*/
		type_writer_append(w, raw_data(e.token.string), len(e.token.string))
		if is_type_polymorphic_or_specialized_proc(proc_entity_full_type(e)) {
			type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
			write_type_to_canonical_string(w, proc_entity_full_type(e))
		}
	case:
		core_fmt.panicf("TODO(bill): entity kind %d", e.kind)
	}
	if write_scope_index_suffix {
		assert(e != nil && e.scope != nil)
		type_writer_append_fmt(w, "::$%d", e.scope.index)
	}
	return

	print_scope_flags :: proc(s: ^Scope) {
		if (sync.atomic_load(&s.flags) & ScopeFlag_Pkg) !=
		   0 {host.eprint("Pkg ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_Builtin) !=
		   0 {host.eprint("Builtin ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_Global) !=
		   0 {host.eprint("Global ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_File) !=
		   0 {host.eprint("File ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_Init) !=
		   0 {host.eprint("Init ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_Proc) !=
		   0 {host.eprint("Proc ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_Type) !=
		   0 {host.eprint("Type ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_HasBeenImported) !=
		   0 {host.eprint("HasBeenImported ")}
		if (sync.atomic_load(&s.flags) & ScopeFlag_ContextDefined) !=
		   0 {host.eprint("ContextDefined ")}
		host.eprint("\n")
	}
}

// NOTE(bill): This exists so that we deterministically hash a type by serializing it to a canonical string
write_type_to_canonical_string :: proc(w: ^TypeWriter, type: ^Type) {
	if type == nil {
		type_writer_appendc(w, CANONICAL_NONE_TYPE) // none/void type
		return
	}

	// type = default_type(type);
	// GB_ASSERT(!is_type_untyped(type));

	#partial switch type.kind {
	case Type_Basic:
		type_writer_append(w, raw_data(type.Basic.name), len(type.Basic.name))
		return
	case Type_Pointer:
		type_writer_appendb(w, '^')
		write_type_to_canonical_string(w, type.Pointer.elem)
		return
	case Type_MultiPointer:
		type_writer_appendc(w, "[^]")
		write_type_to_canonical_string(w, type.Pointer.elem)
		return
	case Type_SoaPointer:
		type_writer_appendc(w, "#soa^")
		write_type_to_canonical_string(w, type.Pointer.elem)
		return
	case Type_EnumeratedArray:
		if type.EnumeratedArray.is_sparse {
			type_writer_appendc(w, "#sparse")
		}
		type_writer_appendb(w, '[')
		write_type_to_canonical_string(w, type.EnumeratedArray.index)
		type_writer_appendb(w, ']')
		write_type_to_canonical_string(w, type.EnumeratedArray.elem)
		return
	case Type_Array:
		type_writer_append_fmt(w, "[%d]", type.Array.count)
		write_type_to_canonical_string(w, type.Array.elem)
		return
	case Type_Slice:
		type_writer_appendc(w, "[]")
		write_type_to_canonical_string(w, type.Array.elem)
		return
	case Type_DynamicArray:
		type_writer_appendc(w, "[dynamic]")
		write_type_to_canonical_string(w, type.DynamicArray.elem)
		return
	case Type_FixedCapacityDynamicArray:
		type_writer_append_fmt(
			w,
			"[dynamic;%d]",
			type.FixedCapacityDynamicArray.capacity,
		)
		write_type_to_canonical_string(w, type.FixedCapacityDynamicArray.elem)
		return
	case Type_SimdVector:
		type_writer_append_fmt(w, "#simd[%d]", type.SimdVector.count)
		write_type_to_canonical_string(w, type.SimdVector.elem)
		return
	case Type_Matrix:
		if type.Matrix.is_row_major {
			type_writer_appendc(w, "#row_major ")
		}
		type_writer_append_fmt(
			w,
			"matrix[%d, %d]",
			type.Matrix.row_count,
			type.Matrix.column_count,
		)
		write_type_to_canonical_string(w, type.Matrix.elem)
		return
	case Type_Map:
		type_writer_appendc(w, "map[")
		write_type_to_canonical_string(w, type.Map.key)
		type_writer_appendc(w, "]")
		write_type_to_canonical_string(w, type.Map.value)
		return
	case Type_Enum:
		type_writer_appendc(w, "enum")
		if type.Enum.base_type != nil {
			type_writer_appendb(w, ' ')
			write_type_to_canonical_string(w, type.Enum.base_type)
			type_writer_appendb(w, ' ')
		}
		type_writer_appendb(w, '{')
		for i in 0 ..< len(type.Enum.fields) {
			f := type.Enum.fields[i]
			assert(f.kind == Entity_Constant)
			if i > 0 {
				type_writer_appendc(w, CANONICAL_FIELD_SEPARATOR)
			}
			type_writer_append(w, raw_data(f.token.string), len(f.token.string))
			type_writer_appendc(w, "=")
			s := exact_value_to_string(f.Constant.value, 1 << 16)
			type_writer_append(w, raw_data(s.buf), gb_string_length(s))
			gb_string_free(s)
		}
		type_writer_appendb(w, '}')
		return
	case Type_BitSet:
		type_writer_appendc(w, "bit_set[")
		if type.BitSet.elem == nil {
			type_writer_appendc(w, CANONICAL_NONE_TYPE)
		} else if is_type_enum(type.BitSet.elem) {
			write_type_to_canonical_string(w, type.BitSet.elem)
		} else {
			type_writer_append_fmt(w, "%d", type.BitSet.lower)
			type_writer_append_fmt(w, CANONICAL_RANGE_OPERATOR)
			write_type_to_canonical_string(w, type.BitSet.elem)
			type_writer_append_fmt(w, "(%d)", type.BitSet.upper)
		}
		if type.BitSet.underlying != nil {
			type_writer_appendc(w, ";")
			write_type_to_canonical_string(w, type.BitSet.underlying)
		}
		type_writer_appendc(w, "]")
		return
	case Type_Union:
		type_writer_appendc(w, "union")
		if is_in_doc_writer() && type.Union.polymorphic_params != nil {
			write_canonical_params(w, type.Union.polymorphic_params)
		}
		#partial switch type.Union.kind {
		case UnionType_no_nil:
			type_writer_appendc(w, "#no_nil")
		case UnionType_shared_nil:
			type_writer_appendc(w, "#shared_nil")
		}
		if type.Union.custom_align != 0 {
			type_writer_append_fmt(w, "#align(%d)", type.Union.custom_align)
		}
		type_writer_appendc(w, "{")
		for i in 0 ..< len(type.Union.variants) {
			t := type.Union.variants[i]
			if i > 0 {type_writer_appendc(w, CANONICAL_FIELD_SEPARATOR)}
			write_type_to_canonical_string(w, t)
		}
		type_writer_appendc(w, "}")
		return
	case Type_Struct:
		if type.Struct.soa_kind != StructSoa_None {
			#partial switch type.Struct.soa_kind {
			case StructSoa_Fixed:
				type_writer_append_fmt(w, "#soa[%d]", type.Struct.soa_count)
			case StructSoa_Slice:
				type_writer_appendc(w, "#soa[]")
			case StructSoa_Dynamic:
				type_writer_appendc(w, "#soa[dynamic]")
			case StructSoa_FixedCapacityDynamic:
				type_writer_append_fmt(w, "#soa[dynamic; %d]", type.Struct.soa_count)
			case:
				panic("Unknown StructSoaKind")
			}
			write_type_to_canonical_string(w, type.Struct.soa_elem)
			return
		}
		type_writer_appendc(w, "struct")
		if is_in_doc_writer() && type.Struct.polymorphic_params != nil {
			write_canonical_params(w, type.Struct.polymorphic_params)
		}
		if type.Struct.is_packed {type_writer_appendc(w, "#packed")}
		if type.Struct.is_raw_union {type_writer_appendc(w, "#raw_union")}
		if type.Struct.is_all_or_none {type_writer_appendc(w, "#all_or_none")}
		if type.Struct.custom_min_field_align !=
		   0 {type_writer_append_fmt(w, "#min_field_align(%d)", type.Struct.custom_min_field_align)}
		if type.Struct.custom_max_field_align !=
		   0 {type_writer_append_fmt(w, "#max_field_align(%d)", type.Struct.custom_max_field_align)}
		if type.Struct.custom_align !=
		   0 {type_writer_append_fmt(w, "#align(%d)", type.Struct.custom_align)}
		type_writer_appendb(w, '{')
		for i in 0 ..< len(type.Struct.fields) {
			f := type.Struct.fields[i]
			assert(f.kind == Entity_Variable)
			if i > 0 {
				type_writer_appendc(w, CANONICAL_FIELD_SEPARATOR)
			}
			if (sync.atomic_load(&f.flags) & EntityFlags_IsSubtype) != 0 {
				type_writer_appendc(w, "#subtype ")
			}
			if (sync.atomic_load(&f.flags) & EntityFlag_Using) != 0 {
				type_writer_appendc(w, "using ")
			}
			if (sync.atomic_load(&f.flags) & EntityFlag_SoaSplit) != 0 {
				type_writer_appendc(w, "#soa_split ")
			}
			type_writer_append(w, raw_data(f.token.string), len(f.token.string))
			type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
			write_type_to_canonical_string(w, f.type)
			tag: string
			if type.Struct.tags != nil {
				tag = type.Struct.tags[i]
			}
			if len(tag) != 0 {
				s := quote_to_ascii(heap_allocator(), tag)
				type_writer_append(w, raw_data(s), len(s))
				delete(s, heap_allocator())
			}
		}
		type_writer_appendb(w, '}')
		return
	case Type_BitField:
		type_writer_appendc(w, "bit_field")
		write_type_to_canonical_string(w, type.BitField.backing_type)
		type_writer_appendc(w, " {")
		for i := 0; i < len(type.BitField.fields); i += 1 {
			f := type.BitField.fields[i]
			if i > 0 {
				type_writer_appendc(w, CANONICAL_FIELD_SEPARATOR)
			}
			type_writer_append(w, raw_data(f.token.string), len(f.token.string))
			type_writer_appendc(w, CANONICAL_TYPE_SEPARATOR)
			write_type_to_canonical_string(w, f.type)
			type_writer_appendc(w, CANONICAL_BIT_FIELD_SEPARATOR)
			type_writer_append_fmt(w, "%d", type.BitField.bit_sizes[i])
			tag: string
			if type.BitField.tags != nil {
				tag = type.BitField.tags[i]
			}
			if len(tag) != 0 {
				s := quote_to_ascii(heap_allocator(), tag)
				type_writer_append(w, raw_data(s), len(s))
				delete(s, heap_allocator())
			}
		}
		type_writer_appendc(w, " }")
		return
	case Type_Proc:
		type_writer_appendc(w, "proc")
		if default_calling_convention() != type.Proc.calling_convention {
			type_writer_appendc(w, "\"")
			type_writer_appendc(
				w,
				proc_calling_convention_strings[type.Proc.calling_convention],
			)
			type_writer_appendc(w, "\"")
		}
		write_canonical_params(w, type.Proc.params)
		if type.Proc.result_count > 0 {
			type_writer_appendc(w, "->")
			write_canonical_params(w, type.Proc.results)
		}
		if type.Proc.diverging {
			type_writer_appendc(w, "!")
		}
		if type.Proc.optional_ok {
			type_writer_appendc(w, "#optional_ok")
		}
		return
	case Type_Generic:
		if is_in_doc_writer() {
			type_writer_appendc(w, "$")
			type_writer_append(
				w,
				raw_data(type.Generic.name),
				len(type.Generic.name),
			)
			type_writer_append_fmt(w, "-%d", type.Generic.id)
			if type.Generic.specialized != nil {
				type_writer_appendc(w, "/")
				write_type_to_canonical_string(w, type.Generic.specialized)
			}
		} else if type.Generic.specialized != nil {
			// If we have a specialized type, use that instead of panicking
			write_type_to_canonical_string(w, type.Generic.specialized)
		} else {
			// For unspecialized generics, use a generic placeholder string
			type_writer_appendc(w, "rawptr")
		}
		return
	case Type_Named:
		if type.Named.type_name != nil {
			write_canonical_entity_name(w, type.Named.type_name)
		} else {
			type_writer_append(w, raw_data(type.Named.name), len(type.Named.name))
		}
		return
	case Type_Tuple:
		type_writer_appendc(w, "params")
		write_canonical_params(w, type)
		return
	case:
		core_fmt.panicf(
			"unknown type kind %d %s",
			type.kind,
			type_strings[type.kind],
		)
	}
	return
}
