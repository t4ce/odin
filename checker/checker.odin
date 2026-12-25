package checker

import "../host"
import "core:container/priority_queue"
import "core:fmt"
import "core:mem"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:sync"
import "core:unicode/utf8"

DEBUG_CHECK_ALL_PROCEDURES :: true
global_procedure_body_in_worker_queue: bool
global_after_checking_procedure_bodies: bool
debugf_mutex: BlockingMutex
min_dep_basic_equal_procs: [Basic_COUNT]^Entity
min_dep_tasks: TaskGroup
collect_entity_worker_data: [^]CollectEntityWorkerData
tav_mutex_stripes: [TypeAndValueMutexStripes_COUNT]TypeAndValueMutexStripes
total_bodies_checked: int
check_procedure_bodies_worker_data: [^]CheckProcedureBodyWorkerData

CheckerTypePathFreelist :: struct {
	value: CheckerTypePath,
	next:  ^CheckerTypePathFreelist,
}

@(thread_local)
checker_type_path_free_list: ^CheckerTypePathFreelist

// gb_internal bool is_operand_value(Operand o)
is_operand_value :: proc(o: Operand) -> bool {
	#partial switch o.mode {
	case Addressing_Value,
	     Addressing_Context,
	     Addressing_Variable,
	     Addressing_Constant,
	     Addressing_MapIndex,
	     Addressing_OptionalOk,
	     Addressing_OptionalOkPtr,
	     Addressing_SoaVariable,
	     Addressing_SwizzleValue,
	     Addressing_SwizzleVariable:
		return true
	}
	return false
}

// gb_internal bool is_operand_nil(Operand o)
is_operand_nil :: proc(o: Operand) -> bool {
	return o.mode == Addressing_Value && o.type == t_untyped_nil
}

// gb_internal bool is_operand_uninit(Operand o)
is_operand_uninit :: proc(o: Operand) -> bool {
	return o.mode == Addressing_Value && o.type == t_untyped_uninit
}

// gb_internal bool check_rtti_type_disallowed(Token const &token, Type *type, char const *format)
check_rtti_type_disallowed_Token :: proc(
	token: Token,
	type: ^Type,
	format: cstring,
) -> bool {
	if build_context.no_rtti && type != nil {
		if is_type_any(type) {
			t := type_to_string(type)
			error(token, format, strings.to_string(t))
			gb_string_free(t)
			return true
		}
	}
	return false
}

// gb_internal bool check_rtti_type_disallowed(Ast *expr, Type *type, char const *format)
check_rtti_type_disallowed_Ast :: proc(
	expr: ^Ast,
	type: ^Type,
	format: cstring,
) -> bool {
	assert(expr != nil)
	return check_rtti_type_disallowed(ast_token(expr), type, format)
}

// gb_internal void scope_reserve(Scope *scope, isize count)
scope_reserve :: proc(scope: ^Scope, count: int) {
	scope_map_reserve(&scope.elements, 2 * count)
	// string_map_reserve(&scope->elements, 2*count);
}

// gb_internal void entity_graph_node_set_destroy(EntityGraphNodeSet *s)
entity_graph_node_set_destroy :: proc(s: ^EntityGraphNodeSet) {
	ptr_set_destroy(s)
}

// gb_internal void entity_graph_node_set_add(EntityGraphNodeSet *s, EntityGraphNode *n)
entity_graph_node_set_add :: proc(
	s: ^EntityGraphNodeSet,
	n: ^EntityGraphNode,
) {
	ptr_set_add(s, n)
}

// gb_internal void entity_graph_node_set_remove(EntityGraphNodeSet *s, EntityGraphNode *n)
// gb_internal bool entity_graph_node_set_exists(EntityGraphNodeSet *s, EntityGraphNode *n) {
// 	return ptr_set_exists(s, n);
// }
entity_graph_node_set_remove :: proc(
	s: ^EntityGraphNodeSet,
	n: ^EntityGraphNode,
) {
	ptr_set_remove(s, n)
}

// gb_internal void entity_graph_node_destroy(EntityGraphNode *n, gbAllocator a)
entity_graph_node_destroy :: proc(n: ^EntityGraphNode, a: Allocator) {
	entity_graph_node_set_destroy(&n.succ)
	mem.free(n, a)
}

// gb_internal int entity_source_order_cmp(Entity *x, Entity *y)
entity_source_order_cmp :: proc(x: ^Entity, y: ^Entity) -> i32 {
	if x == y {return 0}
	cmp: i32 = 0
	if x.pkg != y.pkg {
		order_x := x.pkg != nil ? x.pkg.order : 0
		order_y := y.pkg != nil ? y.pkg.order : 0
		cmp = numeric_cmp(order_x, order_y)
		if cmp != 0 {return cmp}
	}
	if x.file != y.file {
		if x.file != nil &&
		   y.file != nil &&
		   x.file.pkg != nil &&
		   x.file.pkg == y.file.pkg {
			// NOTE(bill): the same order as by name, as a package's files are sorted by it
			cmp = numeric_cmp(x.file.index_in_pkg, y.file.index_in_pkg)
		} else {
			fullpath_x, fullpath_y: string
			if x.file != nil {fullpath_x = x.file.fullpath}
			if y.file != nil {fullpath_y = y.file.fullpath}
			file_x := filename_from_path(fullpath_x)
			file_y := filename_from_path(fullpath_y)
			cmp = string_compare(file_x, file_y)
		}
		if cmp != 0 {return cmp}
	}
	cmp = numeric_cmp(x.order_in_src, y.order_in_src)
	if cmp != 0 {return cmp}
	return numeric_cmp(x.token.pos.offset, y.token.pos.offset)

	numeric_cmp :: proc(x, y: $T) -> i32 {
		if x < y {return -1} else if x > y {return +1}
		return 0
	}
}

// gb_internal int entity_graph_node_cmp(EntityGraphNode **data, isize i, isize j)
entity_graph_node_cmp :: proc(data: ^^EntityGraphNode, i: int, j: int) -> i32 {
	data := ([^]^EntityGraphNode)(data)
	x := data[i]
	y := data[j]
	if x.dep_count != y.dep_count {return x.dep_count < y.dep_count ? -1 : +1}
	return entity_source_order_cmp(x.entity, y.entity)
}

// gb_internal int entity_graph_node_source_order_cmp(EntityGraphNode **data, isize i, isize j)
entity_graph_node_source_order_cmp :: proc(
	data: ^^EntityGraphNode,
	i: int,
	j: int,
) -> i32 {
	data := ([^]^EntityGraphNode)(data)
	return entity_source_order_cmp(data[i].entity, data[j].entity)
}

// gb_internal void entity_graph_node_swap(EntityGraphNode **data, isize i, isize j)
entity_graph_node_swap :: proc(data: ^^EntityGraphNode, i: int, j: int) {
	data := ([^]^EntityGraphNode)(data)
	x := data[i]
	y := data[j]
	data[i] = y
	data[j] = x
	x.index = j
	y.index = i
}

// gb_internal void import_graph_node_set_destroy(ImportGraphNodeSet *s)
import_graph_node_set_destroy :: proc(s: ^ImportGraphNodeSet) {
	ptr_set_destroy(s)
}

// gb_internal void import_graph_node_set_add(ImportGraphNodeSet *s, ImportGraphNode *n)
import_graph_node_set_add :: proc(
	s: ^ImportGraphNodeSet,
	n: ^ImportGraphNode,
) {
	ptr_set_add(s, n)
}

// gb_internal ImportGraphNode *import_graph_node_create(gbAllocator a, AstPackage *pkg)
// gb_internal bool import_graph_node_set_exists(ImportGraphNodeSet *s, ImportGraphNode *n) {
// 	return ptr_set_exists(s, n);
// }
//
// gb_internal void import_graph_node_set_remove(ImportGraphNodeSet *s, ImportGraphNode *n) {
// 	ptr_set_remove(s, n);
// }
import_graph_node_create :: proc(
	a: Allocator,
	pkg: ^AstPackage,
) -> ^ImportGraphNode {
	n := permanent_alloc_item(ImportGraphNode)
	n.pkg = pkg
	n.scope = pkg.scope
	return n
}

// gb_internal void import_graph_node_destroy(ImportGraphNode *n, gbAllocator a)
import_graph_node_destroy :: proc(n: ^ImportGraphNode, a: Allocator) {
	import_graph_node_set_destroy(&n.pred)
	import_graph_node_set_destroy(&n.succ)
	mem.free(n, a)
}

// gb_internal int import_graph_node_cmp(ImportGraphNode **data, isize i, isize j)
import_graph_node_cmp :: proc(data: ^^ImportGraphNode, i: int, j: int) -> i32 {
	data := ([^]^ImportGraphNode)(data)
	x := data[i]
	y := data[j]
	assert(x != y)
	assert(x.scope != y.scope)
	xg := (sync.atomic_load(&x.scope.flags) & ScopeFlag_Global) != 0
	yg := (sync.atomic_load(&y.scope.flags) & ScopeFlag_Global) != 0
	if xg != yg {return xg ? -1 : +1}
	if x.dep_count < y.dep_count {return -1}
	if x.dep_count > y.dep_count {return +1}
	// NOTE: a total order, so the package order does not depend on parsing or hashing order
	return string_compare(x.pkg.fullpath, y.pkg.fullpath)
}

// gb_internal void import_graph_node_swap(ImportGraphNode **data, isize i, isize j)
import_graph_node_swap :: proc(data: ^^ImportGraphNode, i: int, j: int) {
	data := ([^]^ImportGraphNode)(data)
	x := data[i]
	y := data[j]
	data[i] = y
	data[j] = x
	x.index = j
	y.index = i
}

// gb_internal void init_decl_info(DeclInfo *d, Scope *scope, DeclInfo *parent)
init_decl_info :: proc(d: ^DeclInfo, scope: ^Scope, parent: ^DeclInfo) {
	d.parent = parent
	d.scope = scope
	ptr_set_init(&d.deps, 0)
	type_set_init(&d.type_info_deps, 0)
}

// gb_internal DeclInfo *make_decl_info(Scope *scope, DeclInfo *parent)
make_decl_info :: proc(scope: ^Scope, parent: ^DeclInfo) -> ^DeclInfo {
	d := permanent_alloc_item(DeclInfo)
	init_decl_info(d, scope, parent)
	return d
}

// gb_internal void init_decl_info_proc(DeclInfo *d, Ast *proc_lit)
init_decl_info_proc :: proc(d: ^DeclInfo, proc_lit: ^Ast) {
	d.proc_lit = proc_lit
	if d.proc_ == nil {
		p := permanent_alloc_item(ProcDeclInfo)
		p.nested_to_check.allocator = heap_allocator()
		p.asm_templates_to_check.allocator = heap_allocator()
		p.labels.allocator = heap_allocator()
		p.variadic_reuses.allocator = heap_allocator()
		p.variadic_reuse_max_align = 1
		d.proc_ = p
	}
}

// gb_internal void destroy_declaration_info(DeclInfo *d) {
// 	mutex_destroy(&d->proc_checked_mutex);
// 	ptr_set_destroy(&d->deps);
// 	array_free(&d->labels);
// }
//
// gb_internal bool decl_info_has_init(DeclInfo *d) {
// 	if (d->init_expr != nullptr) {
// 		return true;
// 	}
// 	if (d->proc_lit != nullptr) {
// 		switch (d->proc_lit->kind) {
// 		case_ast_node(pl, ProcLit, d->proc_lit);
// 			if (pl->body != nullptr) {
// 				return true;
// 			}
// 		case_end;
// 		}
// 	}
//
// 	return false;
// }
// gb_internal Scope *create_scope(CheckerInfo *info, Scope *parent)
create_scope :: proc(info: ^CheckerInfo, parent: ^Scope) -> ^Scope {
	s := permanent_alloc_item(Scope)
	s.parent = parent
	if parent != nil && parent != builtin_pkg.scope {
		prev_head_child := sync.atomic_load_explicit(&parent.head_child, .Acquire)
		for {
			sync.atomic_store_explicit(&s.next, prev_head_child, .Relaxed)
			observed, ok := sync.atomic_compare_exchange_weak_explicit(
				&parent.head_child,
				prev_head_child,
				s,
				.Acq_Rel,
				.Acquire,
			)
			if ok {break}
			prev_head_child = observed
		}
	}
	if parent != nil &&
	   (sync.atomic_load(&parent.flags) & ScopeFlag_ContextDefined) !=
		   0 {sync.atomic_or(&s.flags, ScopeFlag_ContextDefined)}
	return s
}

// gb_internal Scope *create_scope_from_file(CheckerInfo *info, AstFile *f)
create_scope_from_file :: proc(info: ^CheckerInfo, f: ^AstFile) -> ^Scope {
	assert(f != nil)
	assert(f.pkg != nil)
	assert(f.pkg.scope != nil)
	init_elements_capacity := max(
		DEFAULT_SCOPE_CAPACITY,
		2 * f.total_file_decl_count,
	)
	s := create_scope(info, f.pkg.scope)
	scope_reserve(s, init_elements_capacity)
	sync.atomic_or(&s.flags, ScopeFlag_File)
	s.file = f
	f.scope = s
	global_context :=
		f.feature_flags_set &&
		(f.feature_flags & OptInFeatureFlag_GlobalContext) != 0
	if global_context {sync.atomic_or(&s.flags, ScopeFlag_ContextDefined)} else {sync.atomic_and(&s.flags, ~u32(ScopeFlag_ContextDefined))}
	return s
}

// gb_internal Scope *create_scope_from_package(CheckerContext *c, AstPackage *pkg)
create_scope_from_package :: proc(
	c: ^CheckerContext,
	pkg: ^AstPackage,
) -> ^Scope {
	assert(pkg != nil)
	total_pkg_decl_count := 0
	for file in pkg.files {total_pkg_decl_count += file.total_file_decl_count}
	// isize init_elements_capacity = gb_max(DEFAULT_SCOPE_CAPACITY, 2*total_pkg_decl_count);
	s := create_scope(c.info, builtin_pkg.scope)
	scope_map_reserve(&s.elements, 2 * total_pkg_decl_count)
	// string_map_init(&s->elements, init_elements_capacity);
	sync.atomic_or(&s.flags, ScopeFlag_Pkg)
	s.pkg = pkg
	pkg.scope = s
	if pkg.fullpath == c.checker.parser.init_fullpath ||
	   pkg.kind == Package_Init {sync.atomic_or(&s.flags, ScopeFlag_Init)}
	if pkg.kind == Package_Runtime {sync.atomic_or(&s.flags, ScopeFlag_Global)}
	if (sync.atomic_load(&s.flags) & (ScopeFlag_Init | ScopeFlag_Global)) !=
	   0 {sync.atomic_or(&s.flags, ScopeFlag_HasBeenImported)}
	sync.atomic_or(&s.flags, ScopeFlag_ContextDefined)
	return s
}

// gb_internal void add_scope(CheckerContext *c, Ast *node, Scope *scope)
add_scope :: proc(c: ^CheckerContext, node: ^Ast, scope: ^Scope) {
	assert(node != nil)
	assert(scope != nil)
	scope.node = node
	#partial switch node.kind {
	case Ast_BlockStmt:
		node.BlockStmt.scope = scope
	case Ast_IfStmt:
		node.IfStmt.scope = scope
	case Ast_ForStmt:
		node.ForStmt.scope = scope
	case Ast_RangeStmt:
		node.RangeStmt.scope = scope
	case Ast_UnrollRangeStmt:
		node.UnrollRangeStmt.scope = scope
	case Ast_CaseClause:
		node.CaseClause.scope = scope
	case Ast_SwitchStmt:
		node.SwitchStmt.scope = scope
	case Ast_TypeSwitchStmt:
		node.TypeSwitchStmt.scope = scope
	case Ast_ProcType:
		node.ProcType.scope = scope
	case Ast_StructType:
		node.StructType.scope = scope
	case Ast_UnionType:
		node.UnionType.scope = scope
	case Ast_EnumType:
		node.EnumType.scope = scope
	case Ast_BitFieldType:
		node.BitFieldType.scope = scope
	case:
		fmt.panicf("Invalid node for add_scope: %s", ast_strings[node.kind])
	}
}

// gb_internal Scope *scope_of_node(Ast *node)
scope_of_node :: proc(node: ^Ast) -> ^Scope {
	if node == nil {return nil}
	#partial switch node.kind {
	case Ast_BlockStmt:
		return node.BlockStmt.scope
	case Ast_IfStmt:
		return node.IfStmt.scope
	case Ast_ForStmt:
		return node.ForStmt.scope
	case Ast_RangeStmt:
		return node.RangeStmt.scope
	case Ast_UnrollRangeStmt:
		return node.UnrollRangeStmt.scope
	case Ast_CaseClause:
		return node.CaseClause.scope
	case Ast_SwitchStmt:
		return node.SwitchStmt.scope
	case Ast_TypeSwitchStmt:
		return node.TypeSwitchStmt.scope
	case Ast_ProcType:
		return node.ProcType.scope
	case Ast_StructType:
		return node.StructType.scope
	case Ast_UnionType:
		return node.UnionType.scope
	case Ast_EnumType:
		return node.EnumType.scope
	case Ast_BitFieldType:
		return node.BitFieldType.scope
	}
	fmt.panicf("Invalid node for add_scope: %s", ast_strings[node.kind])
}

// gb_internal void check_open_scope(CheckerContext *c, Ast *node)
check_open_scope :: proc(c: ^CheckerContext, node: ^Ast) {
	node := unparen_expr(node)
	assert(node != nil)
	assert(node.kind == Ast_Invalid || is_ast_stmt(node) || is_ast_type(node))
	scope := create_scope(c.info, c.scope)
	add_scope(c, node, scope)
	#partial switch node.kind {
	case Ast_ProcType:
		sync.atomic_or(&scope.flags, ScopeFlag_Proc)
	case Ast_StructType,
	     Ast_EnumType,
	     Ast_UnionType,
	     Ast_BitSetType,
	     Ast_BitFieldType:
		sync.atomic_or(&scope.flags, ScopeFlag_Type)}
	if c.decl != nil && c.decl.proc_lit != nil {
		// NOTE(bill): numbered by position rather than in checking order, as that order varies
		// (e.g. with which caller instantiates a record first); 0 is the procedure's own scope
		scope.index =
			node.kind == Ast_ProcType ? 0 : 1 + ast_token(node).pos.offset
	}
	c.scope = scope
	c.state_flags |= StateFlag_bounds_check
}

// gb_internal void check_close_scope(CheckerContext *c)
check_close_scope :: proc(c: ^CheckerContext) {
	c.scope = c.scope.parent
}

// gb_internal Entity *scope_lookup_current(Scope *s, InternedString name, u32 hash)
scope_lookup_current :: proc(
	s: ^Scope,
	name: InternedString,
	hash: u32 = 0,
) -> ^Entity {
	// Entity **found = string_map_get(&s->elements, name);
	hash := hash
	if hash == 0 {
		hash = interned_string_hash(name)
	}
	found := scope_map_get(&s.elements, name, hash)
	if global_when_trial != nil {
		found = global_when_trial_lookup(s, name, hash, found)
	}
	if found != nil {
		return found
	}
	if s.placeholders != nil {
		return force_scope_placeholders(s, name, hash)
	}
	return nil
}

// gb_internal void scope_lookup_parent(Scope *scope, InternedString name, Scope **scope_, Entity **entity_, u32 hash)
scope_lookup_parent :: proc(
	scope: ^Scope,
	name: InternedString,
	scope_: ^^Scope,
	entity_: ^^Entity,
	hash: u32,
) {
	if scope != nil {
		gone_thru_proc := false
		gone_thru_package := false
		hash := hash
		if hash == 0 {
			hash = interned_string_hash(name)
		}
		for s := scope; s != nil; s = s.parent {
			found: ^Entity
			if (sync.atomic_load(&s.flags) & ScopeFlag_ReadOnly) != 0 {
				found = scope_map_get(&s.elements, name, hash)
			} else {
				rw_mutex_shared_lock(&s.mutex)
				found = scope_map_get(&s.elements, name, hash)
				rw_mutex_shared_unlock(&s.mutex)
			}
			if global_when_trial != nil {
				found = global_when_trial_lookup(s, name, hash, found)
			}
			if found == nil && s.placeholders != nil {
				found = force_scope_placeholders(s, name, hash)
			}
			if found != nil {
				e := found
				if gone_thru_proc {
					if e.kind == Entity_Label {
						continue
					}
					if e.kind == Entity_Variable {
						if (sync.atomic_load(&e.scope.flags) & ScopeFlag_File) != 0 {
							// Global variables are file to access
						} else if (sync.atomic_load(&e.flags) & EntityFlag_Static) != 0 {
							// Allow static/thread_local variables to be referenced
						} else {
							continue
						}
					}
				}

				if entity_ != nil {
					entity_^ = e
				}
				if scope_ != nil {
					scope_^ = s
				}
				return
			}

			if (sync.atomic_load(&s.flags) & ScopeFlag_Proc) != 0 {
				gone_thru_proc = true
			}
			if (sync.atomic_load(&s.flags) & ScopeFlag_Pkg) != 0 {
				gone_thru_package = true
			}
		}
	}
	if entity_ != nil {
		entity_^ = nil
	}
	if scope_ != nil {
		scope_^ = nil
	}
}

// gb_internal Entity *scope_lookup(Scope *s, InternedString interned, u32 hash)
scope_lookup :: proc(
	s: ^Scope,
	interned: InternedString,
	hash: u32,
) -> ^Entity {
	entity: ^Entity
	scope_lookup_parent(s, interned, nil, &entity, hash)
	return entity
}

// gb_internal Entity *scope_insert_with_name_no_mutex(Scope *s, InternedString name, u32 hash, Entity *entity)
scope_insert_with_name_no_mutex :: proc(
	s: ^Scope,
	name: InternedString,
	hash: u32,
	entity: ^Entity,
) -> ^Entity {
	if name.value == 0 {
		return nil
	}
	if (sync.atomic_load(&s.flags) & ScopeFlag_ReadOnly) != 0 {
		fmt.assertf(false, "%s", entity.token.string)
	}
	found: ^Entity
	result: ^Entity

	end: {
		found = scope_map_get(&s.elements, name, hash)

		if found != nil {
			if entity != found {
				result = found
			}
			break end
		}
		if s.parent != nil &&
		   (sync.atomic_load(&s.parent.flags) & ScopeFlag_Proc) != 0 {
			found = scope_map_get(&s.parent.elements, name, hash)
			if found != nil {
				if (sync.atomic_load(&found.flags) & EntityFlag_Result) != 0 {
					if entity != found {
						result = found
					}
					break end
				}
			}
		}

		scope_map_insert(&s.elements, name, hash, entity)
		if entity.scope == nil {
			entity.scope = s
		}
	}
	return result
}

// gb_internal Entity *scope_insert_with_name(Scope *s, InternedString name, u32 hash, Entity *entity)
scope_insert_with_name :: proc(
	s: ^Scope,
	name: InternedString,
	hash: u32,
	entity: ^Entity,
) -> ^Entity {
	if name.value == 0 {
		return nil
	}
	if (sync.atomic_load(&s.flags) & ScopeFlag_ReadOnly) != 0 {
		fmt.assertf(false, "%s", entity.token.string)
	}
	found: ^Entity
	result: ^Entity

	rw_mutex_lock(&s.mutex)

	end: {
		found = scope_map_get(&s.elements, name, hash)

		if found != nil {
			if entity != found {
				result = found
			}
			break end
		}
		if s.parent != nil &&
		   (sync.atomic_load(&s.parent.flags) & ScopeFlag_Proc) != 0 {
			rw_mutex_shared_lock(&s.parent.mutex)
			found = scope_map_get(&s.parent.elements, name, hash)
			if found != nil {
				if (sync.atomic_load(&found.flags) & EntityFlag_Result) != 0 {
					if entity != found {
						result = found
					}
					rw_mutex_shared_unlock(&s.parent.mutex)
					break end
				}
			}
			rw_mutex_shared_unlock(&s.parent.mutex)
		}

		scope_map_insert(&s.elements, name, hash, entity)
		if entity.scope == nil {
			entity.scope = s
		}
	}
	rw_mutex_unlock(&s.mutex)

	return result
}

// gb_internal Entity *scope_insert(Scope *s, Entity *entity)
scope_insert :: proc(s: ^Scope, entity: ^Entity) -> ^Entity {
	name := entity_interned_name(entity)
	hash := sync.atomic_load_explicit(&entity.interned_name_hash, .Relaxed)
	assert(hash != 0)
	return scope_insert_with_name(s, name, hash, entity)
}

// gb_internal Entity *scope_insert_no_mutex(Scope *s, Entity *entity)
scope_insert_no_mutex :: proc(s: ^Scope, entity: ^Entity) -> ^Entity {
	name := string_interner_insert(entity.token.string)
	hash := sync.atomic_load_explicit(&entity.interned_name_hash, .Relaxed)
	assert(hash != 0)
	return scope_insert_with_name_no_mutex(s, name, hash, entity)
}

// gb_internal GB_COMPARE_PROC(entity_variable_pos_cmp)
entity_variable_pos_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := (cast(^^Entity)a)^
	y := (cast(^^Entity)b)^

	return token_pos_cmp(x.token.pos, y.token.pos)
}

// gb_internal u64 check_vet_flags(CheckerContext *c)
check_vet_flags_CheckerContext :: proc(c: ^CheckerContext) -> u64 {
	file := c.file
	if file == nil &&
	   c.curr_proc_decl != nil &&
	   c.curr_proc_decl.proc_lit != nil {
		file = Ast_file(c.curr_proc_decl.proc_lit)
	}

	return ast_file_vet_flags(file)
}

// gb_internal u64 check_vet_flags(Ast *node)
check_vet_flags_Ast :: proc(node: ^Ast) -> u64 {
	file := Ast_file(node)
	return ast_file_vet_flags(file)
}

// gb_internal u64 check_feature_flags(CheckerContext *c, Ast *node)
check_feature_flags_CheckerContext :: proc(
	c: ^CheckerContext,
	node: ^Ast,
) -> u64 {
	file := c.file
	if file == nil &&
	   c.curr_proc_decl != nil &&
	   c.curr_proc_decl.proc_lit != nil {
		file = Ast_file(c.curr_proc_decl.proc_lit)
	}
	if file == nil {
		file = Ast_file(node)
	}
	if file != nil && file.feature_flags_set {
		return file.feature_flags
	}
	return 0
}

// gb_internal u64 check_feature_flags(Entity *e)
check_feature_flags_Entity :: proc(e: ^Entity) -> u64 {
	if e == nil {
		return 0
	}
	file: ^AstFile
	if e.file == nil {
		file = e.file
	}
	if file == nil {
		if e.decl_info != nil && e.decl_info.decl_node != nil {
			file = Ast_file(e.decl_info.decl_node)
		}
	}
	if file != nil && file.feature_flags_set {
		return file.feature_flags
	}
	return 0
}

// gb_internal GB_COMPARE_PROC(vetted_entity_variable_pos_cmp)
vetted_entity_variable_pos_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	x := (cast(^VettedEntity)a).entity
	y := (cast(^VettedEntity)b).entity
	assert(x != nil)
	assert(y != nil)

	return token_pos_cmp(x.token.pos, y.token.pos)
}

// gb_internal bool check_vet_shadowing_assignment(Checker *c, Entity *shadowed, Ast *expr)
check_vet_shadowing_assignment :: proc(
	c: ^Checker,
	shadowed: ^Entity,
	expr: ^Ast,
) -> bool {
	init := unparen_expr(expr)
	if init == nil {
		return false
	}
	if init.kind == Ast_Ident {
		// TODO(bill): Which logic is better? Same name or same entity
		// bool ignore = init->Ident.token.string == name;
		ignore := sync.atomic_load(&init.Ident.entity) == shadowed
		if ignore {
			return true
		}
	} else if init.kind == Ast_TernaryIfExpr {
		x := check_vet_shadowing_assignment(c, shadowed, init.TernaryIfExpr.x)
		y := check_vet_shadowing_assignment(c, shadowed, init.TernaryIfExpr.y)
		if x || y {
			return true
		}
	}

	return false
}

// gb_internal bool check_vet_shadowing(Checker *c, Entity *e, VettedEntity *ve)
check_vet_shadowing :: proc(
	c: ^Checker,
	e: ^Entity,
	ve: ^VettedEntity,
) -> bool {
	if e.kind != Entity_Variable {
		return false
	}
	name := e.token.string
	if name == "_" {
		return false
	}
	if (sync.atomic_load(&e.flags) & EntityFlag_Param) != 0 {
		return false
	}

	if (sync.atomic_load(&e.scope.flags) &
		   (ScopeFlag_Global | ScopeFlag_File | ScopeFlag_Proc)) !=
	   0 {
		return false
	}

	parent := e.scope.parent
	if (sync.atomic_load(&parent.flags) & (ScopeFlag_Global | ScopeFlag_File)) !=
	   0 {
		return false
	}

	interned := entity_interned_name(e)
	shadowed := scope_lookup(
		parent,
		interned,
		sync.atomic_load(&e.interned_name_hash),
	)
	if shadowed == nil {
		return false
	}
	if shadowed.kind != Entity_Variable {
		return false
	}

	if (sync.atomic_load(&shadowed.scope.flags) &
		   (ScopeFlag_Global | ScopeFlag_File)) !=
	   0 {
		// return false;
	}

	// NOTE(bill): The entities must be in the same file
	if e.token.pos.file_id != shadowed.token.pos.file_id {
		return false
	}
	// NOTE(bill): The shaded identifier must appear before this one to be an
	// instance of shadowing
	if token_pos_cmp(shadowed.token.pos, e.token.pos) > 0 {
		return false
	}
	// NOTE(bill): If the types differ, don't complain
	if !are_types_identical(e.type, shadowed.type) {
		return false
	}

	// NOTE(bill): Ignore intentional redeclaration
	// x := x
	// Suggested in issue #637 (2020-05-11)
	// Also allow the following
	// x := x if cond else y
	// x := z if cond else x
	if (sync.atomic_load(&e.flags) & EntityFlag_Using) == 0 &&
	   e.kind == Entity_Variable {
		if check_vet_shadowing_assignment(c, shadowed, e.Variable.init_expr) {
			return false
		}
	}

	ve^ = {}
	ve.kind = VettedEntity_Shadowed
	ve.entity = e
	ve.other = shadowed
	return true
}

// gb_internal bool check_vet_unused(Checker *c, Entity *e, VettedEntity *ve)
check_vet_unused :: proc(c: ^Checker, e: ^Entity, ve: ^VettedEntity) -> bool {
	if (sync.atomic_load(&e.flags) & EntityFlag_Used) == 0 {
		#partial switch e.kind {
		case Entity_Variable:
			if (sync.atomic_load(&e.scope.flags) &
				   (ScopeFlag_Global | ScopeFlag_Type | ScopeFlag_File)) !=
			   0 {
				return false
			} else if (sync.atomic_load(&e.flags) & EntityFlag_Static) != 0 {
				// ignore these for the time being
				return false
			}
			fallthrough
		case Entity_ImportName, Entity_LibraryName:
			ve^ = {}
			ve.kind = VettedEntity_Unused
			ve.entity = e
			return true
		}
	}
	return false
}

// gb_internal void check_scope_usage_internal(Checker *c, Scope *scope, u64 vet_flags, bool per_entity)
check_scope_usage_internal :: proc(
	c: ^Checker,
	scope: ^Scope,
	vet_flags: u64,
	per_entity: bool,
) {
	vet_flags := vet_flags
	original_vet_flags := vet_flags
	vetted_entities := make([dynamic]VettedEntity, temporary_allocator())
	defer delete(vetted_entities)
	rw_mutex_shared_lock(&scope.mutex)
	it := scope_map_begin(&scope.elements)
	end := scope_map_end(&scope.elements)
	for !ScopeMapIterator_operator_equal(&it, end) {
		entry := ScopeMapIterator_operator_cast(&it)
		e := entry[0].value
		defer ScopeMapIterator_operator_increment(&it)
		if e == nil {continue}
		vet_flags = original_vet_flags
		if per_entity {vet_flags = ast_file_vet_flags(e.file)}
		vet_unused := (vet_flags & VetFlag_Unused) != 0
		vet_shadowing := (vet_flags & (VetFlag_Shadowing | VetFlag_Using)) != 0
		vet_unused_procedures := (vet_flags & VetFlag_UnusedProcedures) != 0
		if vet_unused_procedures &&
		   e.pkg != nil &&
		   e.pkg.kind == Package_Runtime {vet_unused_procedures = false}
		ve_unused: VettedEntity
		ve_shadowed: VettedEntity
		is_unused := false
		if vet_unused && check_vet_unused(c, e, &ve_unused) {
			is_unused = true
		} else if vet_unused_procedures && e.kind == Entity_Procedure {
			if (sync.atomic_load(&e.flags) & EntityFlag_Used) != 0 {is_unused = false
			} else if (sync.atomic_load(&e.flags) & EntityFlag_Require) != 0 {is_unused = false
			} else if (sync.atomic_load(&e.flags) & EntityFlag_Init) != 0 {is_unused = false
			} else if (sync.atomic_load(&e.flags) & EntityFlag_Fini) != 0 {is_unused = false
			} else if e.Procedure.is_export {is_unused = false
			} else if e.pkg != nil &&
			   e.pkg.kind == Package_Init &&
			   e.token.string == "main" {is_unused = false
			} else {is_unused = true; ve_unused.kind = VettedEntity_Unused
				ve_unused.entity = e}
		}
		is_shadowed := vet_shadowing && check_vet_shadowing(c, e, &ve_shadowed)
		if is_unused && is_shadowed {
			ve_both := ve_shadowed
			ve_both.kind = VettedEntity_Shadowed_And_Unused
			append(&vetted_entities, ve_both)
		} else if is_unused {append(&vetted_entities, ve_unused)
		} else if is_shadowed {append(&vetted_entities, ve_shadowed)
		} else if e.kind == Entity_Variable &&
		   ((sync.atomic_load(&e.flags) &
						   (EntityFlag_Param |
								   EntityFlag_Using |
								   EntityFlag_Static |
								   EntityFlag_Field)) ==
					   0 ||
				   (sync.atomic_load(&e.flags) & EntityFlag_Result) != 0) &&
		   !e.Variable.is_global {
			sz := type_size_of(e.type)
			// TODO(bill): When is a good size warn?
			// Is >256 KiB good enough?
			if sz > 1 << 18 {
				is_ref := false
				if (sync.atomic_load(&e.flags) & EntityFlag_ForValue) !=
				   0 {is_ref = type_deref(e.Variable.for_loop_parent_type) != nil
				} else if (sync.atomic_load(&e.flags) & EntityFlag_SwitchValue) !=
				   0 {is_ref = (sync.atomic_load(&e.flags) & EntityFlag_Value) == 0}
				if !is_ref {
					type_str := type_to_string(e.type)
					warning(
						e.token,
						"Declaration of '%s' may cause a stack overflow due to its type '%s' having a size of %d bytes",
						e.token.string,
						strings.to_string(type_str),
						sz,
					)
					gb_string_free(type_str)
				}
			}
		}
	}
	rw_mutex_shared_unlock(&scope.mutex)
	sort_vetted_entities(vetted_entities[:])
	for ve in vetted_entities {
		e := ve.entity
		other := ve.other
		name := e.token.string
		vet_flags = original_vet_flags
		if per_entity {vet_flags = ast_file_vet_flags(e.file)}
		if ve.kind == VettedEntity_Shadowed_And_Unused {
			error(
				e.token,
				"'%s' declared but not used, possibly shadows declaration at line %d",
				name,
				other.token.pos.line,
			)
		} else if vet_flags != 0 {
			#partial switch ve.kind {
			case VettedEntity_Unused:
				if e.kind == Entity_Variable &&
				   (vet_flags & VetFlag_UnusedVariables) !=
					   0 {error(e.token, "'%s' declared but not used", name)}
				if e.kind == Entity_Procedure &&
				   (vet_flags & VetFlag_UnusedProcedures) !=
					   0 {error(e.token, "'%s' declared but not used", name)}
				if (e.kind == Entity_ImportName || e.kind == Entity_LibraryName) &&
				   (vet_flags & VetFlag_UnusedImports) !=
					   0 {error(e.token, "'%s' declared but not used", name)}
			case VettedEntity_Shadowed:
				if (vet_flags & (VetFlag_Shadowing | VetFlag_Using)) != 0 &&
				   (sync.atomic_load(&e.flags) & EntityFlag_Using) !=
					   0 {error(e.token, "Declaration of '%s' from 'using' shadows declaration at line %d", name, other.token.pos.line)
				} else if (vet_flags & VetFlag_Shadowing) !=
				   0 {error(e.token, "Declaration of '%s' shadows declaration at line %d", name, other.token.pos.line)}
			}
		}
	}
	sort_vetted_entities :: proc(items: []VettedEntity) {
		base := 0
		limit := len(items)
		stack: [64]int
		stack_ptr := 0
		for {
			if limit - base > 8 {
				i := base + 1
				j := limit - 1
				items[(limit - base) / 2 + base], items[base] =
					items[base], items[(limit - base) / 2 + base]
				if vetted_entity_variable_pos_cmp(&items[i], &items[j]) >
				   0 {items[i], items[j] = items[j], items[i]}
				if vetted_entity_variable_pos_cmp(&items[base], &items[j]) >
				   0 {items[base], items[j] = items[j], items[base]}
				if vetted_entity_variable_pos_cmp(&items[i], &items[base]) >
				   0 {items[i], items[base] = items[base], items[i]}
				for {
					i += 1
					for vetted_entity_variable_pos_cmp(&items[i], &items[base]) <
					    0 {i += 1}
					j -= 1
					for vetted_entity_variable_pos_cmp(&items[j], &items[base]) >
					    0 {j -= 1}
					if i > j {break}
					items[i], items[j] = items[j], items[i]
				}
				items[base], items[j] = items[j], items[base]
				if j - base > limit - i {
					stack[stack_ptr], stack[stack_ptr + 1] = base, j
					stack_ptr += 2
					base = i
				} else {
					stack[stack_ptr], stack[stack_ptr + 1] = i, limit
					stack_ptr += 2
					limit = j
				}
			} else {
				j := base
				for i := j + 1; i < limit; j, i = i, i + 1 {
					for vetted_entity_variable_pos_cmp(&items[j], &items[j + 1]) > 0 {
						items[j], items[j + 1] = items[j + 1], items[j]
						if j == base {break}
						j -= 1
					}
				}
				if stack_ptr == 0 {break}
				stack_ptr -= 2
				base, limit = stack[stack_ptr], stack[stack_ptr + 1]
			}
		}
	}
}

// gb_internal void check_scope_usage(Checker *c, Scope *scope, u64 vet_flags)
check_scope_usage :: proc(c: ^Checker, scope: ^Scope, vet_flags: u64) {
	check_scope_usage_internal(c, scope, vet_flags, false)
	for child := sync.atomic_load(&scope.head_child); child != nil; child = sync.atomic_load(&child.next) {
		if (sync.atomic_load(&child.flags) & (ScopeFlag_Proc | ScopeFlag_Type | ScopeFlag_File)) !=
		   0 {
			// Ignore these
		} else {check_scope_usage(c, child, vet_flags)}
	}
}

// gb_internal void add_dependency(CheckerInfo *info, DeclInfo *d, Entity *e)
add_dependency :: proc(info: ^CheckerInfo, d: ^DeclInfo, e: ^Entity) {
	rw_mutex_lock(&d.deps_mutex)
	ptr_set_add(&d.deps, e)
	rw_mutex_unlock(&d.deps_mutex)
}

// gb_internal void add_type_info_dependency(CheckerInfo *info, DeclInfo *d, Type *type)
add_type_info_dependency :: proc(
	info: ^CheckerInfo,
	d: ^DeclInfo,
	type: ^Type,
) {
	type := type
	if d == nil || type == nil {return}
	if type.kind == Type_Named {
		e := type.Named.type_name
		if e.TypeName.is_type_alias {type = type.Named.base}
	}
	rw_mutex_lock(&d.type_info_deps_mutex)
	type_set_add(&d.type_info_deps, type)
	rw_mutex_unlock(&d.type_info_deps_mutex)
}

// gb_internal void poly_dep_capture_entity(CheckerContext *c, Entity *e)
poly_dep_capture_entity :: proc(c: ^CheckerContext, e: ^Entity) {
	for cap := c.poly_dep_capture; cap != nil; cap = cap.parent {
		if cap.decl != c.decl {continue}
		found := false
		for dep in cap.deps {if dep == e {found = true; break}}
		if !found {append(&cap.deps, e)}
	}
}

// gb_internal void poly_dep_capture_type_info(CheckerContext *c, Type *t)
poly_dep_capture_type_info :: proc(c: ^CheckerContext, t: ^Type) {
	for cap := c.poly_dep_capture; cap != nil; cap = cap.parent {
		if cap.decl != c.decl {continue}
		found := false
		for dep in cap.type_info_deps {if dep == t {found = true; break}}
		if !found {append(&cap.type_info_deps, t)}
	}
}

// gb_internal void poly_dep_capture_unreplayable(CheckerContext *c)
poly_dep_capture_unreplayable :: proc(c: ^CheckerContext) {
	for cap := c.poly_dep_capture; cap != nil; cap = cap.parent {
		if cap.decl == c.decl {cap.unreplayable = true}
	}
}

// gb_internal AstPackage **find_package_by_path(CheckerInfo *info, String path)
find_package_by_path :: proc(
	info: ^CheckerInfo,
	path: string,
) -> ^^AstPackage {
	found := string_map_get(&info.packages, path)
	if found == nil {
		pkg := find_package_by_identity(path)
		if pkg != nil {found = string_map_get(&info.packages, pkg.fullpath)}
	}
	return found
}

// gb_internal AstPackage *get_runtime_package(CheckerInfo *info)
get_runtime_package :: proc(info: ^CheckerInfo) -> ^AstPackage {
	id, _, err := host.source_resolve_package(global_entry_source_id, "base:runtime", heap_allocator())
	found := find_package_by_source_id_identity(id)
	if found != nil {
		if p := string_map_get(&info.packages, found.fullpath); p != nil do found = p^
	}
	if found == nil {
		fmt.assertf(found != nil, "Missing core package runtime (resolve error=%v)", err)
	}
	return found
}

// gb_internal AstPackage *get_core_package(CheckerInfo *info, String name)
get_core_package :: proc(info: ^CheckerInfo, name: string) -> ^AstPackage {
	if name == "runtime" {return get_runtime_package(info)}
	spec := strings.concatenate({"core:", name}, heap_allocator())
	defer delete(spec, heap_allocator())
	id, _, err := host.source_resolve_package(global_entry_source_id, spec, heap_allocator())
	found := find_package_by_source_id_identity(id)
	if found != nil {
		if p := string_map_get(&info.packages, found.fullpath); p != nil do found = p^
	}
	if found == nil {
		host.eprintf("Name: %s\n", name)
		for entry in info.packages.entries {host.eprintf("%s\n", entry.key)}
		fmt.assertf(found != nil, "Missing core package %s (resolve error=%v)", name, err)
	}
	return found
}

// gb_internal AstPackage *try_get_core_package(CheckerInfo *info, String name)
try_get_core_package :: proc(info: ^CheckerInfo, name: string) -> ^AstPackage {
	if name == "runtime" {return get_runtime_package(info)}
	spec := strings.concatenate({"core:", name}, heap_allocator())
	defer delete(spec, heap_allocator())
	id, _, err := host.source_resolve_package(global_entry_source_id, spec, heap_allocator())
	if err != .None do return nil
	found := find_package_by_source_id_identity(id)
	if found == nil do return nil
	p := string_map_get(&info.packages, found.fullpath)
	if p == nil do return nil
	return p^
}

// gb_internal void add_package_dependency(CheckerContext *c, char const *package_name, char const *name, bool required=false)
add_package_dependency :: proc(
	c: ^CheckerContext,
	package_name: cstring,
	name: cstring,
	required: bool = false,
) {
	n := string(name)
	hash: u32
	key := string_interner_insert(n, 0, &hash)
	p := get_core_package(&c.checker.info, string(package_name))
	e := scope_lookup(p.scope, key, hash)
	assert(e != nil, string(name))
	assert(c.decl != nil)
	sync.atomic_or(&e.flags, EntityFlag_Used)
	if required {sync.atomic_or(&e.flags, EntityFlag_Require)}
	add_dependency(c.info, c.decl, e)
	poly_dep_capture_entity(c, e)
}

// gb_internal void try_to_add_package_dependency(CheckerContext *c, char const *package_name, char const *name)
try_to_add_package_dependency :: proc(
	c: ^CheckerContext,
	package_name: cstring,
	name: cstring,
) {
	n := string(name)
	hash: u32
	key := string_interner_insert(n, 0, &hash)
	p := get_core_package(&c.checker.info, string(package_name))
	e := scope_lookup(p.scope, key, hash)
	if e == nil {return}
	assert(c.decl != nil)
	sync.atomic_or(&e.flags, EntityFlag_Used)
	add_dependency(c.info, c.decl, e)
	poly_dep_capture_entity(c, e)
}

// gb_internal char const *runtime_default_hasher_fixed_name(CheckerInfo *info)
runtime_default_hasher_fixed_name :: proc(info: ^CheckerInfo) -> cstring {
	e := scope_lookup_current(
		info.runtime_package.scope,
		string_interner_insert("default_hasher_fixed"),
	)
	return e != nil ? "default_hasher_fixed" : "default_hasher"
}

// gb_internal void add_declaration_dependency(CheckerContext *c, Entity *e)
add_declaration_dependency :: proc(c: ^CheckerContext, e: ^Entity) {
	if e == nil {return}
	if (sync.atomic_load(&e.flags) & EntityFlag_Disabled) != 0 {
		// ignore the dependencies if it has been `@(disabled=true)`
		return
	}
	if e.decl_info == nil &&
	   e.scope != nil &&
	   (sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg | ScopeFlag_Global)) ==
		   0 {
		// NOTE(bill): local variables, constants, or labels (most of what are used) has no declaration and thus depends on nothing
		#partial switch e.kind {
		case Entity_Variable:
			if (sync.atomic_load(&e.flags) & EntityFlag_Static) != 0 {break}
			if e.Variable.is_global ||
			   len(e.Variable.thread_local_model) != 0 {break}
			if !e.Variable.is_foreign { 	// as its library is needed
				return
			}
		case Entity_Constant, Entity_Label:
			return
		}
	}
	if c.decl !=
	   nil {add_dependency(c.info, c.decl, e); poly_dep_capture_entity(c, e)}
}

// gb_internal Entity *add_global_entity(Entity *entity, Scope *scope=builtin_pkg->scope)
add_global_entity :: proc(entity: ^Entity, scope: ^Scope) -> ^Entity {
	name := entity.token.string
	defer sync.atomic_store(&entity.state, EntityState_Resolved)
	for ch in name {
		if ch == ' ' {return entity} 	// NOTE(bill): Usually an 'untyped thing'
	}
	if scope_insert(scope, entity) != nil {compiler_error("double declaration")}
	return entity
}

// gb_internal void add_global_constant(char const *name, Type *type, ExactValue value)
add_global_constant :: proc(name: cstring, type: ^Type, value: ExactValue) {
	entity := alloc_entity(Entity_Constant, nil, make_token_ident(name), type)
	entity.Constant.value = value
	add_global_entity(entity, builtin_pkg.scope)
}

// gb_internal void add_global_string_constant(char const *name, String const &value)
add_global_string_constant :: proc(name: cstring, value: string) {
	add_global_constant(name, t_untyped_string, exact_value_string(value))
}

// gb_internal void add_global_bool_constant(char const *name, bool value)
add_global_bool_constant :: proc(name: cstring, value: bool) {
	add_global_constant(name, t_untyped_bool, exact_value_bool(value))
}

// gb_internal void add_global_type_entity(String name, Type *type)
add_global_type_entity :: proc(name: string, type: ^Type) {
	add_global_entity(
		alloc_entity_type_name(nil, make_token_ident(name), type),
		builtin_pkg.scope,
	)
}

// gb_internal AstPackage *create_builtin_package(char const *name)
create_builtin_package :: proc(name: cstring) -> ^AstPackage {
	a := permanent_allocator()
	_ = a
	pkg := permanent_alloc_item(AstPackage)
	pkg.name = string(name)
	pkg.kind = Package_Builtin
	pkg.scope = create_scope(nil, nil)
	sync.atomic_or(&pkg.scope.flags, ScopeFlag_Pkg | ScopeFlag_Global | ScopeFlag_Builtin)
	pkg.scope.pkg = pkg
	return pkg
}

// gb_internal Slice<Entity *> add_global_enum_type(String const &type_name, GlobalEnumValue *values, isize value_count, Type **enum_type_ = nullptr, Type *backing_type = nullptr)
add_global_enum_type :: proc(
	type_name: string,
	values: ^GlobalEnumValue,
	value_count: int,
	enum_type_: ^^Type = nil,
	backing_type: ^Type = nil,
) -> []^Entity {
	scope := create_scope(nil, builtin_pkg.scope)
	entity := alloc_entity_type_name(
		scope,
		make_token_ident(type_name),
		nil,
		EntityState_Resolved,
	)
	enum_type := alloc_type_enum()
	named_type := alloc_type_named(type_name, enum_type, entity)
	set_base_type(named_type, enum_type)
	enum_type.Enum.base_type = backing_type if backing_type != nil else t_int
	enum_type.Enum.scope = scope
	entity.type = named_type

	fields := make(
		[dynamic]^Entity,
		value_count,
		value_count,
		permanent_allocator(),
	)
	for i in 0 ..< value_count {
		value := ([^]GlobalEnumValue)(values)[i].value
		e := alloc_entity_constant(
			scope,
			make_token_ident(([^]GlobalEnumValue)(values)[i].name),
			named_type,
			exact_value_i64(value),
		)
		sync.atomic_or(&e.flags, EntityFlag_Visited)
		sync.atomic_store(&e.state, EntityState_Resolved)
		fields[i] = e

		ie := scope_insert(scope, e)
		assert(ie == nil)
	}

	enum_type.Enum.fields = fields
	enum_type.Enum.min_value_index = 0
	enum_type.Enum.max_value_index = value_count - 1
	enum_type.Enum.min_value = &enum_type.Enum.fields[enum_type.Enum.min_value_index].Constant.value
	enum_type.Enum.max_value = &enum_type.Enum.fields[enum_type.Enum.max_value_index].Constant.value

	if enum_type_ != nil {
		enum_type_^ = named_type
	}
	return fields[:]
}

// gb_internal void add_global_enum_constant(Slice<Entity *> const &fields, char const *name, i64 value)
add_global_enum_constant :: proc(
	fields: []^Entity,
	name: cstring,
	value: i64,
) {
	for field in fields {
		assert(field.kind == Entity_Constant)
		if value == exact_value_to_i64(field.Constant.value) {
			add_global_constant(name, field.type, field.Constant.value)
			return
		}
	}
	fmt.panicf("Unfound enum value for global constant: %s %d", name, value)
}

// gb_internal Type *add_global_type_name(Scope *scope, String const &type_name, Type *backing_type)
add_global_type_name :: proc(
	scope: ^Scope,
	type_name: string,
	backing_type: ^Type,
) -> ^Type {
	e := alloc_entity_type_name(
		scope,
		make_token_ident(type_name),
		nil,
		EntityState_Resolved,
	)
	named_type := alloc_type_named(type_name, backing_type, e)
	e.type = named_type
	set_base_type(named_type, backing_type)
	if scope_insert(scope, e) != nil {
		compiler_error("double declaration of %s", e.token.string)
	}
	return named_type
}

// gb_internal i64 odin_compile_timestamp(void)
odin_compile_timestamp :: proc() -> i64 {
	us_after_1601 :=
		host.api->time_now() / 1000 + 11644473600000000
	us_after_1970 := us_after_1601 - 11644473600000000
	ns_after_1970 := us_after_1970 * 1000
	return ns_after_1970
}

// gb_internal void init_universal(void)
init_universal :: proc() {
	bc := &build_context

	builtin_pkg = create_builtin_package("builtin")
	intrinsics_pkg = create_builtin_package("intrinsics")

	// Types
	for i in 0 ..< len(basic_types) {
		basic_types[i].kind = Type_Basic
		basic_types[i].Basic = basic_type_table[i]

		name := basic_types[i].Basic.name
		if build_context.bedrock {
			if (basic_types[i].Basic.flags & BasicFlag_Integer) != 0 &&
			   basic_types[i].Basic.size == 16 {
				// disallow 128-bit integers
				continue
			}
		}

		add_global_type_entity(name, &basic_types[i])
	}
	add_global_type_entity("byte", &basic_types[int(Basic_u8)])

	{
		equal_args := [2]^Type{t_rawptr, t_rawptr}
		t_equal_proc = alloc_type_proc_from_types(
			&equal_args[0],
			len(equal_args),
			t_bool,
			false,
			ProcCC_Contextless,
		)

		hasher_args := [2]^Type{t_rawptr, t_uintptr}
		t_hasher_proc = alloc_type_proc_from_types(
			&hasher_args[0],
			len(hasher_args),
			t_uintptr,
			false,
			ProcCC_Contextless,
		)

		map_get_args := [3]^Type { /*map*/
			t_rawptr, /*hash*/
			t_uintptr, /*key*/
			t_rawptr,
		}
		t_map_get_proc = alloc_type_proc_from_types(
			&map_get_args[0],
			len(map_get_args),
			t_rawptr,
			false,
			ProcCC_Contextless,
		)
	}

	// Constants
	add_global_entity(alloc_entity_nil("nil", t_untyped_nil), builtin_pkg.scope)

	add_global_bool_constant("true", true)
	add_global_bool_constant("false", false)

	add_global_string_constant("ODIN_VENDOR", bc.ODIN_VENDOR)
	add_global_string_constant("ODIN_VERSION", bc.ODIN_VERSION)
	add_global_string_constant("ODIN_ROOT", path_prefix_map_apply(bc.ODIN_ROOT))
	add_global_string_constant(
		"ODIN_BUILD_PROJECT_NAME",
		bc.ODIN_BUILD_PROJECT_NAME,
	)

	add_global_bool_constant("ODIN_BEDROCK", bc.bedrock)

	{
		values := [int(Windows_Subsystem_COUNT)]GlobalEnumValue {
			{"Unknown", i64(Windows_Subsystem_UNKNOWN)},
			{"Boot_Application", i64(Windows_Subsystem_BOOT_APPLICATION)},
			{"Console", i64(Windows_Subsystem_CONSOLE)},
			{"EFI_Application", i64(Windows_Subsystem_EFI_APPLICATION)},
			{
				"EFI_Boot_Service_Driver",
				i64(Windows_Subsystem_EFI_BOOT_SERVICE_DRIVER),
			},
			{"EFI_Rom", i64(Windows_Subsystem_EFI_ROM)},
			{"EFI_Runtime_Driver", i64(Windows_Subsystem_EFI_RUNTIME_DRIVER)},
			{"Native", i64(Windows_Subsystem_NATIVE)},
			{"Posix", i64(Windows_Subsystem_POSIX)},
			{"Windows", i64(Windows_Subsystem_WINDOWS)},
			{"Windows_CE", i64(Windows_Subsystem_WINDOWSCE)},
		}

		fields := add_global_enum_type(
			"Odin_Windows_Subsystem_Type",
			&values[0],
			len(values),
		)
		add_global_enum_constant(
			fields,
			"ODIN_WINDOWS_SUBSYSTEM",
			i64(bc.ODIN_WINDOWS_SUBSYSTEM),
		)
		add_global_string_constant(
			"ODIN_WINDOWS_SUBSYSTEM_STRING",
			windows_subsystem_names[int(bc.ODIN_WINDOWS_SUBSYSTEM)],
		)
	}

	{
		values := [int(TargetOs_COUNT)]GlobalEnumValue {
			{"Unknown", i64(TargetOs_Invalid)},
			{"Windows", i64(TargetOs_windows)},
			{"Darwin", i64(TargetOs_darwin)},
			{"Linux", i64(TargetOs_linux)},
			{"FreeBSD", i64(TargetOs_freebsd)},
			{"OpenBSD", i64(TargetOs_openbsd)},
			{"NetBSD", i64(TargetOs_netbsd)},
			{"WASI", i64(TargetOs_wasi)},
			{"JS", i64(TargetOs_js)},
			{"Orca", i64(TargetOs_orca)},
			{"Freestanding", i64(TargetOs_freestanding)},
		}

		fields := add_global_enum_type("Odin_OS_Type", &values[0], len(values))
		add_global_enum_constant(fields, "ODIN_OS", i64(bc.metrics.os))
		add_global_string_constant(
			"ODIN_OS_STRING",
			target_os_names[int(bc.metrics.os)],
		)
	}

	{
		values := [int(TargetArch_COUNT)]GlobalEnumValue {
			{"Unknown", i64(TargetArch_Invalid)},
			{"amd64", i64(TargetArch_amd64)},
			{"i386", i64(TargetArch_i386)},
			{"arm32", i64(TargetArch_arm32)},
			{"arm64", i64(TargetArch_arm64)},
			{"wasm32", i64(TargetArch_wasm32)},
			{"wasm64p32", i64(TargetArch_wasm64p32)},
			{"riscv64", i64(TargetArch_riscv64)},
		}

		fields := add_global_enum_type("Odin_Arch_Type", &values[0], len(values))
		add_global_enum_constant(fields, "ODIN_ARCH", i64(bc.metrics.arch))
		add_global_string_constant(
			"ODIN_ARCH_STRING",
			target_arch_names[int(bc.metrics.arch)],
		)
	}

	add_global_string_constant(
		"ODIN_MICROARCH_STRING",
		get_final_microarchitecture(),
	)

	{
		values := [int(BuildMode_COUNT)]GlobalEnumValue {
			{"Executable", i64(BuildMode_Executable)},
			{"Dynamic", i64(BuildMode_DynamicLibrary)},
			{"Static", i64(BuildMode_StaticLibrary)},
			{"Object", i64(BuildMode_Object)},
			{"Assembly", i64(BuildMode_Assembly)},
			{"LLVM_IR", i64(BuildMode_LLVM_IR)},
		}

		fields := add_global_enum_type(
			"Odin_Build_Mode_Type",
			&values[0],
			len(values),
		)
		add_global_enum_constant(fields, "ODIN_BUILD_MODE", i64(bc.build_mode))
	}

	{
		values := [int(TargetEndian_COUNT)]GlobalEnumValue {
			{"Little", i64(TargetEndian_Little)},
			{"Big", i64(TargetEndian_Big)},
		}

		fields := add_global_enum_type("Odin_Endian_Type", &values[0], len(values))
		add_global_enum_constant(
			fields,
			"ODIN_ENDIAN",
			i64(target_endians[int(bc.metrics.arch)]),
		)
		add_global_string_constant(
			"ODIN_ENDIAN_STRING",
			target_endian_names[int(target_endians[int(bc.metrics.arch)])],
		)
	}

	{
		values := [int(Subtarget_COUNT)]GlobalEnumValue {
			{"Default", i64(Subtarget_Default)},
			{"iPhone", i64(Subtarget_iPhone)},
			{"iPhoneSimulator", i64(Subtarget_iPhoneSimulator)},
			{"Android", i64(Subtarget_Android)},
			{"Playdate", i64(Subtarget_Playdate)},
		}

		fields := add_global_enum_type(
			"Odin_Platform_Subtarget_Type",
			&values[0],
			len(values),
		)
		add_global_enum_constant(
			fields,
			"ODIN_PLATFORM_SUBTARGET",
			i64(selected_subtarget),
		)
	}

	{
		values := [int(ErrorPosStyle_COUNT)]GlobalEnumValue {
			{"Default", i64(ErrorPosStyle_Default)},
			{"Unix", i64(ErrorPosStyle_Unix)},
		}

		fields := add_global_enum_type(
			"Odin_Error_Pos_Style_Type",
			&values[0],
			len(values),
		)
		add_global_enum_constant(
			fields,
			"ODIN_ERROR_POS_STYLE",
			i64(build_context.ODIN_ERROR_POS_STYLE),
		)
	}

	{
		values: [int(OdinFastMath_COUNT)]GlobalEnumValue
		for i: u32 = 0; i < u32(OdinFastMath_COUNT); i += 1 {
			values[i] = {OdinFastMathFlag_strings[i], i64(i)}
		}

		fields := add_global_enum_type(
			"Fast_Math_Flag",
			&values[0],
			len(values),
			&t_fast_math_flag,
			t_u8,
		)

		assert(t_fast_math_flag.kind == Type_Named)
		scope_insert(intrinsics_pkg.scope, t_fast_math_flag.Named.type_name)

		bs := alloc_type_bit_set()
		bs.BitSet.elem = t_fast_math_flag
		bs.BitSet.underlying = t_u32
		bs.BitSet.lower = 0
		bs.BitSet.upper = i64(OdinFastMath_COUNT) - 1
		bs.BitSet.node = nil

		{
			type_name := "Fast_Math_Flags"

			scope := create_scope(nil, builtin_pkg.scope)
			entity := alloc_entity_type_name(
				scope,
				make_token_ident(type_name),
				nil,
				EntityState_Resolved,
			)

			named_type := alloc_type_named(type_name, bs, entity)
			set_base_type(named_type, bs)
			entity.type = named_type

			t_fast_math_flags = named_type

			scope_insert(intrinsics_pkg.scope, entity)
		}
	}

	{
		values := [int(OdinAtomicMemoryOrder_COUNT)]GlobalEnumValue {
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_relaxed)],
				i64(OdinAtomicMemoryOrder_relaxed),
			},
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_consume)],
				i64(OdinAtomicMemoryOrder_consume),
			},
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_acquire)],
				i64(OdinAtomicMemoryOrder_acquire),
			},
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_release)],
				i64(OdinAtomicMemoryOrder_release),
			},
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_acq_rel)],
				i64(OdinAtomicMemoryOrder_acq_rel),
			},
			{
				OdinAtomicMemoryOrder_strings[int(OdinAtomicMemoryOrder_seq_cst)],
				i64(OdinAtomicMemoryOrder_seq_cst),
			},
		}

		add_global_enum_type(
			"Atomic_Memory_Order",
			&values[0],
			len(values),
			&t_atomic_memory_order,
		)
		assert(t_atomic_memory_order.kind == Type_Named)
		scope_insert(intrinsics_pkg.scope, t_atomic_memory_order.Named.type_name)
	}

	{
		values := [int(OdinFutexOperation_COUNT)]GlobalEnumValue {
			{
				OdinFutexOperation_strings[int(OdinFutexOperation_Wait)],
				i64(OdinFutexOperation_Wait),
			},
			{
				OdinFutexOperation_strings[int(OdinFutexOperation_Wake)],
				i64(OdinFutexOperation_Wake),
			},
		}

		add_global_enum_type(
			"Futex_Operation",
			&values[0],
			len(values),
			&t_futex_operation,
		)
		assert(t_futex_operation.kind == Type_Named)
		scope_insert(intrinsics_pkg.scope, t_futex_operation.Named.type_name)
	}

	{
		values := [int(ProcCC_MAX)]GlobalEnumValue {
			{"Invalid", i64(ProcCC_Invalid)},
			{"Odin", i64(ProcCC_Odin)},
			{"Contextless", i64(ProcCC_Contextless)},
			{"CDecl", i64(ProcCC_CDecl)},
			{"Std_Call", i64(ProcCC_StdCall)},
			{"Fast_Call", i64(ProcCC_FastCall)},
			{"None", i64(ProcCC_None)},
			{"Naked", i64(ProcCC_Naked)},
			{"_", i64(ProcCC_InlineAsm)},
			{"Win64", i64(ProcCC_Win64)},
			{"SysV", i64(ProcCC_SysV)},
			{"PreserveNone", i64(ProcCC_PreserveNone)},
			{"PreserveMost", i64(ProcCC_PreserveMost)},
			{"PreserveAll", i64(ProcCC_PreserveAll)},
			{"Vector_Call", i64(ProcCC_VectorCall)},
		}

		fields := add_global_enum_type(
			"Odin_Calling_Convention",
			&values[0],
			len(values),
			&t_odin_calling_convention,
			t_u8,
		)
		add_global_enum_constant(
			fields,
			"ODIN_DEFAULT_CALLING_CONVENTION",
			i64(default_calling_convention()),
		)
	}

	{
		minimum_os_version: i32
		if build_context.minimum_os_version_string != "" {
			major: i32
			minor: i32
			revision: i32

			// Mirrors C `sscanf(s, "%d.%d.%d", ...)`: each `%d` skips leading whitespace and takes an
			// optionally signed run of decimal digits; scanning stops at the first mismatch, leaving
			// the remaining components zero. The input is treated as NUL-terminated, like a C string.
			scan_int :: proc(s: string) -> (value: i32, rest: string, ok: bool) {
				i := 0
				for i < len(s) {
					switch s[i] {
					case ' ', '\t', '\n', '\v', '\f', '\r':
						i += 1
						continue
					}
					break
				}
				j := i
				if j < len(s) && (s[j] == '+' || s[j] == '-') {j += 1}
				k := j
				for k < len(s) && '0' <= s[k] && s[k] <= '9' {k += 1}
				if k == j {return 0, s, false}
				v, _ := strconv.parse_i64_of_base(s[i:k], 10)
				return i32(v), s[k:], true
			}

			text := strings.truncate_to_byte(build_context.minimum_os_version_string, 0)
			scan: {
				ok: bool
				if major, text, ok = scan_int(text); !ok {break scan}
				if len(text) == 0 || text[0] != '.' {break scan}
				if minor, text, ok = scan_int(text[1:]); !ok {break scan}
				if len(text) == 0 || text[0] != '.' {break scan}
				revision, text, ok = scan_int(text[1:])
			}
			minimum_os_version = (major * 10000) + (minor * 100) + revision
		}
		add_global_constant(
			"ODIN_MINIMUM_OS_VERSION",
			t_untyped_integer,
			exact_value_i64(i64(minimum_os_version)),
		)
	}

	add_global_bool_constant("ODIN_DEBUG", bc.ODIN_DEBUG)
	add_global_bool_constant("ODIN_DISABLE_ASSERT", bc.ODIN_DISABLE_ASSERT)
	add_global_bool_constant(
		"ODIN_DEFAULT_TO_NIL_ALLOCATOR",
		bc.ODIN_DEFAULT_TO_NIL_ALLOCATOR,
	)
	add_global_bool_constant(
		"ODIN_NO_BOUNDS_CHECK",
		build_context.no_bounds_check,
	)
	add_global_bool_constant("ODIN_NO_TYPE_ASSERT", build_context.no_type_assert)
	add_global_bool_constant(
		"ODIN_DEFAULT_TO_PANIC_ALLOCATOR",
		bc.ODIN_DEFAULT_TO_PANIC_ALLOCATOR,
	)
	add_global_bool_constant("ODIN_NO_CRT", bc.no_crt)
	add_global_bool_constant(
		"ODIN_USE_SEPARATE_MODULES",
		bc.use_separate_modules,
	)
	add_global_bool_constant("ODIN_TEST", bc.command_kind == Command_test)
	add_global_bool_constant("ODIN_NO_ENTRY_POINT", bc.no_entry_point)
	add_global_bool_constant(
		"ODIN_FOREIGN_ERROR_PROCEDURES",
		bc.ODIN_FOREIGN_ERROR_PROCEDURES,
	)
	add_global_bool_constant("ODIN_NO_RTTI", bc.no_rtti)

	add_global_bool_constant("ODIN_VALGRIND_SUPPORT", bc.ODIN_VALGRIND_SUPPORT)

	add_global_constant(
		"ODIN_COMPILE_TIMESTAMP",
		t_untyped_integer,
		exact_value_i64(odin_compile_timestamp()),
	)

	{
		version: string

		GIT_SHA :: #config(GIT_SHA, "709b1cf")
		when GIT_SHA != "" {
			version = GIT_SHA
		}

		add_global_string_constant("ODIN_VERSION_HASH", version)
	}

	{
		// Available since LLVM 17 / new pass system, which is the minimum now.
		f16_supported := true
		if is_arch_wasm() {
			f16_supported = false
		} else if build_context.metrics.os == TargetOs_darwin &&
		   build_context.metrics.arch == TargetArch_amd64 {
			// NOTE(laytan): See #3222 for my ramblings on this.
			f16_supported = false
		}
		add_global_bool_constant("__ODIN_LLVM_F16_SUPPORTED", f16_supported)
	}

	{
		values := [3]GlobalEnumValue{{"Address", 0}, {"Memory", 1}, {"Thread", 2}}

		enum_type: ^Type
		flags := add_global_enum_type(
			"Odin_Sanitizer_Flag",
			&values[0],
			len(values),
			&enum_type,
		)
		bit_set_type := alloc_type_bit_set()
		bit_set_type.BitSet.elem = enum_type
		bit_set_type.BitSet.underlying = t_u32
		bit_set_type.BitSet.lower = 0
		bit_set_type.BitSet.upper = 2
		type_size_of(bit_set_type)

		type_name := "Odin_Sanitizer_Flags"
		scope := create_scope(nil, builtin_pkg.scope)
		entity := alloc_entity_type_name(
			scope,
			make_token_ident(type_name),
			nil,
			EntityState_Resolved,
		)

		named_type := alloc_type_named(type_name, bit_set_type, entity)
		set_base_type(named_type, bit_set_type)

		add_global_constant(
			"ODIN_SANITIZER_FLAGS",
			named_type,
			exact_value_u64(u64(bc.sanitizer_flags)),
		)
	}

	{
		values := [5]GlobalEnumValue {
			{"None", -1},
			{"Minimal", 0},
			{"Size", 1},
			{"Speed", 2},
			{"Aggressive", 3},
		}

		fields := add_global_enum_type(
			"Odin_Optimization_Mode",
			&values[0],
			len(values),
		)
		add_global_enum_constant(
			fields,
			"ODIN_OPTIMIZATION_MODE",
			i64(bc.optimization_level),
		)
	}

	// Builtin Procedures
	for i in 0 ..< len(builtin_procs) {
		id := BuiltinProcId(i)
		name := builtin_procs[i].name
		if name != "" {
			hash: u32
			interned := string_interner_insert(name, 0, &hash)

			entity := alloc_entity(
				Entity_Builtin,
				nil,
				make_token_ident(name),
				t_invalid,
			)
			entity.Builtin.id = i32(id)
			#partial switch builtin_procs[i].pkg {
			case BuiltinProcPkg_builtin:
				add_global_entity(entity, builtin_pkg.scope)
			case BuiltinProcPkg_intrinsics:
				add_global_entity(entity, intrinsics_pkg.scope)
				found := scope_lookup_current(intrinsics_pkg.scope, interned, hash)
				assert(found != nil)
			}
		}
	}
	{
		id := BuiltinProc_expand_values
		name := "expand_to_tuple"
		entity := alloc_entity(
			Entity_Builtin,
			nil,
			make_token_ident(name),
			t_invalid,
		)
		entity.Builtin.id = i32(id)
		add_global_entity(entity, builtin_pkg.scope)
	}

	t_u8_ptr = alloc_type_pointer(t_u8)
	t_u8_multi_ptr = alloc_type_multi_pointer(t_u8)
	t_u16_ptr = alloc_type_pointer(t_u16)
	t_u16_multi_ptr = alloc_type_multi_pointer(t_u16)
	t_int_ptr = alloc_type_pointer(t_int)
	t_i64_ptr = alloc_type_pointer(t_i64)
	t_f64_ptr = alloc_type_pointer(t_f64)
	t_u8_slice = alloc_type_slice(t_u8)
	t_string_slice = alloc_type_slice(t_string)

	// intrinsics types for objective-c stuff
	{
		t_objc_object = add_global_type_name(
			intrinsics_pkg.scope,
			"objc_object",
			alloc_type_struct_complete(),
		)
		t_objc_selector = add_global_type_name(
			intrinsics_pkg.scope,
			"objc_selector",
			alloc_type_struct_complete(),
		)
		t_objc_class = add_global_type_name(
			intrinsics_pkg.scope,
			"objc_class",
			alloc_type_struct_complete(),
		)
		t_objc_ivar = add_global_type_name(
			intrinsics_pkg.scope,
			"objc_ivar",
			alloc_type_struct_complete(),
		)

		t_objc_id = alloc_type_pointer(t_objc_object)
		t_objc_SEL = alloc_type_pointer(t_objc_selector)
		t_objc_Class = alloc_type_pointer(t_objc_class)
		t_objc_Ivar = alloc_type_pointer(t_objc_ivar)

		t_objc_instancetype = add_global_type_name(
			intrinsics_pkg.scope,
			"objc_instancetype",
			t_objc_id,
		)
	}

	// intrinsics types for C stuff
	{
		scope := create_scope(nil, nil)

		dummy_field :: proc(
			scope: ^Scope,
			type: ^Type,
			field_index: i32,
			name: cstring = nil,
		) -> ^Entity {
			token := blank_token
			if name != nil {
				token.string = make_string_c(name)
			}
			return alloc_entity_field(
				scope,
				token,
				type,
				false,
				0,
				EntityState_Resolved,
			)
		}

		fields := make([dynamic]^Entity, 0, 8, permanent_allocator())

		#partial switch build_context.metrics.arch {
		case TargetArch_amd64:
			#partial switch build_context.metrics.os {
			case TargetOs_freestanding, /*check*/
			     TargetOs_linux,
			     TargetOs_freebsd,
			     TargetOs_netbsd,
			     TargetOs_openbsd:
				append(&fields, dummy_field(scope, t_u32, 0, "gp_offset"))
				append(&fields, dummy_field(scope, t_u32, 1, "fp_offset"))
				append(&fields, dummy_field(scope, t_rawptr, 2, "overflow_arg_area"))
				append(&fields, dummy_field(scope, t_rawptr, 3, "reg_save_area"))
			}

		case TargetArch_arm64:
			#partial switch build_context.metrics.os {
			case TargetOs_darwin:
				// AARCH64 architecture is different to other arm64 platforms
				append(&fields, dummy_field(scope, t_rawptr, 0))

			case TargetOs_freestanding,
			     TargetOs_linux,
			     TargetOs_freebsd,
			     TargetOs_netbsd,
			     TargetOs_openbsd:
				// Not sure if this is correct
				append(&fields, dummy_field(scope, t_rawptr, 0, "__stack"))
				append(&fields, dummy_field(scope, t_rawptr, 1, "__gr_top"))
				append(&fields, dummy_field(scope, t_rawptr, 2, "__vr_top"))
				append(&fields, dummy_field(scope, t_i32, 3, "__gr_offs"))
				append(&fields, dummy_field(scope, t_i32, 4, "__vr_offs"))
			}
		}

		if len(fields) == 0 {
			append(&fields, dummy_field(scope, t_rawptr, 0))
		}

		va_list_struct := alloc_type_struct_complete()
		va_list_struct.Struct.scope = scope
		va_list_struct.Struct.fields = fields[:]
		va_list_size := type_size_of(va_list_struct)
		assert(va_list_size > 0)

		t_c_va_list = add_global_type_name(
			intrinsics_pkg.scope,
			"c_va_list",
			va_list_struct,
		)
		t_c_va_list_ptr = alloc_type_pointer(t_c_va_list)
	}
}

// gb_internal void init_checker_info(CheckerInfo *i)
init_checker_info :: proc(i: ^CheckerInfo) {
	a := heap_allocator()

	i.definitions = make([dynamic]^Entity, 0, 8, a)
	i.entities = make([dynamic]^Entity, 0, 8, a)
	map_init(&i.global_untyped)
	i.link_names = make([dynamic]LinkNameUse, 0, 8, heap_allocator())

	per_thread_array_init(
		&i.min_dep_type_info_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	map_init(&i.min_dep_type_info_index_map)

	string_map_init(&i.files)
	string_map_init(&i.packages)
	i.variable_init_order = make([dynamic]^DeclInfo, 0, 8, a)
	i.testing_procedures = make([dynamic]^Entity, 0, 0, a)
	i.init_procedures = make([dynamic]^Entity, 0, 0, a)
	i.fini_procedures = make([dynamic]^Entity, 0, 0, a)
	i.required_foreign_imports_through_force = make([dynamic]^Entity, 0, 0, a)
	i.defineables = make([dynamic]Defineable, 0, 8, a)

	map_init(&i.objc_msgSend_types)
	mpsc_init(&i.objc_class_implementations, a)
	string_set_init(&i.obcj_class_name_set)
	map_init(&i.objc_method_implementations)

	string_map_init(&i.load_file_cache)
	i.all_procedures = make([dynamic]^ProcInfo, 0, 8, a)
	mpsc_init(&i.all_procedures_queue, a)

	per_thread_array_init(
		&i.entity_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	i.entities_by_file = true
	per_thread_array_init(
		&i.definition_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.semantic_ident_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.semantic_when_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.semantic_attributes_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.checked_bodies_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.checked_calls_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.checked_atomics_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	per_thread_array_init(
		&i.checked_addresses_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	mpsc_init(&i.required_global_variable_queue, a) // 1<<10);
	mpsc_init(&i.required_foreign_imports_through_force_queue, a) // 1<<10);
	mpsc_init(&i.foreign_imports_to_check_fullpaths, a) // 1<<10);
	mpsc_init(&i.foreign_decls_to_check, a) // 1<<10);
	mpsc_init(&i.intrinsics_entry_point_usage, a) // 1<<10); // just waste some memory here, even if it probably never used

	mpsc_init(&i.raddbg_type_views_queue, a)
	i.raddbg_type_views = make([dynamic]RaddbgTypeView, 0, 8, a)

	string_map_init(&i.load_directory_cache)
	map_init(&i.load_directory_map)
}

// gb_internal void destroy_checker_info(CheckerInfo *i)
destroy_checker_info :: proc(i: ^CheckerInfo) {
	delete(i.definitions)
	delete(i.entities)
	map_destroy(&i.global_untyped)
	delete(i.link_names)

	per_thread_array_destroy(&i.min_dep_type_info_queue)
	map_destroy(&i.min_dep_type_info_index_map)

	string_map_destroy(&i.files)
	string_map_destroy(&i.packages)
	delete(i.variable_init_order)
	delete(i.required_foreign_imports_through_force)
	delete(i.defineables)

	delete(i.all_procedures)

	mpsc_destroy(&i.all_procedures_queue)

	per_thread_array_destroy(&i.entity_queue)
	per_thread_array_destroy(&i.definition_queue)
	per_thread_array_destroy(&i.semantic_ident_queue)
	per_thread_array_destroy(&i.semantic_when_queue)
	per_thread_array_destroy(&i.semantic_attributes_queue)
	per_thread_array_destroy(&i.checked_bodies_queue)
	per_thread_array_destroy(&i.checked_calls_queue)
	per_thread_array_destroy(&i.checked_atomics_queue)
	per_thread_array_destroy(&i.checked_addresses_queue)
	mpsc_destroy(&i.required_global_variable_queue)
	mpsc_destroy(&i.required_foreign_imports_through_force_queue)
	mpsc_destroy(&i.foreign_imports_to_check_fullpaths)
	mpsc_destroy(&i.foreign_decls_to_check)

	mpsc_destroy(&i.raddbg_type_views_queue)
	delete(i.raddbg_type_views)

	map_destroy(&i.objc_msgSend_types)
	string_set_destroy(&i.obcj_class_name_set)
	map_destroy(&i.objc_method_implementations)

	// NOTE(harold): Disabling this: It can cause the 'count == 0' assert to trigger
	//               when there's checker errors and the queue is still full as it did not reach the generation stage.
	// mpsc_destroy(&i->objc_class_implementations);

	string_map_destroy(&i.load_file_cache)
	string_map_destroy(&i.load_directory_cache)
	map_destroy(&i.load_directory_map)
}

// gb_internal void init_checker_context(CheckerContext *ctx, Checker *c)
init_checker_context :: proc(ctx: ^CheckerContext, c: ^Checker) {
	ctx.checker = c
	ctx.info = &c.info
	ctx.scope = builtin_pkg.scope
	ctx.pkg = builtin_pkg

	ctx.type_path = new_checker_type_path()
	ctx.type_level = 0
}

// gb_internal void destroy_checker_context(CheckerContext *ctx)
destroy_checker_context :: proc(ctx: ^CheckerContext) {
	destroy_checker_type_path(ctx.type_path)
}

// gb_internal bool add_curr_ast_file(CheckerContext *ctx, AstFile *file)
add_curr_ast_file :: proc(ctx: ^CheckerContext, file: ^AstFile) -> bool {
	if file != nil {
		ctx.file = file
		ctx.decl = file.pkg.decl_info
		ctx.scope = file.scope
		ctx.pkg = file.pkg
		return true
	}
	return false
}

// gb_internal void reset_checker_context(CheckerContext *ctx, AstFile *file, UntypedExprInfoMap *untyped)
reset_checker_context :: proc(
	ctx: ^CheckerContext,
	file: ^AstFile,
	untyped: ^UntypedExprInfoMap,
) {
	if ctx == nil {
		return
	}
	assert(ctx.checker != nil)
	mutex_lock(&ctx.mutex)

	type_path := ctx.type_path
	clear(type_path)

	mem.zero(
		&ctx.pkg,
		size_of(CheckerContext) - int(offset_of(CheckerContext, pkg)),
	)

	ctx.file = nil
	ctx.scope = builtin_pkg.scope
	ctx.pkg = builtin_pkg
	ctx.decl = nil

	ctx.type_path = type_path
	ctx.type_level = 0

	add_curr_ast_file(ctx, file)

	ctx.untyped = untyped

	mutex_unlock(&ctx.mutex)
}

// gb_internal void init_checker(Checker *c)
init_checker :: proc(c: ^Checker) {
	a := heap_allocator()

	init_checker_info(&c.info)

	c.info.checker = c

	mpsc_init(&c.procs_with_deferred_to_check, a) //, 1<<10);
	mpsc_init(&c.procs_with_objc_context_provider_to_check, a)

	// NOTE(bill): 1 Mi elements should be enough on average
	c.procs_to_check = make([dynamic]^ProcInfo, 0, 1 << 20, heap_allocator())
	c.asm_templates_to_check = make([dynamic]^Entity, 0, 8, heap_allocator())

	per_thread_array_init(
		&c.global_untyped_queue,
		thread_pool_thread_count(&global_thread_pool),
	)
	mpsc_init(&c.soa_types_to_complete, a) // , 1<<20);

	init_checker_context(&c.builtin_ctx, c)

	thread_count := thread_pool_thread_count(&global_thread_pool)
	collect_entity_worker_data = permanent_alloc_array(
		CollectEntityWorkerData,
		thread_count,
	)
	for i in 0 ..< thread_count {
		wd := &collect_entity_worker_data[i]
		wd.c = c
		init_checker_context(&wd.ctx, c)
		map_init(&wd.untyped)
	}
}

// gb_internal void destroy_checker(Checker *c)
destroy_checker :: proc(c: ^Checker) {
	destroy_checker_info(&c.info)

	destroy_checker_context(&c.builtin_ctx)

	delete(c.procs_to_check)
	delete(c.asm_templates_to_check)
	per_thread_array_destroy(&c.global_untyped_queue)
	mpsc_destroy(&c.soa_types_to_complete)
}

// gb_internal TypeAndValue type_and_value_of_expr(Ast *expr)
type_and_value_of_expr :: proc(expr: ^Ast) -> TypeAndValue {
	tav: TypeAndValue
	if expr != nil {
		tav.type = expr.tav.type
		tav.mode = expr.tav.mode
		tav.is_lhs = expr.tav.is_lhs
		tav.value = AstTypeAndValue_value(&expr.tav)^
	}
	return tav
}

// gb_internal Type *type_of_expr(Ast *expr)
type_of_expr :: proc(expr: ^Ast) -> ^Type {
	if expr.tav.mode != Addressing_Invalid {
		return expr.tav.type
	}
	{
		entity := entity_of_node(expr)
		if entity != nil {
			return entity.type
		}
	}

	return nil
}

// gb_internal Entity *implicit_entity_of_node(Ast *clause)
implicit_entity_of_node :: proc(clause: ^Ast) -> ^Entity {
	if clause != nil && clause.kind == Ast_CaseClause {
		return clause.CaseClause.implicit_entity
	}
	return nil
}

// gb_internal Entity *entity_of_node(Ast *expr)
entity_of_node :: proc(expr: ^Ast) -> ^Entity {
	expr := expr
	retry: for {
		expr = unparen_expr(expr)
		#partial switch expr.kind {
		case Ast_Ident:
			ident := &expr.Ident
			e := sync.atomic_load(&ident.entity)
			if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_Overridden) != 0 {
				// GB_PANIC("use of an overriden entity: %.*s", LIT(e->token.string));
			}
			return e
		case Ast_SelectorExpr:
			se := &expr.SelectorExpr
			s := unselector_expr(se.selector)
			return entity_of_node(s)
		case Ast_CaseClause:
			cc := &expr.CaseClause
			return cc.implicit_entity

		case Ast_CallExpr:
			ce := &expr.CallExpr
			return ce.entity_procedure_of

		case Ast_TernaryWhenExpr:
			we := &expr.TernaryWhenExpr
			if we.cond == nil {
				break
			}
			if AstTypeAndValue_value(&we.cond.tav).kind != ExactValue_Bool {
				break
			}
			expr = AstTypeAndValue_value(&we.cond.tav).value_bool ? we.x : we.y
			continue retry
		case Ast_AsmLabelDecl:
			label := &expr.AsmLabelDecl
			return entity_of_node(label.name)
		case Ast_AsmTemplate:
			at := &expr.AsmTemplate
			return at.anonymous_entity
		}
		break
	}
	return nil
}

// gb_internal DeclInfo *decl_info_of_entity(Entity *e)
decl_info_of_entity :: proc(e: ^Entity) -> ^DeclInfo {
	if e != nil {
		return e.decl_info
	}
	return nil
}

// gb_internal Type *proc_entity_full_type(Entity *e)
proc_entity_full_type :: proc(e: ^Entity) -> ^Type {
	if e.kind == Entity_Procedure &&
	   e.decl_info != nil &&
	   e.decl_info.proc_.gen_proc_type != nil {
		return e.decl_info.proc_.gen_proc_type
	}
	return e.type
}

// gb_internal ExprInfo *check_get_expr_info(CheckerContext *c, Ast *expr)
// gb_internal DeclInfo *decl_info_of_ident(Ast *ident) {
// 	return decl_info_of_entity(entity_of_node(ident));
// }
//
// gb_internal AstFile *ast_file_of_filename(CheckerInfo *i, String filename) {
// 	AstFile **found = string_map_get(&i->files, filename);
// 	if (found != nullptr) {
// 		return *found;
// 	}
// 	return nullptr;
// }
check_get_expr_info :: proc(c: ^CheckerContext, expr: ^Ast) -> ^ExprInfo {
	if c.untyped != nil {
		found := map_get(c.untyped, expr)
		if found != nil {
			return found^
		}
		return nil
	} else {
		// NOTE: read under the lock, as another thread's insert may move the entries
		rw_mutex_shared_lock(&c.info.global_untyped_mutex)
		found := map_get(&c.info.global_untyped, expr)
		info := found != nil ? found^ : nil
		rw_mutex_shared_unlock(&c.info.global_untyped_mutex)
		return info
	}
}

// gb_internal void check_set_expr_info(CheckerContext *c, Ast *expr, AddressingMode mode, Type *type, ExactValue value)
check_set_expr_info :: proc(
	c: ^CheckerContext,
	expr: ^Ast,
	mode: AddressingMode,
	type: ^Type,
	value: ExactValue,
) {
	if c.untyped != nil {
		map_set(c.untyped, expr, make_expr_info(mode, type, value, false))
	} else {
		rw_mutex_lock(&c.info.global_untyped_mutex)
		map_set(
			&c.info.global_untyped,
			expr,
			make_expr_info(mode, type, value, false),
		)
		rw_mutex_unlock(&c.info.global_untyped_mutex)
	}
}

// gb_internal void check_remove_expr_info(CheckerContext *c, Ast *e)
check_remove_expr_info :: proc(c: ^CheckerContext, e: ^Ast) {
	if c.untyped != nil {
		map_remove(c.untyped, e)
		assert(map_get(c.untyped, e) == nil)
	} else {
		untyped := &c.info.global_untyped
		rw_mutex_lock(&c.info.global_untyped_mutex)
		map_remove(untyped, e)
		assert(map_get(untyped, e) == nil)
		rw_mutex_unlock(&c.info.global_untyped_mutex)
	}
}

// gb_internal isize type_info_index(CheckerInfo *info, TypeInfoPair pair, bool error_on_failure)
type_info_index_TypeInfoPair :: proc(
	info: ^CheckerInfo,
	pair: TypeInfoPair,
	error_on_failure: bool,
) -> int {
	rw_mutex_shared_lock(&info.minimum_dependency_type_info_mutex)

	entry_index := -1
	hash := pair.hash
	found_entry_index := map_get(&info.min_dep_type_info_index_map, hash)
	if found_entry_index != nil {
		entry_index = found_entry_index^
	}
	rw_mutex_shared_unlock(&info.minimum_dependency_type_info_mutex)

	if error_on_failure && entry_index < 0 {
		compiler_error(
			"Type_Info for '%s' could not be found",
			type_to_string(pair.type),
		)
	}
	return entry_index
}

// gb_internal isize type_info_index(CheckerInfo *info, Type *type, bool error_on_failure)
type_info_index_Type :: proc(
	info: ^CheckerInfo,
	type: ^Type,
	error_on_failure: bool,
) -> int {
	type := default_type(type)
	if type == t_llvm_bool {
		type = t_bool
	}

	hash := type_hash_canonical_type(type)
	return type_info_index(info, TypeInfoPair{type, hash}, error_on_failure)
}

// gb_internal void add_untyped(CheckerContext *c, Ast *expr, AddressingMode mode, Type *type, ExactValue const &value)
add_untyped :: proc(
	c: ^CheckerContext,
	expr: ^Ast,
	mode: AddressingMode,
	type: ^Type,
	value: ExactValue,
) {
	if expr == nil {
		return
	}
	if mode == Addressing_Invalid {
		return
	}

	if mode == Addressing_Constant && type == t_invalid {
		compiler_error("add_untyped - invalid type: %s", type_to_string(type))
	}
	if !is_type_untyped(type) {
		return
	}
	check_set_expr_info(c, expr, mode, type, value)
}

// gb_internal BlockingMutex *tav_mutex_for_node(Ast *node)
tav_mutex_for_node :: proc(node: ^Ast) -> ^BlockingMutex {
	assert(node != nil)
	h := uintptr(node)
	h ~= h >> 6
	return &tav_mutex_stripes[h % TypeAndValueMutexStripes_COUNT].mutex
}

// gb_internal void add_type_and_value(CheckerContext *ctx, Ast *expr, AddressingMode mode, Type *type, ExactValue const &value)
add_type_and_value :: proc(
	ctx: ^CheckerContext,
	expr: ^Ast,
	mode: AddressingMode,
	type: ^Type,
	value: ExactValue,
) {
	expr := expr
	value := value
	if expr == nil {
		return
	}
	if mode == Addressing_Invalid {
		return
	}
	if mode == Addressing_Constant && type == t_invalid {
		return
	}
	has_value := false
	if mode == Addressing_Constant || mode == Addressing_Invalid {
		has_value = true
	} else if mode == Addressing_Value && type != nil && is_type_typeid(type) {
		has_value = true
	} else if mode == Addressing_Value && type != nil && is_type_proc(type) {
		has_value = true
	}
	// NOTE(bill): This is shared by the expression and its unparenthesized one unless it already has an identical one
	value_ptr: ^ExactValue
	value_ptr_allocated := false
	prev_expr: ^Ast
	for prev_expr != expr {
		prev_expr = expr
		mutex := tav_mutex_for_node(expr)
		mutex_lock(mutex)
		expr.tav.mode = mode
		if type != nil &&
		   expr.tav.type != nil &&
		   is_type_any(type) &&
		   is_type_untyped(expr.tav.type) {
			// ignore
		} else {
			expr.tav.type = type
		}
		if has_value {
			old := expr.tav.value_ptr
			if old == nil || !are_exact_values_identical(old^, value) {
				if !value_ptr_allocated {
					value_ptr = alloc_tav_value(&value)
					value_ptr_allocated = true
				}
				expr.tav.value_ptr = value_ptr
			}
		}
		mutex_unlock(mutex)
		expr = unparen_expr(expr)
		if expr == nil {
			break
		}
	}
}

// gb_internal void add_semantic_ident(CheckerInfo *i, Token const &token, Entity *entity, bool definition)
add_semantic_ident_Token :: proc(
	i: ^CheckerInfo,
	token: Token,
	entity: ^Entity,
	definition: bool,
) {
	if build_context.export_semantics_format != SemanticsFormat_Invalid &&
	   (token.flags & u8(TokenFlag_Synthesized)) == 0 &&
	   !is_error_muted() {
		per_thread_array_add(
			&i.semantic_ident_queue,
			SemanticIdent{entity, token.pos.file_id, token.pos.offset, definition},
		)
	}
}

// gb_internal void add_semantic_ident(CheckerInfo *i, Ast *identifier, Entity *entity, bool definition)
add_semantic_ident_Ast :: proc(
	i: ^CheckerInfo,
	identifier: ^Ast,
	entity: ^Entity,
	definition: bool,
) {
	add_semantic_ident(i, identifier.Ident.token, entity, definition)
}

// gb_internal void add_semantic_attributes(CheckerInfo *i, Entity *entity, Array<Ast *> const &attributes)
add_semantic_attributes :: proc(
	i: ^CheckerInfo,
	entity: ^Entity,
	attributes: ^[dynamic]^Ast,
) {
	if build_context.export_semantics_format != SemanticsFormat_Invalid &&
	   len(attributes^) > 0 {
		per_thread_array_add(
			&i.semantic_attributes_queue,
			SemanticAttributes{entity, attributes},
		)
	}
}

// gb_internal void add_entity_definition(CheckerInfo *i, Ast *identifier, Entity *entity)
add_entity_definition :: proc(
	i: ^CheckerInfo,
	identifier: ^Ast,
	entity: ^Entity,
) {
	assert(identifier != nil)
	if identifier.kind != Ast_Ident {
		return
	}
	if sync.atomic_load(&identifier.Ident.entity) != nil {
		// NOTE(bill): Identifier has already been handled
		return
	}
	assert(entity != nil)
	sync.atomic_store(&identifier.Ident.entity, entity)
	sync.atomic_store(&entity.identifier, identifier)
	per_thread_array_add(&i.definition_queue, entity)
	add_semantic_ident(i, identifier, entity, true)
}

// gb_internal bool redeclaration_error(String name, Entity *prev, Entity *found)
redeclaration_error :: proc(
	name: string,
	prev: ^Entity,
	found: ^Entity,
) -> bool {
	pos := found.token.pos
	up := found.using_parent
	if up != nil {
		if token_pos_cmp(pos, up.token.pos) == 0 {
			// NOTE(bill): Error should have been handled already
			return false
		}
		if (sync.atomic_load(&found.flags) & EntityFlag_Result) != 0 {
			error(
				prev.token,
				"Direct shadowing of the named return value '%s' in this scope through 'using'\n\tat %s",
				name,
				token_pos_to_string(up.token.pos),
			)
		} else {
			error(
				prev.token,
				"Redeclaration of '%s' in this scope through 'using'\n\tat %s",
				name,
				token_pos_to_string(up.token.pos),
			)
		}
	} else {
		if token_pos_cmp(pos, prev.token.pos) == 0 {
			// NOTE(bill): Error should have been handled already
			return false
		}
		// NOTE(bill): the insertion order is a race between the files of a package, so order the pair by position;
		// the later declaration stays the anchor, as it is the one being reported
		first := prev.token.pos
		second := pos
		if token_pos_cmp(second, first) < 0 {
			first = pos
			second = prev.token.pos
		}
		if (sync.atomic_load(&found.flags) & EntityFlag_Result) != 0 {
			error(
				second,
				"Direct shadowing of the named return value '%s' in this scope\n\tat %s",
				name,
				token_pos_to_string(first),
			)
		} else {
			error(
				second,
				"Redeclaration of '%s' in this scope\n\tat %s",
				name,
				token_pos_to_string(first),
			)
		}
	}
	return false
}

// gb_internal void add_entity_flags_from_file(CheckerContext *c, Entity *e, Scope *scope)
add_entity_flags_from_file :: proc(
	c: ^CheckerContext,
	e: ^Entity,
	scope: ^Scope,
) {
	if c.file != nil &&
	   (c.file.flags & AstFile_IsLazy) != 0 &&
	   (sync.atomic_load(&scope.flags) & ScopeFlag_File) != 0 {
		pkg := c.file.pkg
		if pkg.kind == Package_Init &&
		   e.kind == Entity_Procedure &&
		   e.token.string == "main" {
			// Do nothing
		} else if (sync.atomic_load(&e.flags) &
			   (EntityFlag_Test | EntityFlag_Init | EntityFlag_Fini)) !=
		   0 {
			// Do nothing
		} else {
			sync.atomic_or(&e.flags, EntityFlag_Lazy)
		}
	}
}

// gb_internal bool add_entity_with_name(CheckerContext *c, Scope *scope, Ast *identifier, Entity *entity, String name)
add_entity_with_name_CheckerContext :: proc(
	c: ^CheckerContext,
	scope: ^Scope,
	identifier: ^Ast,
	entity: ^Entity,
	name: string,
) -> bool {
	if scope == nil {
		return false
	}
	if !is_blank_ident(name) {
		ie := scope_insert(scope, entity)
		if ie != nil {
			return redeclaration_error(name, entity, ie)
		}
	}
	if identifier != nil {
		if entity.file == nil {
			entity.file = c.file
		}
		add_entity_definition(c.info, identifier, entity)
	}
	return true
}

// gb_internal bool add_entity_with_name(CheckerInfo *info, Scope *scope, Ast *identifier, Entity *entity, String name)
add_entity_with_name_CheckerInfo :: proc(
	info: ^CheckerInfo,
	scope: ^Scope,
	identifier: ^Ast,
	entity: ^Entity,
	name: string,
) -> bool {
	if scope == nil {
		return false
	}
	if !is_blank_ident(name) {
		ie := scope_insert(scope, entity)
		if ie != nil {
			return redeclaration_error(name, entity, ie)
		}
	}
	if identifier != nil {
		assert(entity.file != nil)
		add_entity_definition(info, identifier, entity)
	}
	return true
}

// gb_internal bool add_entity(CheckerContext *c, Scope *scope, Ast *identifier, Entity *entity)
add_entity :: proc(
	c: ^CheckerContext,
	scope: ^Scope,
	identifier: ^Ast,
	entity: ^Entity,
) -> bool {
	return add_entity_with_name(
		c,
		scope,
		identifier,
		entity,
		entity.token.string,
	)
}

// gb_internal void add_entity_use(CheckerContext *c, Ast *identifier, Entity *entity)
add_entity_use :: proc(c: ^CheckerContext, identifier: ^Ast, entity: ^Entity) {
	if entity == nil {
		return
	}
	if identifier != nil && identifier.kind == Ast_Ident {
		add_semantic_ident(c.info, identifier, entity, false)
	}
	if (sync.atomic_load(&entity.flags) & EntityFlag_Disabled) != 0 &&
	   identifier != nil &&
	   c.decl != nil {
		// calls to a disabled procedure are dropped, but its value may still be taken
		node := unparen_expr(identifier)
		callee := c.call_proc_hint
		is_callee :=
			node == callee ||
			(callee != nil &&
					callee.kind == Ast_SelectorExpr &&
					node == unparen_expr(callee.SelectorExpr.selector))
		if !is_callee {
			add_dependency(c.info, c.decl, entity)
			poly_dep_capture_entity(c, entity)
		}
	}
	add_declaration_dependency(c, entity)
	sync.atomic_or(&entity.flags, EntityFlag_Used)
	if entity.kind == Entity_Procedure &&
	   entity.Procedure.generated_from_polymorphic {
		// Check the specialization body later
		decl := entity.decl_info
		if decl != nil {
			pi := sync.atomic_exchange(&decl.proc_.gen_proc_info, nil)
			if pi != nil {
				check_procedure_later(c.checker, pi)
			}
		}
	}
	if entity_has_deferred_procedure(entity) {
		deferred := entity.Procedure.deferred_procedure.entity
		if deferred != entity {
			add_entity_use(c, nil, deferred)
		}
	}
	if identifier == nil || identifier.kind != Ast_Ident {
		return
	}
	// NOTE: only set it once, as `$` procedure arguments are matched by this identifier
	sync.atomic_compare_exchange_strong(&entity.identifier, nil, identifier)
	sync.atomic_store(&identifier.Ident.entity, entity)
	if c.in_proc_group_decl {
		// a call which picks this member reports it instead
		return
	}
	dmsg := entity.deprecated_message
	if len(dmsg) > 0 {
		warning(identifier, "%s is deprecated: %s", entity.token.string, dmsg)
	}
	wmsg := entity.warning_message
	if len(wmsg) > 0 {
		warning(identifier, "%s: %s", entity.token.string, wmsg)
	}
}

// gb_internal bool could_entity_be_lazy(Entity *e, DeclInfo *d)
could_entity_be_lazy :: proc(e: ^Entity, d: ^DeclInfo) -> bool {
	if (sync.atomic_load(&e.flags) & EntityFlag_Lazy) == 0 {
		return false
	}
	if (sync.atomic_load(&e.flags) &
		   (EntityFlag_Test | EntityFlag_Init | EntityFlag_Fini)) !=
	   0 {
		return false
	} else if e.kind == Entity_Variable && e.Variable.is_export {
		return false
	} else if e.kind == Entity_Procedure && e.Procedure.is_export {
		return false
	}
	for attr in d.attributes {
		if attr.kind != Ast_Attribute {
			continue
		}
		for elem in attr.Attribute.elems {
			name: string
			#partial switch elem.kind {
			case Ast_Ident:
				name = elem.Ident.token.string
			case Ast_Implicit:
				name = elem.Implicit.string
			case Ast_FieldValue:
				if elem.FieldValue.field.kind == Ast_Ident {
					name = elem.FieldValue.field.Ident.token.string
				}
			}
			if len(name) != 0 {
				if name == "test" {
					return false
				} else if name == "export" {
					return false
				} else if name == "init" {
					return false
				} else if name == "linkage" {
					return false
				}
			}
		}
	}
	return true
}

// gb_internal void add_entity_and_decl_info(CheckerContext *c, Ast *identifier, Entity *e, DeclInfo *d, bool is_exported)
add_entity_and_decl_info :: proc(
	c: ^CheckerContext,
	identifier: ^Ast,
	e: ^Entity,
	d: ^DeclInfo,
	is_exported: bool = true,
) {
	if identifier == nil {
		// NOTE(bill): Should only happen on errors
		error(e.token, "Invalid variable declaration")
		return
	}
	if identifier.kind != Ast_Ident {
		// NOTE(bill): This is a safety check
		s := expr_to_string(identifier)
		error(
			identifier,
			"A variable declaration must be an identifer, got %s",
			strings.to_string(s),
		)
		gb_string_free(s)
		return
	}
	assert(e != nil && d != nil)
	assert(identifier.Ident.token.string == e.token.string)
	if !could_entity_be_lazy(e, d) {
		sync.atomic_and(&e.flags, ~u64(EntityFlag_Lazy))
	}
	if c.trial_entities != nil {
		// NOTE(bill): a scratch copy for a global 'when' trial, put in no scope or queue
		sync.atomic_and(&e.flags, ~u64(EntityFlag_Lazy))
		e.file = c.file
		e.decl_info = d
		e.pkg = c.pkg
		sync.atomic_store(&d.entity, e)
		sync.atomic_store(&identifier.Ident.entity, e)
		sync.atomic_store(&e.identifier, identifier)
		append(c.trial_entities, e)
		return
	}
	if e.scope != nil {
		scope := e.scope
		if (sync.atomic_load(&scope.flags) & ScopeFlag_File) != 0 &&
		   is_entity_kind_exported(e.kind) &&
		   is_exported {
			pkg := scope.file.pkg
			assert(pkg.scope == scope.parent)
			assert(c.pkg == pkg)
			// NOTE(bill): as multiple threads could be accessing this, it needs to be wrapped
			// The current hash map for scopes is not thread safe
			ee := AstPackageExportedEntity{identifier, e}
			mpmc_enqueue(&pkg.exported_entity_queue, ee)
			// mutex_lock(&c->info->scope_mutex);
			// add_entity(c, pkg->scope, identifier, e);
			// mutex_unlock(&c->info->scope_mutex);
		} else {
			add_entity(c, scope, identifier, e)
		}
	}
	info := c.info
	add_entity_definition(info, identifier, e)
	assert(e.decl_info == nil)
	e.decl_info = d
	e.pkg = c.pkg
	sync.atomic_store(&d.entity, e)
	is_lazy := (sync.atomic_load(&e.flags) & EntityFlag_Lazy) == EntityFlag_Lazy
	if e.token.pos.file_id != 0 {
		e.order_in_src =
			u64(e.token.pos.file_id) << 32 | u64(u32(e.token.pos.offset))
	} else {
		assert(!is_lazy)
		e.order_in_src = 1 + sync.atomic_add(&info.entities_without_file, 1)
	}
	if !is_lazy {
		f := e.file
		if info.entities_by_file && f != nil {
			// NOTE: only added to by the file's own collection, and then by the main thread
			if len(f.collected_entities) > 0 &&
			   f.collected_entities[len(f.collected_entities) - 1].order_in_src >
				   e.order_in_src {
				f.collected_entities_out_of_order = true
			}
			if f.collected_entities.allocator.procedure == nil {
				f.collected_entities = make(
					[dynamic]^Entity,
					0,
					int(f.total_file_decl_count),
					heap_allocator(),
				)
			}
			append(&f.collected_entities, e)
		} else {
			per_thread_array_add(&info.entity_queue, e)
		}
	}
}

// gb_internal void add_implicit_entity(CheckerContext *c, Ast *clause, Entity *e)
add_implicit_entity :: proc(c: ^CheckerContext, clause: ^Ast, e: ^Entity) {
	assert(clause != nil)
	assert(e != nil)
	assert(clause.kind == Ast_CaseClause)
	clause.CaseClause.implicit_entity = e
}

// gb_internal void add_type_info_type(CheckerContext *c, Type *t)
add_type_info_type :: proc(c: ^CheckerContext, t: ^Type) {
	if build_context.no_rtti || t == nil {
		return
	}
	t := default_type(t)
	if is_type_untyped(t) {
		return // Could be nil
	}
	if is_type_polymorphic(t) {
		return
	}
	add_type_info_type_internal(c, t)
}

// gb_internal void add_type_info_type_internal(CheckerContext *c, Type *t)
add_type_info_type_internal :: proc(c: ^CheckerContext, t: ^Type) {
	if t == nil || c == nil {
		return
	}
	add_type_info_dependency(c.info, c.decl, t)
	poly_dep_capture_type_info(c, t)
}

// gb_internal void check_procedure_later(Checker *c, ProcInfo *info)
check_procedure_later_ProcInfo :: proc(c: ^Checker, info: ^ProcInfo) {
	assert(info != nil)
	assert(info.decl != nil)
	if sync.atomic_load(&global_after_checking_procedure_bodies) {
		e := sync.atomic_load(&info.decl.entity)
		type_string := type_to_string(e.type)
		if build_context.show_debug_messages {
			mutex_lock(&debugf_mutex)
			host.eprintf(
				"[DEBUG] CHECK PROCEDURE LATER! %s :: %s {...}\n",
				e.token.string,
				strings.to_string(type_string),
			)
			mutex_unlock(&debugf_mutex)
		}
	}
	if sync.atomic_load(&global_procedure_body_in_worker_queue) {
		thread_pool_add_task(check_proc_info_worker_proc, info)
	} else {
		mutex_lock(&c.procs_to_check_mutex)
		append(&c.procs_to_check, info)
		mutex_unlock(&c.procs_to_check_mutex)
	}
	when DEBUG_CHECK_ALL_PROCEDURES {
		assert(info != nil)
		assert(info.decl != nil)
		mpsc_enqueue(&c.info.all_procedures_queue, info)
	}
}

// gb_internal void check_procedure_later(Checker *c, AstFile *file, Token token, DeclInfo *decl, Type *type, Ast *body, u64 tags)
check_procedure_later_AstFile :: proc(
	c: ^Checker,
	file: ^AstFile,
	token: Token,
	decl: ^DeclInfo,
	type: ^Type,
	body: ^Ast,
	tags: u64,
) {
	info := permanent_alloc_item(ProcInfo)
	info.file = file
	info.token = token
	info.decl = decl
	info.type = type
	info.body = body
	info.tags = tags
	info.poly_parent = global_error_context.instantiations.proc_
	check_procedure_later(c, info)
}

// NOTE(bill): like a procedure literal, only the signature of an asm template is needed to use it, so the rest of it
// is checked once all of the procedure body it is within has been (as the names in that body are not all known
// before then), otherwise with the procedure bodies
// gb_internal void check_asm_template_body_later(CheckerContext *c, Entity *e)
check_asm_template_body_later :: proc(c: ^CheckerContext, e: ^Entity) {
	assert(e.kind == Entity_AsmTemplate)
	if build_context.export_semantics_format == SemanticsFormat_Invalid {
		return
	}
	if c.asm_templates_to_check != nil {
		append(c.asm_templates_to_check, e)
	} else if sync.atomic_load(&global_procedure_body_in_worker_queue) {
		thread_pool_add_task(check_asm_template_body_worker_proc, e)
	} else {
		mutex_lock(&c.checker.asm_templates_to_check_mutex)
		append(&c.checker.asm_templates_to_check, e)
		mutex_unlock(&c.checker.asm_templates_to_check_mutex)
	}
}

// gb_internal void add_min_dep_equal_procedures(Checker *c, Type *t)
add_min_dep_equal_procedures :: proc(c: ^Checker, t: ^Type) {
	t := base_type(t)
	if t == nil || !is_type_comparable(t) {
		return
	}
	#partial switch t.kind {
	case Type_Basic:
		add_dependency_to_set_threaded(c, min_dep_basic_equal_procs[t.Basic.kind])
	case Type_Struct:
		for f in t.Struct.fields {
			add_min_dep_equal_procedures(c, f.type)
		}
	case Type_Union:
		for v in t.Union.variants {
			add_min_dep_equal_procedures(c, v)
		}
	case Type_Array:
		add_min_dep_equal_procedures(c, t.Array.elem)
	case Type_EnumeratedArray:
		add_min_dep_equal_procedures(c, t.EnumeratedArray.elem)
	}
}

// gb_internal void add_min_dep_type_info(Checker *c, Type *t)
add_min_dep_type_info :: proc(c: ^Checker, t: ^Type) {
	t := t
	if t == nil {
		return
	}
	t = default_type(t)
	if is_type_untyped(t) {
		return // Could be nil
	}
	if is_type_polymorphic(base_type(t)) {
		return
	}

	// Each `Type *` is claimed once and collected per thread, as the shared set's lock was most of the time; identical
	// types are walked once for each `Type *` and deduplicated after the walk
	if (sync.atomic_load_explicit(&t.flags, .Relaxed) &
		   TypeFlag_InMinDepTypeInfoSet) !=
	   0 {
		return
	}
	if (sync.atomic_or_explicit(
			   &t.flags,
			   TypeFlag_InMinDepTypeInfoSet,
			   .Relaxed,
		   ) &
		   TypeFlag_InMinDepTypeInfoSet) !=
	   0 {
		return
	}
	per_thread_array_add(&c.info.min_dep_type_info_queue, TypeInfoPair{t, 0})

	// Add nested types
	if t.kind == Type_Named {
		// NOTE(bill): Just in case
		add_min_dep_type_info(c, t.Named.base)
		return
	}

	bt := base_type(t)
	add_min_dep_type_info(c, bt)

	#partial switch bt.kind {
	case Type_Invalid:
	case Type_Basic:
		#partial switch bt.Basic.kind {
		case Basic_string:
			add_min_dep_type_info(c, t_u8_ptr)
			add_min_dep_type_info(c, t_int)
		case Basic_any:
			add_min_dep_type_info(c, t_rawptr)
			add_min_dep_type_info(c, t_typeid)
		case Basic_complex64:
			add_min_dep_type_info(c, t_type_info_float)
			add_min_dep_type_info(c, t_f32)
		case Basic_complex128:
			add_min_dep_type_info(c, t_type_info_float)
			add_min_dep_type_info(c, t_f64)
		case Basic_quaternion128:
			add_min_dep_type_info(c, t_type_info_float)
			add_min_dep_type_info(c, t_f32)
		case Basic_quaternion256:
			add_min_dep_type_info(c, t_type_info_float)
			add_min_dep_type_info(c, t_f64)
		}
	case Type_BitSet:
		add_min_dep_type_info(c, bt.BitSet.elem)
		add_min_dep_type_info(c, bit_set_to_int(bt))
	case Type_Pointer:
		add_min_dep_type_info(c, bt.Pointer.elem)
	case Type_MultiPointer:
		add_min_dep_type_info(c, bt.MultiPointer.elem)
	case Type_Array:
		add_min_dep_type_info(c, bt.Array.elem)
		add_min_dep_type_info(c, alloc_type_pointer(bt.Array.elem))
		add_min_dep_type_info(c, t_int)
	case Type_EnumeratedArray:
		add_min_dep_type_info(c, bt.EnumeratedArray.index)
		add_min_dep_type_info(c, t_int)
		add_min_dep_type_info(c, bt.EnumeratedArray.elem)
		add_min_dep_type_info(c, alloc_type_pointer(bt.EnumeratedArray.elem))
	case Type_DynamicArray:
		add_min_dep_type_info(c, bt.DynamicArray.elem)
		add_min_dep_type_info(c, alloc_type_pointer(bt.DynamicArray.elem))
		add_min_dep_type_info(c, t_int)
		add_min_dep_type_info(c, t_allocator)
	case Type_Slice:
		add_min_dep_type_info(c, bt.Slice.elem)
		add_min_dep_type_info(c, alloc_type_pointer(bt.Slice.elem))
		add_min_dep_type_info(c, t_int)
	case Type_FixedCapacityDynamicArray:
		add_min_dep_type_info(c, bt.FixedCapacityDynamicArray.elem)
		add_min_dep_type_info(
			c,
			alloc_type_pointer(bt.FixedCapacityDynamicArray.elem),
		)
		add_min_dep_type_info(
			c,
			alloc_type_array(
				bt.FixedCapacityDynamicArray.elem,
				bt.FixedCapacityDynamicArray.capacity,
			),
		)
		add_min_dep_type_info(c, t_int)
	case Type_Enum:
		add_min_dep_type_info(c, bt.Enum.base_type)
	case Type_Union:
		if union_tag_size(t) > 0 {
			add_min_dep_type_info(c, union_tag_type(t))
		} else {
			add_min_dep_type_info(c, t_type_info_ptr)
		}
		for variant in bt.Union.variants {
			add_min_dep_type_info(c, variant)
		}
		if is_type_comparable(bt) && !is_type_simple_compare(bt) {
			add_min_dep_equal_procedures(c, bt)
		}
	case Type_Struct:
		if bt.Struct.scope != nil {
			it := scope_map_begin(&bt.Struct.scope.elements)
			end := scope_map_end(&bt.Struct.scope.elements)
			for !ScopeMapIterator_operator_equal(&it, end) {
				entry := ScopeMapIterator_operator_cast(&it)
				e := entry[0].value
				if bt.Struct.soa_kind == StructSoa_None && e.kind != Entity_Variable {
					ScopeMapIterator_operator_increment(&it)
					continue // polymorphic parameters, which no type info refers to
				}
				#partial switch bt.Struct.soa_kind {
				case StructSoa_Dynamic:
					add_min_dep_type_info(c, t_type_info_ptr) // append_soa

					add_min_dep_type_info(c, t_allocator)
					/*fallthrough*/
					fallthrough
				case StructSoa_Slice, StructSoa_FixedCapacityDynamic:
					add_min_dep_type_info(c, t_int)
					add_min_dep_type_info(c, t_uint)
					/*fallthrough*/
					fallthrough
				case StructSoa_Fixed:
					add_min_dep_type_info(c, alloc_type_pointer(e.type))
				case:
					add_min_dep_type_info(c, e.type)
				}
				ScopeMapIterator_operator_increment(&it)
			}
		}
		for f in bt.Struct.fields {
			add_min_dep_type_info(c, f.type)
		}
		if is_type_comparable(bt) && !is_type_simple_compare(bt) {
			add_min_dep_equal_procedures(c, bt)
		}
	case Type_Map:
		init_map_internal_types(bt)
		add_min_dep_equal_procedures(c, bt.Map.key)
		add_min_dep_type_info(c, bt.Map.key)
		add_min_dep_type_info(c, bt.Map.value)
		add_min_dep_type_info(c, t_uintptr) // hash value
		add_min_dep_type_info(c, t_allocator)
	case Type_Tuple:
		for var_ in bt.Tuple.variables {
			add_min_dep_type_info(c, var_.type)
		}
	case Type_Proc:
		add_min_dep_type_info(c, bt.Proc.params)
		add_min_dep_type_info(c, bt.Proc.results)
	case Type_SimdVector:
		add_min_dep_type_info(c, bt.SimdVector.elem)
	case Type_Matrix:
		add_min_dep_type_info(c, bt.Matrix.elem)
	case Type_SoaPointer:
		add_min_dep_type_info(c, bt.SoaPointer.elem)
	case Type_BitField:
		add_min_dep_type_info(c, bt.BitField.backing_type)
		for f in bt.BitField.fields {
			add_min_dep_type_info(c, f.type)
		}
	case:
		fmt.panicf("Unhandled type: %s", type_strings[bt.kind])
	}
}

// gb_internal void add_dependency_to_set(Checker *c, Entity *entity)
add_dependency_to_set :: proc(c: ^Checker, entity: ^Entity) {
	if entity == nil {
		return
	}

	if entity.type != nil && is_type_polymorphic(entity.type) {
		decl := decl_info_of_entity(entity)
		if decl != nil && (decl.proc_ == nil || decl.proc_.gen_proc_type == nil) {
			return
		}
	}

	if sync.atomic_add_explicit(&entity.min_dep_count, 1, .Relaxed) > 0 {
		return
	}

	decl := decl_info_of_entity(entity)
	if decl == nil {
		return
	}
	it := type_set_begin(&decl.type_info_deps)
	end := type_set_end(&decl.type_info_deps)
	for !TypeSetIterator_operator_eq(&it, end) {
		tt := TypeSetIterator_operator_TypeInfoPair_ptr(it)
		add_min_dep_type_info(c, tt.type)
		TypeSetIterator_operator_inc(&it)
	}
	for e in decl.deps.entries {
		#partial switch e.kind {
		case Entity_Procedure:
			if e.Procedure.is_foreign {
				fl := e.Procedure.foreign_library
				if fl != nil {
					fmt.assertf(
						fl.kind == Entity_LibraryName && (sync.atomic_load(&fl.flags) & EntityFlag_Used) != 0,
						"%s",
						entity.token.string,
					)
					add_dependency_to_set(c, fl)
				}
			}
		case Entity_Variable:
			if e.Variable.is_foreign {
				fl := e.Variable.foreign_library
				if fl != nil {
					fmt.assertf(
						fl.kind == Entity_LibraryName && (sync.atomic_load(&fl.flags) & EntityFlag_Used) != 0,
						"%s",
						entity.token.string,
					)
					add_dependency_to_set(c, fl)
				}
			}
		}
	}

	for e in decl.deps.entries {
		add_dependency_to_set(c, e)
	}
}

// gb_internal bool min_dep_visit(Entity *entity)
min_dep_visit :: proc(entity: ^Entity) -> bool {
	if entity.type != nil && is_type_polymorphic(entity.type) {
		decl := decl_info_of_entity(entity)
		if decl != nil && (decl.proc_ == nil || decl.proc_.gen_proc_type == nil) {
			return false
		}
	}
	return sync.atomic_add_explicit(&entity.min_dep_count, 1, .Relaxed) == 0
}

// gb_internal void min_dep_push(Array<Entity *> *stack, Entity *e)
min_dep_push :: proc(stack: ^[dynamic]^Entity, e: ^Entity) {
	if sync.atomic_load_explicit(&e.min_dep_count, .Relaxed) != 0 {
		return
	}
	if e.decl_info == nil {
		min_dep_visit(e)
	} else {
		append(stack, e)
	}
}

// gb_internal WORKER_TASK_PROC(add_dependency_to_set_worker)
add_dependency_to_set_worker :: proc(data: rawptr) -> int {
	// NOTE(bill): a task walks from its own stack of entities, and hands half of it to a new task once it is large,
	// as with a task for each dependency, adding the tasks was most of the work
	MIN_DEP_TASK_SPLIT :: 16

	c := sync.atomic_load_explicit(&global_checker_ptr, .Relaxed)
	stack := cast(^[dynamic]^Entity)data

	for len(stack^) > 0 {
		entity := pop(stack)
		if entity == nil || !min_dep_visit(entity) {
			continue
		}
		decl := decl_info_of_entity(entity)
		if decl == nil {
			continue
		}
		it := type_set_begin(&decl.type_info_deps)
		end := type_set_end(&decl.type_info_deps)
		for !TypeSetIterator_operator_eq(&it, end) {
			tt := TypeSetIterator_operator_TypeInfoPair_ptr(it)
			add_min_dep_type_info(c, tt.type)
			TypeSetIterator_operator_inc(&it)
		}

		for e in decl.deps.entries {
			fl: ^Entity
			#partial switch e.kind {
			case Entity_Procedure:
				if e.Procedure.is_foreign {
					fl = e.Procedure.foreign_library
				}
			case Entity_Variable:
				if e.Variable.is_foreign {
					fl = e.Variable.foreign_library
				}
			}
			if fl != nil {
				fmt.assertf(
					fl.kind == Entity_LibraryName && (sync.atomic_load(&fl.flags) & EntityFlag_Used) != 0,
					"%s",
					entity.token.string,
				)
				min_dep_push(stack, fl)
			}
			min_dep_push(stack, e)
		}

		if len(stack^) >= MIN_DEP_TASK_SPLIT {
			half := len(stack^) / 2
			other := new([dynamic]^Entity, heap_allocator())
			other^ = make([dynamic]^Entity, 0, MIN_DEP_TASK_SPLIT, heap_allocator())
			append(other, ..stack^[:half])
			copy(stack^[:], stack^[half:])
			resize(stack, len(stack^) - half)
			thread_pool_add_task(&min_dep_tasks, add_dependency_to_set_worker, other)
		}
	}

	delete(stack^)
	free(stack, heap_allocator())
	return 0
}

// gb_internal void add_dependency_to_set_threaded(Checker *c, Entity *entity)
add_dependency_to_set_threaded :: proc(c: ^Checker, entity: ^Entity) {
	if entity == nil ||
	   sync.atomic_load_explicit(&entity.min_dep_count, .Relaxed) > 0 {
		return
	}
	stack := new([dynamic]^Entity, heap_allocator())
	stack^ = make([dynamic]^Entity, 0, 64, heap_allocator())
	append(stack, entity)
	thread_pool_add_task(&min_dep_tasks, add_dependency_to_set_worker, stack)
}

// gb_internal void force_add_dependency_entity(Checker *c, Scope *scope, String const &name)
force_add_dependency_entity :: proc(c: ^Checker, scope: ^Scope, name: string) {
	hash: u32 = 0
	interned := string_interner_insert(name, 0, &hash)
	e := scope_lookup(scope, interned, hash)
	if e == nil {
		return
	}
	fmt.assertf(e != nil, "unable to find %s", name)
	sync.atomic_or(&e.flags, EntityFlag_Used)
	add_dependency_to_set(c, e)
}

// gb_internal void collect_testing_procedures_of_package(Checker *c, AstPackage *pkg)
collect_testing_procedures_of_package :: proc(c: ^Checker, pkg: ^AstPackage) {
	testing_package := get_core_package(&c.info, "testing")
	testing_scope := testing_package.scope
	hash: u32
	interned := string_interner_insert("Test_Signature", 0, &hash)
	test_signature := scope_lookup_current(testing_scope, interned, hash)

	for e in c.info.entities {
		if e.pkg != pkg {
			continue
		}
		if e.kind != Entity_Procedure {
			continue
		}
		if sync.atomic_load(&e.flags) & EntityFlag_Test == 0 {
			continue
		}

		name := e.token.string
		_ = name
		is_tester := true
		t := base_type(e.type)
		assert(t.kind == Type_Proc)
		if are_types_identical(t, base_type(test_signature.type)) {
			// Good
		} else {
			str := type_to_string(t)
			error(
				e.token,
				"Testing procedures must have a signature type of proc(^testing.T), got %s",
				strings.to_string(str),
			)
			gb_string_free(str)
			is_tester = false
		}
		if is_tester {
			add_dependency_to_set(c, e)
			append(&c.info.testing_procedures, e)
		}
	}
}

// gb_internal WORKER_TASK_PROC(add_definitions_to_set_worker)
add_definitions_to_set_worker :: proc(data: rawptr) -> int {
	c := sync.atomic_load_explicit(&global_checker_ptr, .Relaxed)
	builtin_scope := builtin_pkg.scope
	for e in (cast(^[]^Entity)data)^ {
		if e.scope == builtin_scope {
			if e.type == nil {
				add_dependency_to_set_threaded(c, e)
			}
		} else if e.kind == Entity_Procedure {
			if e.Procedure.is_export && sync.atomic_load(&e.flags) & EntityFlag_Overridden == 0 {
				add_dependency_to_set_threaded(c, e)
			}
		} else if e.kind == Entity_Variable {
			if e.Variable.is_export {
				add_dependency_to_set_threaded(c, e)
			}
		}
	}
	return 0
}

// gb_internal void generate_minimum_dependency_set_internal(Checker *c, Entity *start)
generate_minimum_dependency_set_internal :: proc(c: ^Checker, start: ^Entity) {
	// auto const &add_to_set = add_dependency_to_set;
	add_to_set :: add_dependency_to_set_threaded

	e: ^Entity
	for mpsc_dequeue(&c.info.required_foreign_imports_through_force_queue, &e) {
		append(&c.info.required_foreign_imports_through_force, e)
		add_to_set(c, e)
	}
	for mpsc_dequeue(&c.info.required_global_variable_queue, &e) {
		sync.atomic_or(&e.flags, EntityFlag_Used)
		add_to_set(c, e)
	}

	for e in c.info.entities {
		#partial switch e.kind {
		case Entity_Variable:
			if e.Variable.is_export {
				add_to_set(c, e)
			} else if sync.atomic_load(&e.flags) & EntityFlag_Require != 0 {
				add_to_set(c, e)
			}
		case Entity_Procedure:
			if e.Procedure.is_export && sync.atomic_load(&e.flags) & EntityFlag_Overridden == 0 {
				add_to_set(c, e)
			} else if sync.atomic_load(&e.flags) & EntityFlag_Require != 0 {
				add_to_set(c, e)
			}
			if sync.atomic_load(&e.flags) & EntityFlag_Init != 0 {
				t := base_type(e.type)
				assert(t.kind == Type_Proc)
				is_init := true
				if t.Proc.param_count != 0 || t.Proc.result_count != 0 {
					str := type_to_string(t)
					error(
						e.token,
						"@(init) procedures must have a signature type with no parameters nor results, got %s",
						strings.to_string(str),
					)
					gb_string_free(str)
					is_init = false
				}
				feature_flags := check_feature_flags(e)
				if feature_flags & OptInFeatureFlag_GlobalContext == 0 {
					if t.Proc.calling_convention != ProcCC_Contextless {
						begin_error_block()
						defer end_error_block()
						error(
							e.token,
							"@(init) procedures must be declared as \"contextless\"",
						)
						error_line(
							"\tSuggestion: this can be bypassed, for the time being, with '#+feature global-context'",
						)
					}
				}
				if sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg) == 0 {
					error(
						e.token,
						"@(init) procedures must be declared at the file scope",
					)
					is_init = false
				}
				if sync.atomic_load(&e.flags) & EntityFlag_Disabled != 0 {
					warning(
						e.token,
						"This @(init) procedure is disabled; you must call it manually",
					)
					is_init = false
				}
				if is_blank_ident(e.token) {
					error(
						e.token,
						"An @(init) procedure must not use a blank identifier as its name",
					)
				}
				if is_init {
					add_to_set(c, e)
					append(&c.info.init_procedures, e)
				}
			} else if sync.atomic_load(&e.flags) & EntityFlag_Fini != 0 {
				t := base_type(e.type)
				assert(t.kind == Type_Proc)
				is_fini := true
				if t.Proc.param_count != 0 || t.Proc.result_count != 0 {
					str := type_to_string(t)
					error(
						e.token,
						"@(fini) procedures must have a signature type with no parameters nor results, got %s",
						strings.to_string(str),
					)
					gb_string_free(str)
					is_fini = false
				}
				feature_flags := check_feature_flags(e)
				if feature_flags & OptInFeatureFlag_GlobalContext == 0 {
					if t.Proc.calling_convention != ProcCC_Contextless {
						begin_error_block()
						defer end_error_block()
						error(
							e.token,
							"@(fini) procedures must be declared as \"contextless\"",
						)
						error_line(
							"\tSuggestion: this can be bypassed, for the time being, with '#+feature global-context'",
						)
					}
				}
				if sync.atomic_load(&e.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg) == 0 {
					error(
						e.token,
						"@(fini) procedures must be declared at the file scope",
					)
					is_fini = false
				}
				if is_blank_ident(e.token) {
					error(
						e.token,
						"An @(fini) procedure must not use a blank identifier as its name",
					)
				}
				if is_fini {
					add_to_set(c, e)
					append(&c.info.fini_procedures, e)
				}
			}
		}
	}

	if build_context.command_kind == Command_test {
		testing_package := get_core_package(&c.info, "testing")
		testing_scope := testing_package.scope
		// Add all of testing library as a dependency
		it := scope_map_begin(&testing_scope.elements)
		end := scope_map_end(&testing_scope.elements)
		for !ScopeMapIterator_operator_equal(&it, end) {
			entry := ScopeMapIterator_operator_cast(&it)
			e := entry[0].value
			if e != nil {
				sync.atomic_or(&e.flags, EntityFlag_Used)
				add_to_set(c, e)
			}
			ScopeMapIterator_operator_increment(&it)
		}
		pkg := c.info.init_package
		collect_testing_procedures_of_package(c, pkg)
		if build_context.test_all_packages {
			for entry in c.info.packages.entries {
				pkg := entry.value
				collect_testing_procedures_of_package(c, pkg)
			}
		}
	} else if start != nil {
		sync.atomic_or(&start.flags, EntityFlag_Used)
		add_to_set(c, start)
	}
}

// gb_internal void generate_minimum_dependency_set(Checker *c, Entity *start)
generate_minimum_dependency_set :: proc(c: ^Checker, start: ^Entity) {
	// required runtime entities
	{
		entities := []string {
			// Odin types
			"Source_Code_Location",
			"Context",
			"Allocator",
			"Logger",

			// Odin internal procedures
			"__init_context",
			// str_lit("cstring_to_string"),
			"_cleanup_runtime",

			// Pseudo-CRT required procedures
			"memset",

			// Utility procedures
			"memory_equal",
			"memory_compare",
			"memory_compare_zero",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}

	// Only required if no CRT is present
	if build_context.no_crt {
		entities := []string{"memcpy", "memmove"}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if build_context.metrics.arch == TargetArch_arm32 {
		entities := []string{"aeabi_d2h"}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if is_arch_wasm() {
		entities := []string {
			// 	// Extended data type internal procedures
			// 	str_lit("umodti3"),
			// 	str_lit("udivti3"),
			// 	str_lit("modti3"),
			// 	str_lit("divti3"),
			// 	str_lit("fixdfti"),
			// 	str_lit("fixunsdfti"),
			// 	str_lit("fixunsdfdi"),
			// 	str_lit("floattidf"),
			// 	str_lit("floattidf_unsigned"),
			// 	str_lit("truncsfhf2"),
			// 	str_lit("truncdfhf2"),
			// 	str_lit("gnu_h2f_ieee"),
			// 	str_lit("gnu_f2h_ieee"),
			// 	str_lit("extendhfsf2"),

			// WASM Specific
			"__ashlti3",
			"__multi3",
			"__lshrti3",
			"__ashrti3",
			"__muloti4",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if !build_context.no_rtti {
		entities := []string {
			// Odin types
			"Type_Info",

			// Global variables
			"type_table",
			"__type_info_of",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if !build_context.no_entry_point {
		entities := []string {
			// Global variables
			"args__",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if build_context.command_kind == Command_test &&
	   build_context.metrics.os == TargetOs_wasi {
		entities := []string{"_wasi_setup_args"}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if build_context.no_crt && !is_arch_wasm() {
		entities := []string {
			// NOTE(bill): Only if these exist
			"_tls_index",
			"_fltused",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if !build_context.no_bounds_check {
		entities := []string {
			// Bounds checking related procedures
			"bounds_check_error_contextless",
			"bounds_check_error_with_context",
			"matrix_bounds_check_error_contextless",
			"matrix_bounds_check_error_with_context",
			"slice_expr_error_hi_contextless",
			"slice_expr_error_hi_with_context",
			"slice_expr_error_lo_hi_contextless",
			"slice_expr_error_lo_hi_with_context",
			"multi_pointer_slice_expr_error_contextless",
			"multi_pointer_slice_expr_error_with_context",

			// Runtimes from before the `contextless`/`with_context` split
			"bounds_check_error",
			"matrix_bounds_check_error",
			"slice_expr_error_hi",
			"slice_expr_error_lo_hi",
			"multi_pointer_slice_expr_error",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}
	if mpsc_count(&c.info.objc_class_implementations) > 0 {
		entities := []string {
			"objc_lookUpClass",
			"sel_registerName",
			"objc_allocateClassPair",
			"objc_registerClassPair",
			"class_addMethod",
			"class_addIvar",
			"class_getInstanceVariable",
			"ivar_getOffset",
			"object_getClass",
		}
		for name in entities {
			force_add_dependency_entity(c, c.info.runtime_package.scope, name)
		}
	}

	{ 	// init min dep basic equal procs
		procs := [?]struct {
			kind: BasicKind,
			name: string,
		} {
			{Basic_complex32, "complex32_eq"},
			{Basic_complex64, "complex64_eq"},
			{Basic_complex128, "complex128_eq"},
			{Basic_quaternion64, "quaternion64_eq"},
			{Basic_quaternion128, "quaternion128_eq"},
			{Basic_quaternion256, "quaternion256_eq"},
			{Basic_cstring, "cstring_eq"},
			{Basic_string, "string_eq"},
			{Basic_cstring16, "cstring16_eq"},
			{Basic_string16, "string16_eq"},
		}
		for p in procs {
			hash: u32
			key := string_interner_insert(p.name, 0, &hash)
			min_dep_basic_equal_procs[p.kind] = scope_lookup(
				c.info.runtime_package.scope,
				key,
				hash,
			)
		}
	}

	add_dependency_to_set(c, c.info.instrumentation_enter_entity)
	add_dependency_to_set(c, c.info.instrumentation_exit_entity)

	// NOTE(bill): This can be done in parallel as nearly all definitions are of locals which add nothing
	CHUNK_SIZE :: 4096
	chunks := make(
		[dynamic][]^Entity,
		0,
		len(c.info.definitions) / CHUNK_SIZE + 1,
		heap_allocator(),
	)
	defer delete(chunks)
	for i := 0; i < len(c.info.definitions); i += CHUNK_SIZE {
		append(
			&chunks,
			c.info.definitions[i:min(i + CHUNK_SIZE, len(c.info.definitions))],
		)
	}
	for &chunk in chunks {
		thread_pool_add_task(&min_dep_tasks, add_definitions_to_set_worker, &chunk)
	}
	generate_minimum_dependency_set_internal(c, start)
	thread_pool_wait(&min_dep_tasks)
}

// gb_internal gb_inline bool is_entity_a_dependency(Entity *e)
is_entity_a_dependency :: proc(e: ^Entity) -> bool {
	#partial switch e.kind {
	case Entity_Procedure:
		return true
	case Entity_Constant, Entity_Variable:
		return e.pkg != nil
	case Entity_TypeName:
		return false
	}
	return false
}

// NOTE(bill): A variable depends on every variable reachable from its declaration through procedures and constants,
// as its initializer may read any of them. Variables are not walked through, as they are ordered by their own edges.
// Each node's search only reads, and only writes its own successors, so the searches run in parallel.
// gb_internal WORKER_TASK_PROC(generate_entity_dependency_graph_edges_worker)
generate_entity_dependency_graph_edges_worker :: proc(data: rawptr) -> int {
	work := cast(^EntityGraphEdgesWork)data
	visited: PtrSet(^Entity)
	defer ptr_set_destroy(&visited)
	visited_list := make([dynamic]^Entity, 0, 64, heap_allocator())
	defer delete(visited_list)
	stack := make([dynamic]^Entity, 0, 64, heap_allocator())
	defer delete(stack)

	// NOTE: a few searches at a time, so a thread which takes one, e.g. one waiting for something else, is not held
	// for long, and the task is pushed again while there are more
	SEARCHES_PER_TASK :: 8
	for searches := 0; searches < SEARCHES_PER_TASK; searches += 1 {
		index := sync.atomic_add_explicit(&work.next, 1, .Relaxed)
		if index >= len(work.nodes) {break}
		n := work.nodes[index]
		ptr_set_clear(&visited)
		clear(&visited_list)
		clear(&stack)
		decl := decl_info_of_entity(n.entity)
		if decl == nil {continue}
		for dep in decl.deps.entries {append(&stack, dep)}
		for len(stack) > 0 {
			dep := pop(&stack)
			assert(dep != nil)
			if sync.atomic_load(&dep.flags) & EntityFlag_Field != 0 {continue}
			if !is_entity_a_dependency(dep) {continue}
			if dep.kind == Entity_Variable {
				m := map_get(work.vars, dep)
				// NOTE(bill): a variable naming itself, e.g. `t: struct { next: ^type_of(t) }`, is not an initialization cycle
				if m != nil && m^ != n {entity_graph_node_set_add(&n.succ, m^)}
				continue
			}
			if ptr_set_update(&visited, dep) {continue}
			append(&visited_list, dep)
			dep_decl := decl_info_of_entity(dep)
			if dep_decl != nil {
				for next in dep_decl.deps.entries {append(&stack, next)}
			}
		}
	}
	if sync.atomic_load_explicit(&work.next, .Relaxed) < len(work.nodes) {
		sync.atomic_add_explicit(&work.tasks_left, 1, .Relaxed)
		thread_pool_add_task(
			work.group,
			generate_entity_dependency_graph_edges_worker,
			work,
		)
	}
	if sync.atomic_sub_explicit(&work.tasks_left, 1, .Acq_Rel) == 1 {
		map_destroy(work.vars)
		thread_pool_add_task(
			work.group,
			calculate_global_init_order_worker,
			work.init_order,
		)
	}
	return 0
}

// gb_internal WORKER_TASK_PROC(generate_entity_dependency_graph_variables_worker)
generate_entity_dependency_graph_variables_worker :: proc(
	data: rawptr,
) -> int {
	chunk := cast(^EntityGraphVariablesChunk)data
	for e in chunk.entities {
		if e != nil && e.kind == Entity_Variable && is_entity_a_dependency(e) {
			append(&chunk.variables, e)
		}
	}
	return 0
}

// The nodes, one for each global variable, in the order of the entities
// gb_internal void generate_entity_dependency_graph_nodes(EntityGraph *g, CheckerInfo *info, Arena *arena)
generate_entity_dependency_graph_nodes :: proc(
	g: ^EntityGraph,
	info: ^CheckerInfo,
	arena: Allocator,
) {
	// NOTE: the entities are looked through in parallel, as reading each to find the few variables was most of the
	// time, and the nodes are then made in the same order as before
	CHUNK_SIZE :: 1024
	chunks := make(
		[dynamic]EntityGraphVariablesChunk,
		0,
		len(info.entities) / CHUNK_SIZE + 1,
		heap_allocator(),
	)
	defer delete(chunks)
	for i := 0; i < len(info.entities); i += CHUNK_SIZE {
		entities := info.entities[i:min(i + CHUNK_SIZE, len(info.entities))]
		variables := make([dynamic]^Entity, heap_allocator())
		append(&chunks, EntityGraphVariablesChunk{entities, variables})
	}
	{
		group: TaskGroup
		for &chunk in chunks {
			thread_pool_add_task(
				&group,
				generate_entity_dependency_graph_variables_worker,
				&chunk,
			)
		}
		thread_pool_wait(&group)
	}
	variable_count := 0
	for &chunk in chunks {variable_count += len(chunk.variables)}
	map_init(&g.vars, variable_count)
	g.nodes = make([dynamic]^EntityGraphNode, 0, variable_count, arena)
	for &chunk in chunks {
		for e in chunk.variables {
			n := new(EntityGraphNode, arena)
			n.entity = e
			map_set(&g.vars, e, n)
			append(&g.nodes, n)
		}
		delete(chunk.variables)
	}
}

// gb_internal void start_calculate_global_init_order(EntityGraph *g, CheckerInfo *info)
start_calculate_global_init_order :: proc(
	g: ^EntityGraph,
	info: ^CheckerInfo,
) {
	g.init_order = {info, g.nodes}
	if len(g.nodes) == 0 {
		map_destroy(&g.vars)
		return
	}
	task_count := min(
		thread_pool_thread_count(&global_thread_pool),
		len(g.nodes),
	)
	g.edges_work.vars = &g.vars
	g.edges_work.nodes = g.nodes[:]
	sync.atomic_store(&g.edges_work.tasks_left, task_count)
	g.edges_work.group = &g.tasks
	g.edges_work.init_order = &g.init_order
	for i := 0; i < task_count; i += 1 {
		thread_pool_add_task(
			&g.tasks,
			generate_entity_dependency_graph_edges_worker,
			&g.edges_work,
		)
	}
}

// gb_internal Entity *find_core_entity(Checker *c, String name)
find_core_entity :: proc(c: ^Checker, name: string) -> ^Entity {
	hash: u32
	interned := string_interner_insert(name, 0, &hash)
	e := scope_lookup_current(c.info.runtime_package.scope, interned, hash)
	if e == nil {
		compiler_error("Could not find type declaration for '%s'\n", name)
		// NOTE(bill): This will exit the program as it's cannot continue without it!
	}
	return e
}

// gb_internal Type *find_core_type(Checker *c, String name)
find_core_type :: proc(c: ^Checker, name: string) -> ^Type {
	hash: u32
	interned := string_interner_insert(name, 0, &hash)
	e := scope_lookup_current(c.info.runtime_package.scope, interned, hash)
	if e == nil {
		compiler_error("Could not find type declaration for '%s'\n", name)
		// NOTE(bill): This will exit the program as it's cannot continue without it!
	}
	if e.type == nil {
		check_single_global_entity(c, e, e.decl_info, nil)
	}
	assert(e.type != nil)
	return e.type
}

// gb_internal Entity *find_entity_in_pkg(CheckerInfo *info, String const &pkg, String const &name)
find_entity_in_pkg :: proc(
	info: ^CheckerInfo,
	pkg: string,
	name: string,
) -> ^Entity {
	hash: u32
	interned := string_interner_insert(name, 0, &hash)
	package_ := get_core_package(info, pkg)
	e := scope_lookup_current(package_.scope, interned, hash)
	if e == nil {
		compiler_error("Could not find type declaration for '%s.%s'\n", pkg, name)
		// NOTE(bill): This will exit the program as it's cannot continue without it!
	}
	return e
}

// gb_internal Type *find_type_in_pkg(CheckerInfo *info, String const &pkg, String const &name)
find_type_in_pkg :: proc(
	info: ^CheckerInfo,
	pkg: string,
	name: string,
) -> ^Type {
	hash: u32
	interned := string_interner_insert(name, 0, &hash)
	package_ := get_core_package(info, pkg)
	e := scope_lookup_current(package_.scope, interned, hash)
	if e == nil {
		compiler_error("Could not find type declaration for '%s.%s'\n", pkg, name)
		// NOTE(bill): This will exit the program as it's cannot continue without it!
	}
	assert(e.type != nil)
	return e.type
}

// gb_internal CheckerTypePath *new_checker_type_path()
new_checker_type_path :: proc() -> ^CheckerTypePath {
	// TODO(bill): Cache to reuse `CheckerTypePath
	tp := checker_type_path_free_list
	if tp == nil {
		tp = permanent_alloc_item(CheckerTypePathFreelist)
		tp.value = make(CheckerTypePath, 0, 16, permanent_allocator())
	} else {
		checker_type_path_free_list = tp.next
		tp.next = nil
	}
	return &tp.value
}

// gb_internal void destroy_checker_type_path(CheckerTypePath *path)
destroy_checker_type_path :: proc(path: ^CheckerTypePath) {
	tp := cast(^CheckerTypePathFreelist)path
	clear(&tp.value)
	tp.next = checker_type_path_free_list
	checker_type_path_free_list = tp
}

// gb_internal void check_type_path_push(CheckerContext *c, Entity *e)
check_type_path_push :: proc(c: ^CheckerContext, e: ^Entity) {
	assert(c.type_path != nil)
	assert(e != nil)
	append(c.type_path, e)
}

// gb_internal Entity *check_type_path_pop(CheckerContext *c)
check_type_path_pop :: proc(c: ^CheckerContext) -> ^Entity {
	assert(c.type_path != nil)
	return pop(c.type_path)
}

// gb_internal Array<Entity *> proc_group_entities(CheckerContext *c, Operand o)
proc_group_entities :: proc(
	c: ^CheckerContext,
	o: Operand,
) -> [dynamic]^Entity {
	procs: [dynamic]^Entity
	if o.mode == Addressing_ProcGroup {
		assert(o.proc_group != nil)
		if o.proc_group.kind == Entity_ProcGroup {
			check_entity_decl(c, o.proc_group, nil, nil)
			return o.proc_group.ProcGroup.entities
		}
	}
	return procs
}

// gb_internal Array<Entity *> proc_group_entities_cloned(CheckerContext *c, Operand o)
proc_group_entities_cloned :: proc(
	c: ^CheckerContext,
	o: Operand,
) -> [dynamic]^Entity {
	entities := proc_group_entities(c, o)
	if len(entities) == 0 {
		return {}
	}
	result := make([dynamic]^Entity, 0, len(entities), permanent_allocator())
	append(&result, ..entities[:])
	return result
}

// gb_internal void init_core_type_info(Checker *c)
init_core_type_info :: proc(c: ^Checker) {
	if (t_type_info != nil) {
		return
	}
	type_info_entity := find_core_entity(c, "Type_Info")
	assert(type_info_entity != nil)
	if (type_info_entity.type == nil) {
		check_single_global_entity(c, type_info_entity, type_info_entity.decl_info)
	}
	assert(type_info_entity.type != nil)

	t_type_info = type_info_entity.type
	t_type_info_ptr = alloc_type_pointer(t_type_info)
	assert(is_type_struct(type_info_entity.type))
	tis := &base_type(type_info_entity.type).Struct

	type_info_enum_value := find_core_entity(c, "Type_Info_Enum_Value")

	t_type_info_enum_value = type_info_enum_value.type
	t_type_info_enum_value_ptr = alloc_type_pointer(t_type_info_enum_value)

	assert(len(tis.fields) == 5)

	type_info_string_encoding_kind := find_core_entity(
		c,
		"Type_Info_String_Encoding_Kind",
	)
	t_type_info_string_encoding_kind = type_info_string_encoding_kind.type

	type_info_variant := tis.fields[4]
	tiv_type := type_info_variant.type
	assert(is_type_union(tiv_type))
	t_type_info_variant = base_type(tiv_type)

	t_type_info_named = find_core_type(c, "Type_Info_Named")
	t_type_info_integer = find_core_type(c, "Type_Info_Integer")
	t_type_info_rune = find_core_type(c, "Type_Info_Rune")
	t_type_info_float = find_core_type(c, "Type_Info_Float")
	t_type_info_quaternion = find_core_type(c, "Type_Info_Quaternion")
	t_type_info_complex = find_core_type(c, "Type_Info_Complex")
	t_type_info_string = find_core_type(c, "Type_Info_String")
	t_type_info_boolean = find_core_type(c, "Type_Info_Boolean")
	t_type_info_any = find_core_type(c, "Type_Info_Any")
	t_type_info_typeid = find_core_type(c, "Type_Info_Type_Id")
	t_type_info_pointer = find_core_type(c, "Type_Info_Pointer")
	t_type_info_multi_pointer = find_core_type(c, "Type_Info_Multi_Pointer")
	t_type_info_procedure = find_core_type(c, "Type_Info_Procedure")
	t_type_info_array = find_core_type(c, "Type_Info_Array")
	t_type_info_enumerated_array = find_core_type(
		c,
		"Type_Info_Enumerated_Array",
	)
	t_type_info_dynamic_array = find_core_type(c, "Type_Info_Dynamic_Array")
	t_type_info_slice = find_core_type(c, "Type_Info_Slice")
	t_type_info_parameters = find_core_type(c, "Type_Info_Parameters")
	t_type_info_struct = find_core_type(c, "Type_Info_Struct")
	t_type_info_union = find_core_type(c, "Type_Info_Union")
	t_type_info_enum = find_core_type(c, "Type_Info_Enum")
	t_type_info_map = find_core_type(c, "Type_Info_Map")
	t_type_info_bit_set = find_core_type(c, "Type_Info_Bit_Set")
	t_type_info_simd_vector = find_core_type(c, "Type_Info_Simd_Vector")
	t_type_info_matrix = find_core_type(c, "Type_Info_Matrix")
	t_type_info_soa_pointer = find_core_type(c, "Type_Info_Soa_Pointer")
	t_type_info_bit_field = find_core_type(c, "Type_Info_Bit_Field")
	t_type_info_fixed_capacity_dynamic_array = find_core_type(
		c,
		"Type_Info_Fixed_Capacity_Dynamic_Array",
	)

	t_type_info_named_ptr = alloc_type_pointer(t_type_info_named)
	t_type_info_integer_ptr = alloc_type_pointer(t_type_info_integer)
	t_type_info_rune_ptr = alloc_type_pointer(t_type_info_rune)
	t_type_info_float_ptr = alloc_type_pointer(t_type_info_float)
	t_type_info_quaternion_ptr = alloc_type_pointer(t_type_info_quaternion)
	t_type_info_complex_ptr = alloc_type_pointer(t_type_info_complex)
	t_type_info_string_ptr = alloc_type_pointer(t_type_info_string)
	t_type_info_boolean_ptr = alloc_type_pointer(t_type_info_boolean)
	t_type_info_any_ptr = alloc_type_pointer(t_type_info_any)
	t_type_info_typeid_ptr = alloc_type_pointer(t_type_info_typeid)
	t_type_info_pointer_ptr = alloc_type_pointer(t_type_info_pointer)
	t_type_info_multi_pointer_ptr = alloc_type_pointer(t_type_info_multi_pointer)
	t_type_info_procedure_ptr = alloc_type_pointer(t_type_info_procedure)
	t_type_info_array_ptr = alloc_type_pointer(t_type_info_array)
	t_type_info_enumerated_array_ptr = alloc_type_pointer(
		t_type_info_enumerated_array,
	)
	t_type_info_dynamic_array_ptr = alloc_type_pointer(t_type_info_dynamic_array)
	t_type_info_slice_ptr = alloc_type_pointer(t_type_info_slice)
	t_type_info_parameters_ptr = alloc_type_pointer(t_type_info_parameters)
	t_type_info_struct_ptr = alloc_type_pointer(t_type_info_struct)
	t_type_info_union_ptr = alloc_type_pointer(t_type_info_union)
	t_type_info_enum_ptr = alloc_type_pointer(t_type_info_enum)
	t_type_info_map_ptr = alloc_type_pointer(t_type_info_map)
	t_type_info_bit_set_ptr = alloc_type_pointer(t_type_info_bit_set)
	t_type_info_simd_vector_ptr = alloc_type_pointer(t_type_info_simd_vector)
	t_type_info_matrix_ptr = alloc_type_pointer(t_type_info_matrix)
	t_type_info_soa_pointer_ptr = alloc_type_pointer(t_type_info_soa_pointer)
	t_type_info_bit_field_ptr = alloc_type_pointer(t_type_info_bit_field)
	t_type_info_fixed_capacity_dynamic_array_ptr = alloc_type_pointer(
		t_type_info_fixed_capacity_dynamic_array,
	)

	variant_types := [28]^Type {
		t_type_info_named,
		t_type_info_integer,
		t_type_info_rune,
		t_type_info_float,
		t_type_info_complex,
		t_type_info_quaternion,
		t_type_info_string,
		t_type_info_boolean,
		t_type_info_any,
		t_type_info_typeid,
		t_type_info_pointer,
		t_type_info_multi_pointer,
		t_type_info_procedure,
		t_type_info_array,
		t_type_info_enumerated_array,
		t_type_info_dynamic_array,
		t_type_info_slice,
		t_type_info_parameters,
		t_type_info_struct,
		t_type_info_union,
		t_type_info_enum,
		t_type_info_map,
		t_type_info_bit_set,
		t_type_info_simd_vector,
		t_type_info_matrix,
		t_type_info_soa_pointer,
		t_type_info_bit_field,
		t_type_info_fixed_capacity_dynamic_array,
	}
	assert(len(variant_types) == int(Typeid__COUNT))

	wait_for_record_signal(
		&t_type_info_variant.Union.variants_wait_signal,
		&t_type_info_variant.Union.checking_thread,
	)
	variants := t_type_info_variant.Union.variants
	fmt.assertf(len(variants) == int(Typeid__COUNT), "%d", len(variants))
	for i in 0 ..< len(variants) {
		vt := variants[i]
		is_pointer := is_type_pointer(vt)
		if !is_pointer {
			got := type_to_string(vt)
			defer gb_string_free(got)
			fmt.assertf(
				is_pointer,
				"runtime.Type_Info.variant must be a union of pointers, got %s",
				got,
			)
		}
		variant := type_deref(vt, false)
		same_type := are_types_identical(variant, variant_types[i])
		if !same_type {
			got := type_to_string(variant)
			expected := type_to_string(variant_types[i])
			defer gb_string_free(got)
			defer gb_string_free(expected)
			fmt.assertf(same_type, "%s vs %s", got, expected)
		}

		rec := base_type(variant_types[i])
		assert(rec.kind == Type_Struct)
		wait_for_struct_fields(rec)
		assert(len(rec.Struct.fields) >= 1)
		header := rec.Struct.fields[0]
		is_using := (sync.atomic_load(&header.flags) & EntityFlag_Using) != 0
		if !is_using {
			variant_name := type_to_string(variant_types[i])
			defer gb_string_free(variant_name)
			fmt.assertf(is_using, "%s", variant_name)
		}
		same_header_type := are_types_identical(header.type, t_type_info)
		assert(same_header_type)
	}
}

// gb_internal void init_mem_allocator(Checker *c)
init_mem_allocator :: proc(c: ^Checker) {
	if (t_allocator != nil) {
		return
	}
	t_allocator = find_core_type(c, "Allocator")
	t_allocator_ptr = alloc_type_pointer(t_allocator)
	t_allocator_error = find_core_type(c, "Allocator_Error")
}

// gb_internal void init_core_context(Checker *c)
init_core_context :: proc(c: ^Checker) {
	if (t_context != nil) {
		return
	}
	t_context = find_core_type(c, "Context")
	t_context_ptr = alloc_type_pointer(t_context)
}

// gb_internal void init_core_source_code_location(Checker *c)
init_core_source_code_location :: proc(c: ^Checker) {
	if (t_source_code_location != nil) {
		return
	}
	t_source_code_location = find_core_type(c, "Source_Code_Location")
	t_source_code_location_ptr = alloc_type_pointer(t_source_code_location)
}

// gb_internal void init_core_load_directory_file(Checker *c)
init_core_load_directory_file :: proc(c: ^Checker) {
	if (t_load_directory_file != nil) {
		return
	}
	t_load_directory_file = find_core_type(c, "Load_Directory_File")
	t_load_directory_file_ptr = alloc_type_pointer(t_load_directory_file)
	t_load_directory_file_slice = alloc_type_slice(t_load_directory_file)
}

// gb_internal void init_core_map_type(Checker *c)
init_core_map_type :: proc(c: ^Checker) {
	if (t_map_info != nil) {
		return
	}
	init_mem_allocator(c)
	t_map_info = find_core_type(c, "Map_Info")
	t_map_cell_info = find_core_type(c, "Map_Cell_Info")
	t_raw_map = find_core_type(c, "Raw_Map")

	t_map_info_ptr = alloc_type_pointer(t_map_info)
	t_map_cell_info_ptr = alloc_type_pointer(t_map_cell_info)
	t_raw_map_ptr = alloc_type_pointer(t_raw_map)
}

// gb_internal void init_core_objc_c(Checker *c)
init_core_objc_c :: proc(c: ^Checker) {
	if (build_context.metrics.os == TargetOs_darwin) {
		t_objc_super = find_core_type(c, "objc_super")
		t_objc_super_ptr = alloc_type_pointer(t_objc_super)
	}
}

// gb_internal void init_preload(Checker *c)
init_preload :: proc(c: ^Checker) {
	init_core_type_info(c)
	init_mem_allocator(c)
	init_core_context(c)
	init_core_source_code_location(c)
	init_core_map_type(c)
	init_core_objc_c(c)
}

// gb_internal ExactValue check_decl_attribute_value(CheckerContext *c, Ast *value, Type *type_hint = nullptr)
check_decl_attribute_value :: proc(
	c: ^CheckerContext,
	value: ^Ast,
	type_hint: ^Type = nil,
) -> ExactValue {
	ev: ExactValue
	if value != nil {
		op: Operand
		if type_hint != nil {
			check_expr_with_type_hint(c, &op, value, type_hint)
		} else {
			check_expr(c, &op, value)
		}
		if op.mode != Addressing_Invalid {
			if op.mode == Addressing_Constant {
				ev = op.value
			} else {
				error(value, "Expected a constant attribute element")
			}
		}
	}
	return ev
}

// gb_internal bool is_foreign_name_valid(String const &name)
is_foreign_name_valid :: proc(name: string) -> bool {
	if len(name) == 0 {
		return false
	}
	offset := 0
	for offset < len(name) {
		remaining := len(name) - offset
		rune_, width := utf8.decode_rune_in_string(name[offset:])
		if rune_ == utf8.RUNE_ERROR && width == 1 {
			return false
		} else if rune_ == 0xfeff && remaining > 0 {
			return false
		}

		// TODO(bill, 2026-06-02): This entire logic needs to be completely figured out
		// as to what should be allowed or not
		// The original limitations of `-$._ +` and alphanumeric was more of an assumption
		// than the actual technical limitations of all linkers.
		if offset == 0 {
			switch rune_ {
			case '-', '$', '.', '_', ':', '?', '@':
			case:
				ch := u8(rune_)
				if !((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')) {
					return false
				}
			}
		} else {
			n := utf8proc_charwidth(rune_)
			if n <= 0 {
				// not a printable character
				return false
			}
		}
		offset += width
	}
	return true
}

// gb_internal DECL_ATTRIBUTE_PROC(foreign_block_decl_attribute)
foreign_block_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	ev := check_decl_attribute_value(c, value)

	if (name == ATTRIBUTE_USER_TAG_NAME) {
		if (ev.kind != ExactValue_String) {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "default_calling_convention") {
		if (ev.kind == ExactValue_String) {
			cc := string_to_calling_convention(ev.value_string)
			if (cc == ProcCC_Invalid) {
				error(
					elem,
					"Unknown procedure calling convention: '%s'",
					ev.value_string,
				)
			} else {
				c.foreign_context.default_cc = cc
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "link_prefix") {
		if (ev.kind == ExactValue_String) {
			link_prefix := checker_trim_whitespace(ev.value_string)
			if (link_prefix != "" && !is_foreign_name_valid(link_prefix)) {
				error(elem, "Invalid link prefix: '%s'", link_prefix)
			} else {
				c.foreign_context.link_prefix = link_prefix
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "link_suffix") {
		if (ev.kind == ExactValue_String) {
			link_suffix := checker_trim_whitespace(ev.value_string)
			if (link_suffix != "" && !is_foreign_name_valid(link_suffix)) {
				error(elem, "Invalid link suffix: '%s'", link_suffix)
			} else {
				c.foreign_context.link_suffix = link_suffix
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "private") {
		kind := EntityVisiblity_PrivateToPackage
		if (ev.kind == ExactValue_Invalid) {
			// Okay
		} else if (ev.kind == ExactValue_String) {
			v := ev.value_string
			if (v == "file") {
				kind = EntityVisiblity_PrivateToFile
			} else if (v == "package") {
				kind = EntityVisiblity_PrivateToPackage
			} else {
				error(
					value,
					"'%s'  expects no parameter, or a string literal containing \"file\" or \"package\"",
					name,
				)
			}
		} else {
			error(
				value,
				"'%s'  expects no parameter, or a string literal containing \"file\" or \"package\"",
				name,
			)
		}
		c.foreign_context.visibility_kind = kind
		return true
	} else if (name == "require_results") {
		if (value != nil) {
			error(elem, "Expected no value for '%s'", name)
		}
		c.foreign_context.require_results = true
		return true
	}

	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(proc_group_attribute)
proc_group_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if name == ATTRIBUTE_USER_TAG_NAME {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != .ExactValue_String {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "private" {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if name == "objc_name" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == .ExactValue_String {
			if string_is_valid_identifier(ev.value_string) {
				ac.objc_name = ev.value_string
			} else {
				error(
					elem,
					"Invalid identifier for '%s', got '%s'",
					name,
					ev.value_string,
				)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "objc_is_class_method" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == .ExactValue_Bool {
			ac.objc_is_class_method = ev.value_bool
		} else {
			error(elem, "Expected a boolean value for '%s'", name)
		}
		return true
	} else if name == "objc_type" {
		if value == nil {
			error(elem, "Expected a type for '%s'", name)
		} else {
			objc_type := check_type(c, value)
			if objc_type != nil {
				if !has_type_got_objc_class_attribute(objc_type) {
					t := type_to_string(objc_type)
					error(
						value,
						"'%s' expected a named type with the attribute @(obj_class=<string>), got type %s",
						name,
						strings.to_string(t),
					)
					gb_string_free(t)
				} else {
					ac.objc_type = objc_type
				}
			}
		}
		return true
	} else if name == "require_results" {
		if value != nil {
			error(elem, "Expected no value for '%s'", name)
		}
		ac.require_results = true
		return true
	}
	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(proc_decl_attribute)
proc_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if name == ATTRIBUTE_USER_TAG_NAME {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_String {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "private" {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if name == "test" {
		if value != nil {
			error(value, "Expected no value for '%s'", name)
		}
		if c.decl != nil &&
		   (sync.atomic_load(&c.decl.scope.flags) & (ScopeFlag_File | ScopeFlag_Pkg)) == 0 {
			error(elem, "@(test) procedures must be declared at the file scope")
			return true
		}
		ac.test = true
		return true
	} else if name == "export" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_Invalid {
			ac.is_export = true
		} else if ev.kind == ExactValue_Bool {
			ac.is_export = ev.value_bool
		} else {
			error(value, "Expected either a boolean or no parameter for 'export'")
			return false
		}
		return true
	} else if name == "linkage" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_String {
			error(value, "Expected either a string 'linkage'")
			return false
		}
		linkage := ev.value_string
		if (linkage == "internal" ||
			   linkage == "strong" ||
			   linkage == "weak" ||
			   linkage == "link_once") {
			ac.linkage = linkage
		} else {
			begin_error_block()
			defer end_error_block()
			error(elem, "Invalid linkage '%s'. Valid kinds:", linkage)
			error_line("\tinternal\n")
			error_line("\tstrong\n")
			error_line("\tweak\n")
			error_line("\tlink_once\n")
		}
		return true
	} else if name == "require" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_Invalid {
			ac.require_declaration = true
		} else if ev.kind == ExactValue_Bool {
			ac.require_declaration = ev.value_bool
		} else {
			error(value, "Expected either a boolean or no parameter for 'require'")
		}
		return true
	} else if name == "init" {
		if value != nil {
			error(value, "Expected no value for '%s'", name)
		}
		ac.init = true
		return true
	} else if name == "fini" {
		if value != nil {
			error(value, "Expected no value for '%s'", name)
		}
		ac.fini = true
		return true
	} else if name == "deferred" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				error(
					elem,
					"'%s' is not allowed any more, please use one of the following instead: 'deferred_none', 'deferred_in', 'deferred_out'",
					name,
				)
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_out
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_none" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				ac.deferred_procedure.kind = DeferredProcedure_none
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_in" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_in
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_out" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_out
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_in_out" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_in_out
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_in_by_ptr" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_in_by_ptr
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_out_by_ptr" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_out_by_ptr
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "deferred_in_out_by_ptr" {
		if value != nil {
			o: Operand
			check_expr(c, &o, value)
			e := entity_of_node(o.expr)
			if e != nil && e.kind == Entity_Procedure {
				if ac.deferred_procedure.entity != nil {
					error(elem, "Previous usage of a 'deferred_*' attribute")
				}
				ac.deferred_procedure.kind = DeferredProcedure_in_out_by_ptr
				ac.deferred_procedure.entity = e
				return true
			}
		}
		error(elem, "Expected a procedure entity for '%s'", name)
		return false
	} else if name == "link_name" {
		ev := check_decl_attribute_value(c, value)

		if ev.kind == ExactValue_String {
			ac.link_name = ev.value_string
			if !is_foreign_name_valid(ac.link_name) {
				error(elem, "Invalid link name: %s", ac.link_name)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "link_prefix" {
		ev := check_decl_attribute_value(c, value)

		if ev.kind == ExactValue_String {
			ac.link_prefix = ev.value_string
			if len(ac.link_prefix) != 0 && !is_foreign_name_valid(ac.link_prefix) {
				error(elem, "Invalid link prefix: %s", ac.link_prefix)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "link_suffix" {
		ev := check_decl_attribute_value(c, value)

		if ev.kind == ExactValue_String {
			ac.link_suffix = ev.value_string
			if len(ac.link_suffix) != 0 && !is_foreign_name_valid(ac.link_suffix) {
				error(elem, "Invalid link suffix: %s", ac.link_suffix)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "link_section" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			ac.link_section = ev.value_string
			if !is_foreign_name_valid(ac.link_section) {
				error(elem, "Invalid link section: %s", ac.link_section)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "deprecated" {
		ev := check_decl_attribute_value(c, value)

		if ev.kind == ExactValue_String {
			msg := ev.value_string
			if len(msg) == 0 {
				error(elem, "Deprecation message cannot be an empty string")
			} else {
				ac.deprecated_message = msg
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "require_results" {
		if value != nil {
			error(elem, "Expected no value for '%s'", name)
		}
		ac.require_results = true
		return true
	} else if name == "disabled" {
		ev := check_decl_attribute_value(c, value)

		if ev.kind == ExactValue_Bool {
			ac.has_disabled_proc = true
			ac.disabled_proc = ev.value_bool
		} else {
			error(elem, "Expected a boolean value for '%s'", name)
		}
		return true
	} else if name == "cold" {
		if value == nil {
			ac.set_cold = true
		} else {
			ev := check_decl_attribute_value(c, value)
			if ev.kind == ExactValue_Bool {
				ac.set_cold = ev.value_bool
			} else {
				error(
					elem,
					"Expected a boolean value for '%s' or no value whatsoever",
					name,
				)
			}
		}
		return true
	} else if name == "optimization_mode" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			mode := ev.value_string
			if mode == "none" {
				ac.optimization_mode = u32(ProcedureOptimizationMode_None)
			} else if mode == "favor_size" {
				ac.optimization_mode = u32(ProcedureOptimizationMode_FavorSize)
			} else if mode == "minimal" {
				error(
					elem,
					"Invalid optimization_mode 'minimal' for '%s', mode has been removed due to confusion, but 'none' has the same behaviour",
					name,
				)
			} else if mode == "size" {
				error(
					elem,
					"Invalid optimization_mode 'size' for '%s', mode has been removed due to confusion, but 'favor_size' has the same behaviour",
					name,
				)
			} else if mode == "speed" {
				error(
					elem,
					"Invalid optimization_mode 'speed' for '%s', mode has been removed due to confusion, but 'favor_size' has the same behaviour",
					name,
				)
			} else {
				begin_error_block()
				defer end_error_block()
				error(elem, "Invalid optimization_mode for '%s'. Valid modes:", name)
				error_line("\tnone\n")
				error_line("\tfavor_size\n")
			}
		} else {
			error(elem, "Expected a string for '%s'", name)
		}
		return true
	} else if name == "objc_name" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			if string_is_valid_identifier(ev.value_string) {
				ac.objc_name = ev.value_string
			} else {
				error(
					elem,
					"Invalid identifier for '%s', got '%s'",
					name,
					ev.value_string,
				)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "objc_is_class_method" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_Bool {
			ac.objc_is_class_method = ev.value_bool
		} else {
			error(elem, "Expected a boolean value for '%s'", name)
		}
		return true
	} else if name == "objc_type" {
		if value == nil {
			error(elem, "Expected a type for '%s'", name)
		} else {
			objc_type := check_type(c, value)
			if objc_type != nil {
				if !has_type_got_objc_class_attribute(objc_type) {
					t := type_to_string(objc_type)
					error(
						value,
						"'%s' expected a named type with the attribute @(obj_class=<string>), got type %s",
						name,
						strings.to_string(t),
					)
					gb_string_free(t)
				} else {
					ac.objc_type = objc_type
				}
			}
		}
		return true
	} else if name == "objc_implement" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_Bool {
			ac.objc_is_implementation = ev.value_bool

			if !ac.objc_is_implementation {
				ac.objc_is_disabled_implement = true
			}
		} else if ev.kind == ExactValue_Invalid {
			ac.objc_is_implementation = true
		} else {
			error(elem, "Expected a boolean value, or no value, for '%s'", name)
		}

		return true
	} else if name == "objc_selector" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			if string_is_valid_identifier(ev.value_string) {
				ac.objc_selector = ev.value_string
			} else {
				error(
					elem,
					"Invalid identifier for '%s', got '%s'",
					name,
					ev.value_string,
				)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "require_target_feature" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			ac.require_target_feature = ev.value_string
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "enable_target_feature" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_String {
			ac.enable_target_feature = ev.value_string
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "entry_point_only" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.entry_point_only = true
		return true
	} else if name == "no_instrumentation" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind == ExactValue_Invalid {
			ac.no_instrumentation = Instrumentation_Disabled
		} else if ev.kind == ExactValue_Bool {
			if ev.value_bool {
				ac.no_instrumentation = Instrumentation_Disabled
			} else {
				ac.no_instrumentation = Instrumentation_Enabled
			}
		} else {
			error(value, "Expected either a boolean or no parameter for '%s'", name)
			return false
		}
		return true
	} else if name == "instrumentation_enter" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.instrumentation_enter = true
		return true
	} else if name == "instrumentation_exit" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.instrumentation_exit = true
		return true
	} else if name == "no_sanitize_address" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.no_sanitize_address = true
		return true
	} else if name == "no_sanitize_memory" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.no_sanitize_memory = true
		return true
	} else if name == "no_sanitize_thread" {
		if value != nil {
			error(value, "'%s' expects no parameter", name)
		}
		ac.no_sanitize_thread = true
		return true
	} else if name == "fast_math" {
		if value == nil {
			error(
				elem,
				"Expected a constant bit_set of type 'intrinsics.Fast_Math_Flags' for '%s'",
				name,
			)
		} else {
			ev := check_decl_attribute_value(c, value, t_fast_math_flags)
			if ev.kind != ExactValue_Integer {
				error(
					elem,
					"Expected a constant bit_set of type 'intrinsics.Fast_Math_Flags' for '%s'",
					name,
				)
			} else {
				ac.fast_math_flags = exact_value_to_u64(ev)
			}
		}
		return true
	} else if name == "futex" {
		ev := check_decl_attribute_value(c, value, t_futex_operation)
		if value != nil && value.tav.mode == Addressing_Invalid {
			return true
		}
		if value == nil ||
		   ev.kind != ExactValue_Integer ||
		   !are_types_identical(value.tav.type, t_futex_operation) {
			error(
				elem,
				"Expected a constant of type 'intrinsics.Futex_Operation' for '%s', i.e. '.Wait' or '.Wake'",
				name,
			)
			return true
		}
		switch exact_value_to_i64(ev) {
		case i64(OdinFutexOperation_Wait):
			ac.futex = u8(ProcedureFutex_Wait)
		case i64(OdinFutexOperation_Wake):
			ac.futex = u8(ProcedureFutex_Wake)
		}
		return true
	} else if name == "synchronizes" || name == "synchronizes_shared" {
		ev := check_decl_attribute_value(c, value, t_atomic_memory_order)
		if value != nil && value.tav.mode == Addressing_Invalid {
			return true
		}
		if value == nil ||
		   ev.kind != ExactValue_Integer ||
		   !are_types_identical(value.tav.type, t_atomic_memory_order) {
			error(
				elem,
				"Expected a constant of type 'intrinsics.Atomic_Memory_Order' for '%s', e.g. '.Acquire' or '.Release'",
				name,
			)
			return true
		}
		order := exact_value_to_i64(ev)
		if order == i64(OdinAtomicMemoryOrder_relaxed) {
			error(
				elem,
				"'%s' cannot be '.Relaxed', which synchronizes nothing",
				name,
			)
			return true
		}
		if ac.synchronizes != u8(OdinAtomicMemoryOrder_relaxed) {
			error(
				elem,
				"'synchronizes' and 'synchronizes_shared' cannot both be used",
			)
			return true
		}
		ac.synchronizes = u8(order)
		ac.synchronizes_shared = name == "synchronizes_shared"
		return true
	} else if name == "futex_parameter" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_String || len(ev.value_string) == 0 {
			error(elem, "Expected the name of a parameter for '%s'", name)
		} else {
			ac.futex_parameter = ev.value_string
		}
		return true
	}
	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(var_decl_attribute)
var_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if (name == ATTRIBUTE_USER_TAG_NAME) {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String) {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "private") {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if (name == "static") {
		if (value != nil) {
			error(elem, "'static' does not have any parameters")
		}
		ac.is_static = true
		return true
	} else if (name == "rodata") {
		if (value != nil) {
			error(elem, "'rodata' does not have any parameters")
		}
		ac.rodata = true
		return true
	} else if (name == "thread_local") {
		ev := check_decl_attribute_value(c, value)
		if (ac.init_expr_list_count > 0) {
			error(
				elem,
				"A thread local variable declaration cannot have initialization values",
			)
		} else if (c.foreign_context.curr_library != nil) {
			error(elem, "A foreign block variable cannot be thread local")
		} else if (ac.is_export) {
			error(elem, "An exported variable cannot be thread local")
		} else if (ev.kind == ExactValue_Invalid) {
			ac.thread_local_model = "default"
		} else if (ev.kind == ExactValue_String) {
			model := ev.value_string
			if (model == "default" ||
				   model == "globaldynamic" ||
				   model == "localdynamic" ||
				   model == "initialexec" ||
				   model == "localexec") {
				ac.thread_local_model = model
			} else {
				begin_error_block()
				defer end_error_block()
				error(elem, "Invalid thread local model '%s'. Valid models:", model)
				error_line("\tdefault\n")
				error_line("\tglobaldynamic\n")
				error_line("\tlocaldynamic\n")
				error_line("\tinitialexec\n")
				error_line("\tlocalexec\n")
			}
		} else {
			error(elem, "Expected either no value or a string for '%s'", name)
		}
		return true
	} else if (name == "align") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_Integer) {
			error(elem, "Expected a constant integer for '%s'", name)
			return true
		}
		align := exact_value_to_i64(ev)
		if (mp_count_bits(&ev.value_integer) > 60 ||
			   align < 1 ||
			   align > (1 << 31) ||
			   (align & (align - 1)) != 0) {
			str := exact_value_to_string(ev)
			error(
				elem,
				"'%s' must be a power of 2 no greater than 2^31, got %s",
				name,
				strings.to_string(str),
			)
			gb_string_free(str)
		} else {
			ac.align = align
		}
		return true
	}

	if (c.curr_proc_decl != nil) {
		error(elem, "Only a variable at file scope can have a '%s'", name)
		return true
	}

	if (name == "require") {
		if (value != nil) {
			error(elem, "'require' does not have any parameters")
		}
		ac.require_declaration = true
		return true
	} else if (name == "export") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_Invalid) {
			ac.is_export = true
		} else if (ev.kind == ExactValue_Bool) {
			ac.is_export = ev.value_bool
		} else {
			error(value, "Expected either a boolean or no parameter for 'export'")
			return false
		}
		if (ac.thread_local_model != "") {
			error(elem, "An exported variable cannot be thread local")
		}
		return true
	} else if (name == "linkage") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String) {
			error(value, "Expected either a string 'linkage'")
			return false
		}
		linkage := ev.value_string
		if (linkage == "internal" ||
			   linkage == "strong" ||
			   linkage == "weak" ||
			   linkage == "link_once") {
			ac.linkage = linkage
		} else {
			begin_error_block()
			defer end_error_block()
			error(elem, "Invalid linkage '%s'. Valid kinds:", linkage)
			error_line("\tinternal\n")
			error_line("\tstrong\n")
			error_line("\tweak\n")
			error_line("\tlink_once\n")
		}
		return true
	} else if (name == "link_name") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.link_name = ev.value_string
			if (!is_foreign_name_valid(ac.link_name)) {
				error(elem, "Invalid link name: %s", ac.link_name)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "link_prefix") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.link_prefix = ev.value_string
			if (len(ac.link_prefix) != 0 && !is_foreign_name_valid(ac.link_prefix)) {
				error(elem, "Invalid link prefix: %s", ac.link_prefix)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "link_suffix") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.link_suffix = ev.value_string
			if (len(ac.link_suffix) != 0 && !is_foreign_name_valid(ac.link_suffix)) {
				error(elem, "Invalid link suffix: %s", ac.link_suffix)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "link_section") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.link_section = ev.value_string
			if (!is_foreign_name_valid(ac.link_section)) {
				error(elem, "Invalid link section: %s", ac.link_section)
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	}
	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(const_decl_attribute)
const_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if (name == ATTRIBUTE_USER_TAG_NAME) {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String) {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "private") {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if (name == "static" ||
		   name == "thread_local" ||
		   name == "require" ||
		   name == "linkage" ||
		   name == "link_name" ||
		   name == "link_prefix" ||
		   name == "link_suffix" ||
		   name == "rodata" ||
		   false) {
		error(
			elem,
			"@(%s) is not supported for compile time constant value declarations",
			name,
		)
		return true
	}
	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(type_decl_attribute)
type_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if (name == ATTRIBUTE_USER_TAG_NAME) {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String) {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "private") {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if (name == "objc_class") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String || ev.value_string == "") {
			error(elem, "Expected a non-empty string value for '%s'", name)
		} else {
			ac.objc_class = ev.value_string
		}
		return true
	} else if (name == "objc_implement") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_Bool) {
			ac.objc_is_implementation = ev.value_bool
		} else if (ev.kind == ExactValue_Invalid) {
			ac.objc_is_implementation = true
		} else {
			error(elem, "Expected a boolean value, or no value, for '%s'", name)
		}
		return true
	} else if (name == "objc_superclass") {
		objc_superclass := check_type(c, value)

		if (objc_superclass != nil) {
			ac.objc_superclass = objc_superclass
		} else {
			error(value, "'%s' expected a named type", name)
		}
		return true
	} else if (name == "objc_ivar") {
		objc_ivar := check_type(c, value)

		if (objc_ivar != nil && objc_ivar.kind == Type_Named) {
			ac.objc_ivar = objc_ivar
		} else {
			error(value, "'%s' expected a named type", name)
		}
		return true
	} else if (name == "objc_context_provider") {
		o: Operand
		check_expr(c, &o, value)
		e := entity_of_node(o.expr)

		if (e != nil) {
			if (ac.objc_context_provider != nil) {
				error(elem, "Previous usage of a 'objc_context_provider' attribute")
			}
			if (e.kind != Entity_Procedure) {
				error(elem, "'objc_context_provider' must refer to a procedure")
			} else {
				ac.objc_context_provider = e
			}

			return true
		}
	} else if (name == "raddbg_type_view") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_Invalid) {
			ac.raddbg_type_view = true
		} else if (ev.kind == ExactValue_String) {
			ac.raddbg_type_view = true
			ac.raddbg_type_view_string = ev.value_string

			if (len(ev.value_string) == 0) {
				error(elem, "Expected a non-empty string for '%s'", name)
			}
		} else {
			error(elem, "Expected a string or no value for '%s'", name)
		}
		return true
	} else if (name == "deprecated") {
		ev := check_decl_attribute_value(c, value)

		if (ev.kind == ExactValue_String) {
			msg := ev.value_string
			if (len(msg) == 0) {
				error(elem, "Deprecation message cannot be an empty string")
			} else {
				ac.deprecated_message = msg
			}
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	}
	return false
}

// gb_internal DECL_ATTRIBUTE_PROC(asm_decl_attribute)
asm_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if (name == ATTRIBUTE_USER_TAG_NAME) {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind != ExactValue_String) {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "private") {
		// NOTE(bill): Handled elsewhere `check_collect_value_decl`
		return true
	} else if (name == "require_target_feature") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.require_target_feature = ev.value_string
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if (name == "enable_target_feature") {
		ev := check_decl_attribute_value(c, value)
		if (ev.kind == ExactValue_String) {
			ac.enable_target_feature = ev.value_string
		} else {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	}
	return false
}

// gb_internal void check_decl_attributes(CheckerContext *c, Array<Ast *> const &attributes, DeclAttributeProc *proc, AttributeContext *ac)
check_decl_attributes :: proc(
	c: ^CheckerContext,
	attributes: [dynamic]^Ast,
	proc_: ^DeclAttributeProc,
	ac: ^AttributeContext,
) {
	if len(attributes) == 0 do return

	original_link_prefix: string
	original_link_suffix: string
	if ac != nil {
		original_link_prefix = ac.link_prefix
		original_link_suffix = ac.link_suffix
	}

	set: StringSet
	defer string_set_destroy(&set)

	is_runtime := false
	if c.scope != nil &&
	   c.scope.file != nil &&
	   (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) != 0 &&
	   c.scope.file.pkg != nil &&
	   c.scope.file.pkg.kind == Package_Runtime {
		is_runtime = true
	} else if c.scope != nil &&
	   c.scope.parent != nil &&
	   (sync.atomic_load(&c.scope.flags) & ScopeFlag_Proc) != 0 &&
	   (sync.atomic_load(&c.scope.parent.flags) & ScopeFlag_File) != 0 &&
	   c.scope.parent.file.pkg != nil &&
	   c.scope.parent.file.pkg.kind == Package_Runtime {
		is_runtime = true
	}

	for i := 0; i < len(attributes); i += 1 {
		attr := attributes[i]
		if attr.kind != Ast_Attribute do continue
		for j := 0; j < len(attr.Attribute.elems); j += 1 {
			elem := attr.Attribute.elems[j]
			name: string
			value: ^Ast
			#partial switch elem.kind {
			case Ast_Ident:
				i := &elem.Ident
				name = i.token.string
			case Ast_Implicit:
				i := &elem.Implicit
				name = i.string
			case Ast_FieldValue:
				fv := &elem.FieldValue
				if fv.field.kind == Ast_Ident {
					name = fv.field.Ident.token.string
				} else if fv.field.kind == Ast_Implicit {
					name = fv.field.Implicit.string
				} else {
					panic("Unknown Field Value name")
				}
				value = fv.value
			case:
				error(elem, "Invalid attribute element")
				continue
			}

			if string_set_update(&set, name) {
				error(elem, "Previous declaration of '%s'", name)
				continue
			}
			if name == "builtin" && is_runtime do continue

			if !proc_^(c, elem, name, value, ac) {
				if !build_context.ignore_unknown_attributes &&
				   !string_set_exists(&build_context.custom_attributes, name) {
					begin_error_block()
					defer end_error_block()
					error(elem, "Unknown attribute element name '%s'", name)
					error_line(
						"\tDid you forget to use the build flag '-ignore-unknown-attributes' or '-custom-attribute:%s'?\n",
						name,
					)
				}
			}
		}
	}

	if ac != nil {
		if raw_data(ac.link_prefix) == raw_data(original_link_prefix) {
			if len(ac.link_name) > 0 {
				ac.link_prefix = ""
			}
		}
		if raw_data(ac.link_suffix) == raw_data(original_link_suffix) {
			if len(ac.link_name) > 0 {
				ac.link_suffix = ""
			}
		}
	}
}

// gb_internal isize get_total_value_count(Slice<Ast *> const &values)
get_total_value_count :: proc(values: []^Ast) -> int {
	count := 0
	for value in values {
		t := type_of_expr(value)
		if t == nil {
			count += 1
			continue
		}
		t = core_type(t)
		if t.kind == Type_Tuple {
			count += len(t.Tuple.variables)
		} else {
			count += 1
		}
	}
	return count
}

// gb_internal bool check_arity_match(CheckerContext *c, AstValueDecl *vd, bool is_global)
check_arity_match :: proc(
	c: ^CheckerContext,
	vd: ^AstValueDecl,
	is_global: bool = false,
) -> bool {
	lhs := len(vd.names)
	rhs := 0
	if is_global {
		// NOTE(bill): Disallow global variables to be multi-valued for a few reasons
		rhs = len(vd.values)
	} else {
		rhs = get_total_value_count(vd.values[:])
	}

	if rhs == 0 {
		if vd.type == nil {
			error(vd.names[0], "Missing type or initial expression")
			return false
		}
	} else if lhs < rhs {
		if lhs < len(vd.values) {
			n := vd.values[lhs]
			str := expr_to_string(n)
			error(n, "Extra initial expression '%s'", strings.to_string(str))
			gb_string_free(str)
		} else {
			error(vd.names[0], "Extra initial expression")
		}
		return false
	} else if lhs > rhs {
		if !is_global && rhs != 1 {
			n := vd.names[rhs]
			str := expr_to_string(n)
			error(n, "Missing expression for '%s'", strings.to_string(str))
			gb_string_free(str)
			return false
		} else if is_global {
			begin_error_block()
			defer end_error_block()
			n := vd.values[rhs - 1]
			error(
				n,
				"Expected %d expressions on the right hand side, got %d",
				lhs,
				rhs,
			)
			error_line(
				"Note: Global declarations do not allow for multi-valued expressions",
			)
			return false
		}
	}
	return true
}

// gb_internal void check_collect_entities_from_when_stmt(CheckerContext *c, AstWhenStmt *ws)
check_collect_entities_from_when_stmt :: proc(
	c: ^CheckerContext,
	ws: ^AstWhenStmt,
) {
	operand := Operand {
		mode = Addressing_Invalid,
	}
	if !ws.is_cond_determined {
		check_expr(c, &operand, ws.cond)
		if operand.mode != Addressing_Invalid && !is_type_boolean(operand.type) {
			error(ws.cond, "Non-boolean condition in 'when' statement")
		}
		if operand.mode != Addressing_Constant {
			error(ws.cond, "Non-constant condition in 'when' statement")
		}
		ws.is_cond_determined = true
		ws.determined_cond =
			operand.value.kind == ExactValue_Bool && operand.value.value_bool
		if build_context.export_semantics_format != SemanticsFormat_Invalid {
			per_thread_array_add(
				&c.info.semantic_when_queue,
				SemanticWhen{ws, ws.determined_cond},
			)
		}
	}
	if ws.body == nil || ws.body.kind != Ast_BlockStmt {
		error(ws.cond, "Invalid body for 'when' statement")
	} else {
		if ws.determined_cond {
			check_collect_entities(c, ws.body.BlockStmt.stmts)
		} else if ws.else_stmt != nil {
			#partial switch ws.else_stmt.kind {
			case Ast_BlockStmt:
				check_collect_entities(c, ws.else_stmt.BlockStmt.stmts)
			case Ast_WhenStmt:
				check_collect_entities_from_when_stmt(c, &ws.else_stmt.WhenStmt)
			case:
				error(ws.else_stmt, "Invalid 'else' statement in 'when' statement")
			}
		}
	}
}

// gb_internal void check_builtin_attributes(CheckerContext *ctx, Entity *e, Array<Ast *> *attributes)
check_builtin_attributes :: proc(
	ctx: ^CheckerContext,
	e: ^Entity,
	attributes: ^[dynamic]^Ast,
) {
	#partial switch e.kind {
	case Entity_ProcGroup, Entity_Procedure, Entity_TypeName, Entity_Constant:
	// Okay
	case:
		return
	}
	if !((sync.atomic_load(&ctx.scope.flags) & ScopeFlag_File) != 0 &&
		   ctx.scope.file.pkg.kind == Package_Runtime) {
		return
	}
	for j := 0; j < len(attributes^); j += 1 {
		attr := attributes^[j]
		if attr.kind != Ast_Attribute do continue
		for k := 0; k < len(attr.Attribute.elems); k += 1 {
			elem := attr.Attribute.elems[k]
			name: string
			value: ^Ast
			#partial switch elem.kind {
			case Ast_Ident:
				i := &elem.Ident
				name = i.token.string
			case Ast_FieldValue:
				fv := &elem.FieldValue
				assert(fv.field.kind == Ast_Ident)
				name = fv.field.Ident.token.string
				value = fv.value
			case:
				continue
			}
			if name == "builtin" {
				mutex_lock(&ctx.info.builtin_mutex)
				add_entity(ctx, builtin_pkg.scope, nil, e)
				interned := entity_interned_name(e)
				hash := sync.atomic_load(&e.interned_name_hash)
				found := scope_lookup(builtin_pkg.scope, interned, hash)
				assert(found != nil)
				if value != nil {
					error(value, "'builtin' cannot have a field value")
				}
				// Remove the builtin tag
				// attr->Attribute.elems[k] = attr->Attribute.elems[attr->Attribute.elems.count-1];
				// attr->Attribute.elems.count -= 1;
				// k--;

				mutex_unlock(&ctx.info.builtin_mutex)
			}
		}
	}
	for i := 0; i < len(attributes^); i += 1 {
		attr := attributes^[i]
		if attr.kind != Ast_Attribute do continue
		if len(attr.Attribute.elems) == 0 {
			attributes^[i] = attributes^[len(attributes^) - 1]
			resize(attributes, len(attributes^) - 1)
			i -= 1
		}
	}
}

// gb_internal void check_collect_value_decl(CheckerContext *c, Ast *decl)
check_collect_value_decl :: proc(c: ^CheckerContext, decl: ^Ast) {
	if (decl.state_flags & StateFlag_BeenHandled) != 0 {return}
	decl.state_flags |= StateFlag_BeenHandled

	vd := &decl.ValueDecl
	fmt.assertf(
		decl.kind == Ast_ValueDecl,
		"expected '%s' got '%s'",
		ast_strings[Ast_ValueDecl],
		ast_strings[decl.kind],
	)

	entity_visibility_kind := c.foreign_context.visibility_kind
	is_test := false
	is_init := false
	is_fini := false
	is_priv := false

	for i in 0 ..< len(vd.attributes) {
		attr := vd.attributes[i]
		if attr.kind != Ast_Attribute {continue}
		// 'private' stays in the attributes for `-export-semantics`. The attribute procedures skip it.
		for elem in attr.Attribute.elems {
			name: string
			value: ^Ast
			#partial switch elem.kind {
			case Ast_Ident:
				i := &elem.Ident
				name = i.token.string
			case Ast_FieldValue:
				fv := &elem.FieldValue
				assert(fv.field.kind == Ast_Ident)
				name = fv.field.Ident.token.string
				value = fv.value
			case:
				continue
			}

			if name == "private" {
				kind := EntityVisiblity_PrivateToPackage
				success := false
				if value != nil {
					if value.kind == Ast_BasicLit &&
					   value.BasicLit.token.kind == Token_String {
						v: string
						if AstTypeAndValue_value(&value.tav).kind == ExactValue_String {
							v = AstTypeAndValue_value(&value.tav).value_string
						}
						if v == "file" {
							kind = EntityVisiblity_PrivateToFile
							success = true
						} else if v == "package" {
							kind = EntityVisiblity_PrivateToPackage
							success = true
						}
					}
				} else {
					success = true
				}
				if !success {
					error(
						value,
						"'%s' expects no parameter, or a string literal containing \"file\" or \"package\"",
						name,
					)
				} else {
					is_priv = true
				}

				if entity_visibility_kind >= kind {
					error(elem, "Previous declaration of '%s'", name)
				} else {
					entity_visibility_kind = kind
				}
			} else if name == "test" {
				is_test = true
			} else if name == "init" {
				is_init = true
			} else if name == "fini" {
				is_fini = true
			}
		}
	}

	if is_priv && is_test {
		error(decl, "Attribute 'private' is not allowed on a test case")
		return
	}

	if entity_visibility_kind == EntityVisiblity_Public &&
	   (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) != 0 &&
	   c.scope.file != nil {
		if (c.scope.file.flags & AstFile_IsPrivateFile) != 0 {
			entity_visibility_kind = EntityVisiblity_PrivateToFile
		} else if (c.scope.file.flags & AstFile_IsPrivatePkg) != 0 {
			entity_visibility_kind = EntityVisiblity_PrivateToPackage
		}
	}

	if entity_visibility_kind != EntityVisiblity_Public &&
	   (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) == 0 {
		error(
			decl,
			"Attribute 'private' is not allowed on a non file scope entity",
		)
	}

	if vd.is_mutable {
		if (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) == 0 {
			// NOTE(bill): local scope -> handle later and in order
			return
		}

		for i in 0 ..< len(vd.names) {
			name := vd.names[i]
			value: ^Ast
			if i < len(vd.values) {
				value = vd.values[i]
			}
			if name.kind != Ast_Ident {
				error(
					name,
					"A declaration's name must be an identifier, got %s",
					ast_strings[name.kind],
				)
				continue
			}
			e := alloc_entity_variable(c.scope, name.Ident.token, nil)
			sync.atomic_store(&e.identifier, name)
			e.file = c.file
			e.Variable.is_global = true

			if entity_visibility_kind != EntityVisiblity_Public {
				sync.atomic_or(&e.flags, EntityFlag_NotExported)
			}

			if vd.is_using {
				vd.is_using = false // NOTE(bill): This error will be only caught once
				error(name, "'using' is not allowed at the file scope")
			}

			fl := c.foreign_context.curr_library
			if fl != nil {
				assert(fl.kind == Ast_Ident)
				e.Variable.is_foreign = true
				e.Variable.foreign_library_ident = fl

				e.Variable.link_prefix = c.foreign_context.link_prefix
				e.Variable.link_suffix = c.foreign_context.link_suffix
			}

			init_expr := value
			d := make_decl_info(c.scope, c.decl)
			d.decl_node = decl
			d.comment = vd.comment
			d.docs = vd.docs
			sync.atomic_store(&d.entity, e)
			d.type_expr = vd.type
			d.init_expr = init_expr
			d.attributes = vd.attributes

			is_exported := entity_visibility_kind != EntityVisiblity_PrivateToFile
			add_entity_and_decl_info(c, name, e, d, is_exported)
		}

		check_arity_match(c, vd, true)
	} else {
		for i in 0 ..< len(vd.names) {
			name := vd.names[i]
			if name.kind != Ast_Ident {
				error(
					name,
					"A declaration's name must be an identifier, got %s",
					ast_strings[name.kind],
				)
				continue
			}

			init := unparen_expr(vd.values[i])
			if init == nil {
				error(name, "Expected a value for this constant value declaration")
				continue
			}

			token := name.Ident.token

			fl := c.foreign_context.curr_library
			e: ^Entity
			d := make_decl_info(c.scope, c.decl)

			d.decl_node = decl
			d.comment = vd.comment
			d.docs = vd.docs
			d.attributes = vd.attributes
			d.type_expr = vd.type
			d.init_expr = init

			if is_ast_type(init) {
				e = alloc_entity_type_name(d.scope, token, nil)
			} else if init.kind == Ast_ProcLit {
				if (sync.atomic_load(&c.scope.flags) & ScopeFlag_Type) != 0 {
					error(name, "Procedure declarations are not allowed within a struct")
					continue
				}
				pl := &init.ProcLit
				fmt.assertf(
					init.kind == Ast_ProcLit,
					"expected '%s' got '%s'",
					ast_strings[Ast_ProcLit],
					ast_strings[init.kind],
				)
				e = alloc_entity_procedure(d.scope, token, nil, pl.tags)
				d.foreign_require_results = c.foreign_context.require_results
				if fl != nil {
					assert(fl.kind == Ast_Ident)
					e.Procedure.foreign_library_ident = fl
					e.Procedure.is_foreign = true

					assert(pl.type.kind == Ast_ProcType)
					cc := pl.type.ProcType.calling_convention
					if cc == ProcCC_ForeignBlockDefault {
						cc = ProcCC_CDecl
						if c.foreign_context.default_cc > ProcCC_Invalid {
							cc = c.foreign_context.default_cc
						} else if is_arch_wasm() {
							begin_error_block()
							defer end_error_block()
							error(
								init,
								"For wasm related targets, it is required that you either define the" +
								" @(default_calling_convention=<string>) on the foreign block or" +
								" explicitly assign it on the procedure signature",
							)
							error_line(
								"\tSuggestion: when dealing with normal Odin code (e.g. js_wasm32), use \"contextless\"; when dealing with Emscripten like code, use \"c\"\n",
							)
						}
					}
					e.Procedure.link_prefix = c.foreign_context.link_prefix
					e.Procedure.link_suffix = c.foreign_context.link_suffix

					assert(cc != ProcCC_Invalid)
					pl.type.ProcType.calling_convention = cc
				}
				init_decl_info_proc(d, init)
				d.init_expr = init

				if is_test &&
				   (sync.atomic_load(&c.scope.flags) &
						   (ScopeFlag_File | ScopeFlag_Pkg)) !=
					   0 {
					sync.atomic_or(&e.flags, EntityFlag_Test)
				}
				if is_init && is_fini {
					error(
						name,
						"A procedure cannot be both declared as @(init) and @(fini)",
					)
				} else if is_init {
					sync.atomic_or(&e.flags, EntityFlag_Init)
				} else if is_fini {
					sync.atomic_or(&e.flags, EntityFlag_Fini)
				}
			} else if init.kind == Ast_ProcGroup {
				pg := &init.ProcGroup
				fmt.assertf(
					init.kind == Ast_ProcGroup,
					"expected '%s' got '%s'",
					ast_strings[Ast_ProcGroup],
					ast_strings[init.kind],
				)
				e = alloc_entity_proc_group(d.scope, token, nil)
				if fl != nil {
					error(
						name,
						"Procedure groups are not allowed within a foreign block",
					)
				}
			} else if init.kind == Ast_AsmGroup {
				ag := &init.AsmGroup
				fmt.assertf(
					init.kind == Ast_AsmGroup,
					"expected '%s' got '%s'",
					ast_strings[Ast_AsmGroup],
					ast_strings[init.kind],
				)
				e = alloc_entity_proc_group(d.scope, token, nil)
				e.ProcGroup.is_asm_group = true
				if fl != nil {
					error(
						name,
						"Asm template groups are not allowed within a foreign block",
					)
				}
			} else if init.kind == Ast_AsmTemplate {
				if (sync.atomic_load(&c.scope.flags) & ScopeFlag_Type) != 0 {
					error(name, "Asm templates are not allowed within a struct")
					continue
				}
				at := &init.AsmTemplate
				fmt.assertf(
					init.kind == Ast_AsmTemplate,
					"expected '%s' got '%s'",
					ast_strings[Ast_AsmTemplate],
					ast_strings[init.kind],
				)
				e = alloc_entity_asm_template(d.scope, token, nil, init)
				if fl != nil {
					error(name, "Asm templates are not allowed within a foreign block")
				}
				d.init_expr = init
			} else {
				e = alloc_entity_constant(d.scope, token, nil, empty_exact_value)
			}
			sync.atomic_store(&e.identifier, name)

			if entity_visibility_kind != EntityVisiblity_Public {
				sync.atomic_or(&e.flags, EntityFlag_NotExported)
			}
			add_entity_flags_from_file(c, e, c.scope)

			if vd.is_using {
				if e.kind == Entity_TypeName && init.kind == Ast_EnumType {
					d.is_using = true
				} else {
					error(
						name,
						"'using' is not allowed on this constant value declaration",
					)
				}
			}

			if e.kind != Entity_Procedure {
				if fl != nil {
					begin_error_block()
					defer end_error_block()

					kind := init.kind
					error(
						name,
						"Only procedures and variables are allowed to be in a foreign block, got %s",
						ast_strings[kind],
					)
					if kind == Ast_ProcType {
						error_line("\tDid you forget to append '---' to the procedure?\n")
					}
				}
			}

			if c.trial_entities == nil {
				check_builtin_attributes(c, e, &d.attributes)
			}

			is_exported := entity_visibility_kind != EntityVisiblity_PrivateToFile
			add_entity_and_decl_info(c, name, e, d, is_exported)

			if e.kind == Entity_Constant &&
			   init.kind == Ast_Ident &&
			   c.trial_entities == nil &&
			   (sync.atomic_load(&c.scope.flags) & ScopeFlag_File) != 0 &&
			   !is_blank_ident(token) {
				f := c.scope.file
				if f.type_alias_candidates.allocator.procedure == nil {
					f.type_alias_candidates = make(
						[dynamic]^Entity,
						0,
						8,
						heap_allocator(),
					)
				}
				append(&f.type_alias_candidates, e)
			}
		}

		check_arity_match(c, vd, true)
	}
}

// gb_internal bool is_foreign_block_collected_with_its_file(Ast *decl)
is_foreign_block_collected_with_its_file :: proc(decl: ^Ast) -> bool {
	fb := &decl.ForeignBlockDecl
	fmt.assertf(
		decl.kind == Ast_ForeignBlockDecl,
		"expected '%s' got '%s'",
		ast_strings[Ast_ForeignBlockDecl],
		ast_strings[decl.kind],
	)
	if fb.body == nil || fb.body.kind != Ast_BlockStmt {
		return false
	}
	for stmt in fb.body.BlockStmt.stmts {
		if stmt.kind != Ast_ValueDecl {
			return false
		}
	}
	for attr in fb.attributes {
		if attr.kind != Ast_Attribute {
			continue
		}
		for elem in attr.Attribute.elems {
			if elem.kind == Ast_FieldValue &&
			   elem.FieldValue.value != nil &&
			   elem.FieldValue.value.kind != Ast_BasicLit {
				return false
			}
		}
	}
	return true
}

// gb_internal void check_add_foreign_block_decl(CheckerContext *ctx, Ast *decl)
check_add_foreign_block_decl :: proc(ctx: ^CheckerContext, decl: ^Ast) {
	fb := &decl.ForeignBlockDecl
	fmt.assertf(
		decl.kind == Ast_ForeignBlockDecl,
		"expected '%s' got '%s'",
		ast_strings[Ast_ForeignBlockDecl],
		ast_strings[decl.kind],
	)
	foreign_library := fb.foreign_library

	c := ctx^
	if foreign_library.kind == Ast_Ident {
		c.foreign_context.curr_library = foreign_library
	} else {
		error(
			foreign_library,
			"Foreign block name must be an identifier or 'export'",
		)
		c.foreign_context.curr_library = nil
	}

	foreign_block_decl_attribute_ := DeclAttributeProc(
		foreign_block_decl_attribute,
	)
	check_decl_attributes(&c, fb.attributes, &foreign_block_decl_attribute_, nil)

	block := &fb.body.BlockStmt
	fmt.assertf(
		fb.body.kind == Ast_BlockStmt,
		"expected '%s' got '%s'",
		ast_strings[Ast_BlockStmt],
		ast_strings[fb.body.kind],
	)
	check_collect_entities(&c, block.stmts)
}

// gb_internal bool correct_single_type_alias(CheckerContext *c, Entity *e)
correct_single_type_alias :: proc(c: ^CheckerContext, e: ^Entity) -> bool {
	if e.kind == Entity_Constant {
		d := e.decl_info
		if d != nil && d.init_expr != nil {
			init := d.init_expr
			// NOTE: in the scope of its own file, as a package's files may bind a name differently
			prev_scope := c.scope
			c.scope = d.scope
			alias_of := check_entity_from_ident_or_selector(c, init, true)
			c.scope = prev_scope
			if alias_of != nil && alias_of.kind == Entity_TypeName {
				e.kind = Entity_TypeName
				return true
			}
		}
	}
	return false
}

// gb_internal void correct_type_aliases_in_package(CheckerContext *c, AstPackage *pkg)
correct_type_aliases_in_package :: proc(c: ^CheckerContext, pkg: ^AstPackage) {
	// NOTE(bill, 2022-02-04): This is used to solve the problem caused by type aliases
	// of type aliases being "confused" as constants
	//
	//         A :: C
	//         B :: A
	//         C :: struct {b: ^B}
	//
	// See @TypeAliasingProblem for more information

	// NOTE(bill): Only a constant of an identifier can be corrected and a correction never changes what an identifier names
	// This means that those are gathered once and corrected until a pass corrects none
	//
	// Each file lists its global ones as they are collected, see `check_collect_value_decl`
	candidates := make([dynamic]^Entity, 0, 8, temporary_allocator())
	defer delete(candidates)
	for f in pkg.files {
		append(&candidates, ..f.type_alias_candidates[:])
		allocator := f.type_alias_candidates.allocator
		delete(f.type_alias_candidates)
		f.type_alias_candidates = nil
		f.type_alias_candidates.allocator = allocator
	}

	for corrected := true; corrected;  /**/{
		corrected = false
		for i := 0; i < len(candidates);  /**/{
			if correct_single_type_alias(c, candidates[i]) {
				unordered_remove(&candidates, i)
				corrected = true
			} else {
				i += 1
			}
		}
	}
}

// NOTE(bill): If file_scopes == nullptr, this will act like a local scope
// gb_internal void check_collect_entities(CheckerContext *c, Slice<Ast *> const &nodes)
check_collect_entities :: proc(c: ^CheckerContext, nodes: []^Ast) {
	curr_file: ^AstFile
	if sync.atomic_load(&c.scope.flags) & ScopeFlag_File != 0 {
		curr_file = c.scope.file
		assert(curr_file != nil)
	}
	for decl in nodes {
		if !is_ast_decl(decl) && !is_ast_when_stmt(decl) {
			// NOTE: global directives such as '#assert' are queued by `scan_global_decl_sources`
			continue
		}
		#partial switch decl.kind {
		case .Ast_BadDecl:
		case .Ast_WhenStmt:
		// Will be handled later
		case .Ast_ValueDecl:
			check_collect_value_decl(c, decl)
		case .Ast_ImportDecl:
			if curr_file == nil {
				error(decl, "import declarations are only allowed in the file scope")
				// NOTE(bill): _Should_ be caught by the parser
				continue
			}
			// Will be handled later
			append(&curr_file.delayed_decls_queues[AstDelayQueue_Import], decl)
		case .Ast_ForeignImportDecl:
			fl := &decl.ForeignImportDecl
			if sync.atomic_load(&c.scope.flags) & ScopeFlag_File == 0 {
				error(
					decl,
					"%s declarations are only allowed in the file scope",
					fl.token.string,
				)
				// NOTE(bill): _Should_ be caught by the parser
				continue
			}
			check_add_foreign_import_decl(c, decl)
		case .Ast_ForeignBlockDecl:
			// NOTE(bill): other global ones are resolved like global 'when's, see `resolve_global_decl_sources`
			if curr_file != nil && is_foreign_block_collected_with_its_file(decl) {
				check_add_foreign_block_decl(c, decl)
			}
		case:
			if sync.atomic_load(&c.scope.flags) & ScopeFlag_File != 0 {
				error(decl, "Only declarations are allowed at file scope")
			}
		}
	}
	// correct_type_aliases(c);

	// NOTE(bill): 'when' stmts need to be handled after the other as the condition may refer to something
	// declared after this stmt in source
	if curr_file == nil {
		// For 'foreign' block statements that are not in file scope.
		for decl in nodes {
			if decl.kind == .Ast_ForeignBlockDecl {
				check_add_foreign_block_decl(c, decl)
			}
		}
		for decl in nodes {
			if decl.kind == .Ast_WhenStmt {
				check_collect_entities_from_when_stmt(c, &decl.WhenStmt)
			}
		}
	}
}

// gb_internal CheckerContext *create_checker_context(Checker *c)
create_checker_context :: proc(c: ^Checker) -> ^CheckerContext {
	ctx := permanent_alloc_item(CheckerContext)
	init_checker_context(ctx, c)
	return ctx
}

// gb_internal void check_single_global_entity(Checker *c, Entity *e, DeclInfo *d, UntypedExprInfoMap *untyped)
check_single_global_entity :: proc(
	c: ^Checker,
	e: ^Entity,
	d: ^DeclInfo,
	untyped: ^UntypedExprInfoMap = nil,
) {
	assert(e != nil)
	if sync.atomic_load(&e.state) == .EntityState_Resolved {
		// NOTE: also an alias already overridden by what it aliases, which may have no `DeclInfo`
		return
	}
	assert(d != nil)
	if d.scope != e.scope {
		return
	}
	ctx := create_checker_context(c)
	assert(sync.atomic_load(&d.scope.flags) & ScopeFlag_File != 0)
	file := d.scope.file
	add_curr_ast_file(ctx, file)
	pkg := file.pkg
	assert(ctx.pkg != nil)
	assert(e.pkg != nil)
	ctx.decl = d
	ctx.scope = d.scope
	ctx.untyped = untyped
	if pkg.kind == .Package_Init {
		if e.kind != .Entity_Procedure && e.token.string == "main" {
			error(
				e.token,
				"'main' is reserved as the entry point procedure in the initial scope",
			)
			return
		}
	}
	check_entity_decl(ctx, e, d, nil)
}

// gb_internal bool is_string_an_identifier(String s)
is_string_an_identifier :: proc(s: string) -> bool {
	offset := 0
	if len(s) < 1 {
		return false
	}
	for offset < len(s) {
		ok := false
		r, size := utf8.decode_rune_in_string(s[offset:])
		if offset == 0 {
			ok = rune_is_letter(r)
		} else {
			ok = rune_is_letter(r) || rune_is_digit(r)
		}

		if !ok {
			return false
		}
		offset += size
	}

	return offset == len(s)
}

// gb_internal String path_to_entity_name(String name, String fullpath, bool strip_extension=true)
path_to_entity_name :: proc(
	name: string,
	fullpath: string,
	strip_extension: bool = true,
) -> string {
	if len(name) != 0 {return name}
	// NOTE(bill): use file name (without extension) as the identifier
	// If it is a valid identifier
	filename := fullpath
	slash := 0
	dot := 0
	for i := len(filename) - 1; i >= 0; i -= 1 {
		c := filename[i]
		if c == '/' || c == '\\' {break}
		slash = i
	}
	filename = filename[slash:]
	if strip_extension {
		dot = len(filename)
		for dot > 0 {
			dot -= 1
			c := filename[dot]
			if c == '.' {break}
		}
		if dot == 0 && (len(filename) == 0 || filename[0] != '.') {dot = -1}
		if dot > 0 {filename = filename[:dot]}
	}
	if is_string_an_identifier(filename) {return filename} else {return "_"}
}

// gb_internal void add_import_dependency_node(Checker *c, Ast *decl, PtrMap<AstPackage *, ImportGraphNode *> *M)
add_import_dependency_node :: proc(
	c: ^Checker,
	decl: ^Ast,
	M: ^PtrMap(^AstPackage, ^ImportGraphNode),
) {
	parent_pkg := Ast_file(decl).pkg
	#partial switch decl.kind {
	case .Ast_ImportDecl:
		id := &decl.ImportDecl
		path := id.fullpath
		if is_package_name_reserved(path) {return}
		found := string_map_get(&c.info.packages, path)
		if found == nil {
			token := ast_token(decl)
			error(token, "Unable to find package: %s", path)
			exit_with_errors()
		}
		child_pkg := found^
		assert(child_pkg.scope != nil)
		id.package_ = child_pkg
		found_node := map_get(M, child_pkg)
		assert(found_node != nil)
		child := found_node^
		found_node = map_get(M, parent_pkg)
		assert(found_node != nil)
		parent := found_node^
		import_graph_node_set_add(&parent.succ, child)
		import_graph_node_set_add(&child.pred, parent)
	case .Ast_WhenStmt:
		ws := &decl.WhenStmt
		if ws.body != nil {
			stmts := ws.body.BlockStmt.stmts
			for stmt in stmts {add_import_dependency_node(c, stmt, M)}
		}
		if ws.else_stmt != nil {
			#partial switch ws.else_stmt.kind {
			case .Ast_BlockStmt:
				stmts := ws.else_stmt.BlockStmt.stmts
				for stmt in stmts {add_import_dependency_node(c, stmt, M)}
			case .Ast_WhenStmt:
				add_import_dependency_node(c, ws.else_stmt, M)
			}
		}
	}
}

// gb_internal Array<ImportGraphNode *> generate_import_dependency_graph(Checker *c, gbAllocator allocator)
generate_import_dependency_graph :: proc(
	c: ^Checker,
	allocator: Allocator,
) -> [dynamic]^ImportGraphNode {
	M: PtrMap(^AstPackage, ^ImportGraphNode)
	map_init(&M, 2 * len(c.parser.packages))
	defer map_destroy(&M)
	for pkg in c.parser.packages {
		n := import_graph_node_create(allocator, pkg)
		map_set(&M, pkg, n)
	}
	// Calculate edges for graph M
	for p in c.parser.packages {
		for f in p.files {
			for decl in f.imports {
				add_import_dependency_node(c, decl, &M)
			}
		}
	}
	G := make([dynamic]^ImportGraphNode, 0, len(M.entries), allocator)
	i := 0
	for entry in M.entries {
		n := entry.value
		n.index = i
		i += 1
		n.dep_count = len(n.succ.entries)
		assert(n.dep_count >= 0)
		append(&G, n)
	}
	return G
}

// gb_internal Array<ImportPathItem> find_import_path(Checker *c, AstPackage *start, AstPackage *end, PtrSet<AstPackage *> *visited, gbAllocator allocator)
find_import_path :: proc(
	c: ^Checker,
	start: ^AstPackage,
	end: ^AstPackage,
	visited: ^PtrSet(^AstPackage),
	allocator: Allocator,
) -> [dynamic]ImportPathItem {
	empty_path: [dynamic]ImportPathItem
	if ptr_set_update(visited, start) {return empty_path}
	path := start.fullpath
	found := string_map_get(&c.info.packages, path)
	if found != nil {
		pkg := found^
		assert(pkg != nil)
		for f in pkg.files {
			for decl in f.imports {
				pkg: ^AstPackage
				if decl.kind == .Ast_ImportDecl {
					pkg = decl.ImportDecl.package_
				} else {continue}
				if pkg == nil || pkg.scope == nil {continue}
				// if (pkg->kind == Package_Runtime) {
				// 	// NOTE(bill): Allow cyclic imports within the runtime package for the time being
				// 	continue;
				// }
				item := ImportPathItem{pkg, decl}
				if pkg == end {
					path := make([dynamic]ImportPathItem, allocator)
					append(&path, item)
					return path
				}
				next_path := find_import_path(c, pkg, end, visited, allocator)
				if len(next_path) > 0 {
					append(&next_path, item)
					return next_path
				}
			}
		}
	}
	return empty_path
}

// gb_internal String get_invalid_import_name(String input)
get_invalid_import_name :: proc(input: string) -> string {
	input := input
	slash := 0
	for i := len(input) - 1; i >= 0; i -= 1 {
		if input[i] == '/' || input[i] == '\\' {break}
		slash = i
	}
	input = input[slash:]
	return input
}

// gb_internal DECL_ATTRIBUTE_PROC(import_decl_attribute)
import_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if name == ATTRIBUTE_USER_TAG_NAME {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != .ExactValue_String {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "require" {
		if value != nil {
			error(elem, "Expected no parameter for '%s'", name)
		}
		ac.require_declaration = true
		return true
	}
	return false
}

// gb_internal void check_add_import_decl(CheckerContext *ctx, Ast *decl)
check_add_import_decl :: proc(ctx: ^CheckerContext, decl: ^Ast) {
	if decl.state_flags & StateFlag_BeenHandled != 0 {return}
	decl.state_flags |= StateFlag_BeenHandled
	assert(decl.kind == Ast_ImportDecl)
	id := &decl.ImportDecl
	token := id.relpath
	parent_scope := ctx.scope
	assert(sync.atomic_load(&parent_scope.flags) & ScopeFlag_File != 0)
	pkgs := &ctx.checker.info.packages
	scope: ^Scope
	force_use := false
	if id.fullpath == "builtin" {
		scope = builtin_pkg.scope
		force_use = true
	} else if id.fullpath == "intrinsics" {
		scope = intrinsics_pkg.scope
		force_use = true
	} else {
		found := string_map_get(pkgs, id.fullpath)
		if found == nil {
			for entry in pkgs.entries {
				pkg := entry.value
				host.eprintf("%s\n", pkg.fullpath)
			}
			host.eprintf("%s\n", token_pos_to_string(token.pos))
			fmt.panicf("Unable to find scope for package: %s", id.fullpath)
		} else {
			pkg := found^
			scope = pkg.scope
		}
	}
	assert(sync.atomic_load(&scope.flags) & ScopeFlag_Pkg != 0)
	name_path := id.spelled_path if len(id.spelled_path) > 0 else id.fullpath
	last := path_last_element_spelled(name_path)
	if last == "." || last == ".." {
		name_path = path_to_full_path(permanent_allocator(), name_path)
	}
	import_name := path_to_entity_name(id.import_name.string, name_path, false)
	if is_blank_ident(import_name) {force_use = true}
	ac: AttributeContext
	import_decl_attribute_ := DeclAttributeProc(import_decl_attribute)
	check_decl_attributes(ctx, id.attributes, &import_decl_attribute_, &ac)
	if ac.require_declaration {force_use = true}
	if is_blank_ident(import_name) && !is_blank_ident(id.import_name.string) {
		invalid_name := get_invalid_import_name(id.fullpath)
		begin_error_block()
		defer end_error_block()
		if len(id.import_name.string) > 0 {
			error(
				token,
				"Import name '%s' is not a valid identifier",
				id.import_name.string,
			)
		} else {
			error(
				id.token,
				"Import name '%s' is not a valid identifier",
				invalid_name,
			)
			error_line(
				"\tSuggestion: Rename the directory or explicitly set an import name like this 'import <new_name> %s'",
				id.relpath.string,
			)
		}
	} else {
		assert(id.import_name.pos.line != 0)
		id.import_name.string = import_name
		e := alloc_entity_import_name(
			parent_scope,
			id.import_name,
			t_invalid,
			id.fullpath,
			id.import_name.string,
			scope,
		)
		add_entity(ctx, parent_scope, nil, e)
		add_semantic_ident(ctx.info, id.import_name, e, true)
		add_semantic_attributes(ctx.info, e, &id.attributes)
		if force_use {add_entity_use(ctx, nil, e)}
	}
	sync.atomic_or(&scope.flags, ScopeFlag_HasBeenImported)}

// gb_internal DECL_ATTRIBUTE_PROC(foreign_import_decl_attribute)
foreign_import_decl_attribute :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool {
	if name == ATTRIBUTE_USER_TAG_NAME {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_String {
			error(elem, "Expected a string value for '%s'", name)
		}
		return true
	} else if name == "export" {
		ac.is_export = true
		return true
	} else if name == "force" || name == "require" {
		if value != nil {
			error(elem, "Expected no parameter for '%s'", name)
		} else if name == "force" {
			error(elem, "'force' was replaced with 'require'")
		}
		ac.require_declaration = true
		return true
	} else if name == "priority_index" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_Integer {
			error(elem, "Expected an integer value for '%s'", name)
		} else {
			ac.foreign_import_priority_index = exact_value_to_i64(ev)
		}
		return true
	} else if name == "extra_linker_flags" {
		ev := check_decl_attribute_value(c, value)
		if ev.kind != ExactValue_String {
			error(elem, "Expected a string value for '%s'", name)
		} else {
			ac.extra_linker_flags = ev.value_string
		}
		return true
	} else if name == "ignore_duplicates" {
		if value != nil {
			error(elem, "Expected no parameter for '%s'", name)
		}
		ac.ignore_duplicates = true
		return true
	}
	return false
}

// gb_internal void check_foreign_import_fullpaths(Checker *c)
check_foreign_import_fullpaths :: proc(c: ^Checker) {
	ctx: CheckerContext
	init_checker_context(&ctx, c)
	untyped: UntypedExprInfoMap
	defer map_destroy(&untyped)
	e: ^Entity
	for mpsc_dequeue(&c.info.foreign_imports_to_check_fullpaths, &e) {
		assert(e != nil)
		assert(e.kind == Entity_LibraryName)
		decl := e.LibraryName.decl
		assert(decl.kind == Ast_ForeignImportDecl)
		fl := &decl.ForeignImportDecl
		f := Ast_file(decl)
		reset_checker_context(&ctx, f, &untyped)
		assert(ctx.scope == e.scope)
		ac: AttributeContext
		foreign_import_decl_attribute_ := DeclAttributeProc(
			foreign_import_decl_attribute,
		)
		check_decl_attributes(
			&ctx,
			fl.attributes,
			&foreign_import_decl_attribute_,
			&ac,
		)
		if ac.require_declaration {
			mpsc_enqueue(&ctx.info.required_foreign_imports_through_force_queue, e)
			add_entity_use(&ctx, nil, e)
		}
		if ac.foreign_import_priority_index != 0 {
			e.LibraryName.priority_index = ac.foreign_import_priority_index
		}
		if ac.ignore_duplicates {
			e.LibraryName.ignore_duplicates = true
		}
		extra_linker_flags := checker_trim_whitespace(ac.extra_linker_flags)
		if len(extra_linker_flags) != 0 {
			e.LibraryName.extra_linker_flags = extra_linker_flags
		}
		if len(fl.fullpaths) == 0 {
			base_dir := dir_from_path(Ast_file(decl).fullpath)
			fullpaths := make(
				[dynamic]string,
				0,
				len(fl.filepaths),
				permanent_allocator(),
			)
			for fp_node in fl.filepaths {
				op: Operand
				check_expr(&ctx, &op, fp_node)
				file_str: string
				if op.mode != Addressing_Constant ||
				   !exact_value_to_path_string(op.value, &file_str) {
					s := expr_to_string(op.expr)
					error(
						fp_node,
						"Expected a constant string value, got '%s'",
						strings.to_string(s),
					)
					gb_string_free(s)
					continue
				}
				if !is_type_string(op.type) {
					s := type_to_string(op.type)
					error(
						fp_node,
						"Expected a constant string value, got value of type '%s'",
						strings.to_string(s),
					)
					gb_string_free(s)
					continue
				}
				fullpath := file_str
				if !is_arch_wasm() || strings.has_suffix(file_str, ".o") {
					foreign_path: string
					ok := determine_path_from_string(
						true,
						decl,
						base_dir,
						file_str,
						&foreign_path,
						/*use error not syntax_error*/
						true,
					)
					if ok {fullpath = foreign_path}
				}
				append(&fullpaths, fullpath)
			}
			fl.fullpaths = fullpaths[:]
		}
		for path in fl.fullpaths {
			ext := path_extension(path)
			if strings.equal_fold(ext, ".c") ||
			   strings.equal_fold(ext, ".cpp") ||
			   strings.equal_fold(ext, ".cxx") ||
			   strings.equal_fold(ext, ".h") ||
			   strings.equal_fold(ext, ".hpp") ||
			   strings.equal_fold(ext, ".hxx") ||
			   false {
				error(
					fl.token,
					"With 'foreign import', you cannot import a %s file/directory, you must precompile the library and link against that",
					ext,
				)
				break
			}
		}
		add_untyped_expressions(ctx.info, &untyped)
		e.LibraryName.paths = fl.fullpaths
	}
	e = nil
	for mpsc_dequeue(&c.info.foreign_decls_to_check, &e) {
		assert(e != nil)
		if e.kind != Entity_Procedure {continue}
		if !is_arch_wasm() {continue}
		foreign_library := e.Procedure.foreign_library
		assert(foreign_library != nil)
		name := e.Procedure.link_name
		module_name := "env"
		assert(foreign_library.kind == Entity_LibraryName)
		if len(foreign_library.LibraryName.paths) != 1 {
			error(
				foreign_library.token,
				"'foreign import' for '%s' architecture may only have one path, got %d",
				target_arch_names[build_context.metrics.arch],
				len(foreign_library.LibraryName.paths),
			)
		}
		if len(foreign_library.LibraryName.paths) >= 1 {
			module_name = foreign_library.LibraryName.paths[0]
		}
		if !strings.has_suffix(module_name, ".o") {
			name = strings.concatenate(
				{module_name, WASM_MODULE_NAME_SEPARATOR, name},
				permanent_allocator(),
			)
		}
		e.Procedure.link_name = name
		check_foreign_procedure(&ctx, e, e.decl_info)
	}
}

// gb_internal void check_add_foreign_import_decl(CheckerContext *ctx, Ast *decl)
check_add_foreign_import_decl :: proc(ctx: ^CheckerContext, decl: ^Ast) {
	if decl.state_flags & StateFlag_BeenHandled != 0 {return}
	decl.state_flags |= StateFlag_BeenHandled
	assert(decl.kind == Ast_ForeignImportDecl)
	fl := &decl.ForeignImportDecl
	parent_scope := ctx.scope
	assert(sync.atomic_load(&parent_scope.flags) & ScopeFlag_File != 0)
	library_name := fl.library_name.string
	if len(library_name) == 0 && len(fl.fullpaths) != 0 {
		fullpath := fl.fullpaths[0]
		library_name = path_to_entity_name(fl.library_name.string, fullpath)
	}
	if len(library_name) == 0 || is_blank_ident(library_name) {
		error(
			fl.token,
			"File name, '%s', cannot be as a library name as it is not a valid identifier",
			library_name,
		)
		return
	}
	assert(fl.library_name.pos.line != 0)
	fl.library_name.string = library_name

	// NOTE(bill): Only 'export' is needed to declare the entity; the attribute values are evaluated in
	// `check_foreign_import_fullpaths` as the globals they may name are not all collected yet
	is_export := false
	for attr in fl.attributes {
		if attr.kind != Ast_Attribute {continue}
		for elem in attr.Attribute.elems {
			name := elem.FieldValue.field if elem.kind == Ast_FieldValue else elem
			if name.kind == Ast_Ident && name.Ident.token.string == "export" {
				is_export = true
			}
		}
	}
	scope := parent_scope
	if is_export {
		scope = parent_scope.parent
	}
	e := alloc_entity_library_name(
		parent_scope,
		fl.library_name,
		t_invalid,
		fl.fullpaths,
		library_name,
	)
	e.LibraryName.decl = decl
	add_entity_flags_from_file(ctx, e, parent_scope)
	add_entity(ctx, scope, nil, e)
	add_semantic_ident(ctx.info, fl.library_name, e, true)
	add_semantic_attributes(ctx.info, e, &fl.attributes)
	mpsc_enqueue(&ctx.info.foreign_imports_to_check_fullpaths, e)
}

// gb_internal GB_COMPARE_PROC(sort_file_by_name)
sort_file_by_name :: proc(a: rawptr, b: rawptr) -> i32 {
	x := (cast(^^AstFile)a)^
	y := (cast(^^AstFile)b)^
	x_name := filename_from_path(x.fullpath)
	y_name := filename_from_path(y.fullpath)
	return string_compare(x_name, y_name)
}

// gb_internal WORKER_TASK_PROC(check_collect_entities_worker_proc)
check_collect_entities_worker_proc :: proc(data: rawptr) -> int {
	wd := &collect_entity_worker_data[current_thread_index()]
	c := wd.c
	ctx := &wd.ctx
	untyped := &wd.untyped
	f := cast(^AstFile)data
	reset_checker_context(ctx, f, untyped)

	global_error_context.hold = true
	check_collect_entities(ctx, f.decls)
	global_error_context.hold = false

	add_untyped_expressions(&c.info, ctx.untyped)
	return 0
}

// gb_internal WORKER_TASK_PROC(check_collect_package_entities_worker_proc)
check_collect_package_entities_worker_proc :: proc(data: rawptr) -> int {
	pkg := cast(^AstPackage)data
	c := collect_entity_worker_data[current_thread_index()].c
	if any_errors() {
		// NOTE(bill): nothing is checked once parsing reports an error, and its declarations may be malformed
		return 0
	}

	scope := create_scope_from_package(&c.builtin_ctx, pkg)
	pkg.decl_info = make_decl_info(scope, c.builtin_ctx.decl)
	gb_sort(
		raw_data(pkg.files),
		len(pkg.files),
		size_of(^AstFile),
		sort_file_by_name,
	)

	total_pkg_decl_count := 0
	for j in 0 ..< len(pkg.files) {
		f := pkg.files[j]
		f.index_in_pkg = i32(j)
		create_scope_from_file(nil, f)
		total_pkg_decl_count += f.total_file_decl_count
	}
	mpmc_init(&pkg.exported_entity_queue, total_pkg_decl_count)
	for f in pkg.files {
		thread_pool_add_task(check_collect_entities_worker_proc, f)
	}
	return 0
}

// gb_internal void check_export_entities_in_pkg(CheckerContext *ctx, AstPackage *pkg, UntypedExprInfoMap *untyped)
check_export_entities_in_pkg :: proc(
	ctx: ^CheckerContext,
	pkg: ^AstPackage,
	untyped: ^UntypedExprInfoMap,
) {
	if len(pkg.files) != 0 {
		item: AstPackageExportedEntity
		for mpmc_dequeue(&pkg.exported_entity_queue, &item) {
			f := item.entity.file
			if ctx.file != f {
				reset_checker_context(ctx, f, untyped)
			}
			add_entity(ctx, pkg.scope, item.identifier, item.entity)
			add_untyped_expressions(ctx.info, untyped)
		}
	}
}

// gb_internal WORKER_TASK_PROC(check_export_entities_worker_proc)
check_export_entities_worker_proc :: proc(data: rawptr) -> int {
	pkg := cast(^AstPackage)data
	wd := &collect_entity_worker_data[current_thread_index()]
	check_export_entities_in_pkg(&wd.ctx, pkg, &wd.untyped)
	return 0
}

// gb_internal void check_export_entities(Checker *c, TaskGroup *group)
check_export_entities :: proc(c: ^Checker, group: ^TaskGroup) {
	thread_count := thread_pool_thread_count(&global_thread_pool)

	// NOTE(bill): reuse `collect_entity_worker_data`

	for i in 0 ..< thread_count {
		wd := &collect_entity_worker_data[i]
		map_clear(&wd.untyped)
		init_checker_context(&wd.ctx, c)
	}

	for entry in c.info.packages.entries {
		pkg := entry.value
		thread_pool_add_task(group, check_export_entities_worker_proc, pkg)
	}
}

// gb_internal WORKER_TASK_PROC(check_add_imports_worker_proc)
check_add_imports_worker_proc :: proc(data: rawptr) -> int {
	f := cast(^AstFile)data
	wd := &collect_entity_worker_data[current_thread_index()]
	reset_checker_context(&wd.ctx, f, &wd.untyped)
	for decl in f.delayed_decls_queues[AstDelayQueue_Import] {
		check_add_import_decl(&wd.ctx, decl)
	}
	clear(&f.delayed_decls_queues[AstDelayQueue_Import])
	add_untyped_expressions(wd.ctx.info, &wd.untyped)
	return 0
}

// gb_internal WORKER_TASK_PROC(correct_type_aliases_worker_proc)
correct_type_aliases_worker_proc :: proc(data: rawptr) -> int {
	pkg := cast(^AstPackage)data
	wd := &collect_entity_worker_data[current_thread_index()]
	correct_type_aliases_in_package(&wd.ctx, pkg)
	return 0
}

// gb_internal void check_import_entities(Checker *c)
check_import_entities :: proc(c: ^Checker) {
	group: TaskGroup
	check_export_entities(c, &group)
	scans := start_global_decl_scans(c, &group)

	dep_graph := generate_import_dependency_graph(c, temporary_allocator())
	defer delete(dep_graph)

	// NOTE(bill): Priority queue
	pq: priority_queue.Priority_Queue(^ImportGraphNode)
	priority_queue.init_from_dynamic_array(
		&pq,
		dep_graph,
		proc(x, y: ^ImportGraphNode) -> bool {
			data := [?]^ImportGraphNode{x, y}
			return import_graph_node_cmp(&data[0], 0, 1) < 0
		},
		proc(data: []^ImportGraphNode, i, j: int) {
			import_graph_node_swap(raw_data(data), i, j)
		},
	)

	emitted: PtrSet(^AstPackage)
	defer ptr_set_destroy(&emitted)

	package_order := make(
		[dynamic]^ImportGraphNode,
		0,
		len(c.parser.packages),
		temporary_allocator(),
	)
	defer delete(package_order)

	for len(pq.queue) > 0 {
		n := priority_queue.pop(&pq)

		pkg := n.pkg

		if n.dep_count > 0 {
			visited: PtrSet(^AstPackage)
			defer ptr_set_destroy(&visited)

			path := find_import_path(c, pkg, pkg, &visited, temporary_allocator())
			defer delete(path)

			if len(path) > 1 {
				item := path[len(path) - 1]
				pkg_name := item.pkg.name
				error(item.decl, "Cyclic importation of '%s'", pkg_name)
				for i in 0 ..< len(path) {
					error(item.decl, "'%s' refers to", pkg_name)
					item = path[i]
					pkg_name = item.pkg.name
				}
				error(item.decl, "'%s'", pkg_name)
			}
		}

		for p in n.pred.entries {
			p.dep_count = max(p.dep_count - 1, 0)
			// A cyclic predecessor may have been popped already; core's fix requires a live index.
			if 0 <= p.index && p.index < len(pq.queue) {
				priority_queue.fix(&pq, p.index)
			}
		}

		if pkg == nil {
			continue
		}
		if ptr_set_update(&emitted, pkg) {
			continue
		}

		append(&package_order, n)
	}
	for pkg_index in 0 ..< len(package_order) {
		package_order[pkg_index].pkg.order = 1 + pkg_index
	}

	thread_pool_wait(&group)

	// NOTE(bill): every import first, as resolving a 'when' may check declarations in any package
	stage_start := global_import_stage_begin()
	for node in package_order {
		for f in node.pkg.files {
			thread_pool_add_task(&group, check_add_imports_worker_proc, f)
		}
	}
	thread_pool_wait(&group)
	global_import_stage_end(GlobalImportStage_Imports, stage_start)

	resolve_global_decl_sources(c, package_order, scans)
}

// gb_internal WORKER_TASK_PROC(check_file_directives_worker_proc)
check_file_directives_worker_proc :: proc(data: rawptr) -> int {
	f := cast(^AstFile)data
	wd := &collect_entity_worker_data[current_thread_index()]
	reset_checker_context(&wd.ctx, f, &wd.untyped)

	for expr in f.delayed_decls_queues[AstDelayQueue_Expr] {
		o: Operand
		check_expr(&wd.ctx, &o, expr)
	}
	clear(&f.delayed_decls_queues[AstDelayQueue_Expr])

	add_untyped_expressions(wd.ctx.info, &wd.untyped)
	return 0
}

// NOTE(bill): Any file scope directive call (`#assert`, `#panic`, etc) declares nothing (currently)
// All get checked once every global entity has been in parallel
// gb_internal void check_file_directives(Checker *c)
check_file_directives :: proc(c: ^Checker) {
	for entry in c.info.files.entries {
		f := entry.value
		if len(f.delayed_decls_queues[AstDelayQueue_Expr]) != 0 {
			thread_pool_add_task(check_file_directives_worker_proc, f)
		}
	}
	thread_pool_wait()
}

// gb_internal bool find_entity_path_tuple(Type *tuple, Entity *end, gbAllocator allocator, PtrSet<Entity *> *visited, Array<Entity *> *path_)
find_entity_path_tuple :: proc(
	tuple: ^Type,
	end: ^Entity,
	allocator: Allocator,
	visited: ^PtrSet(^Entity),
	path_: ^[dynamic]^Entity,
) -> bool {
	assert(path_ != nil)
	if tuple == nil {
		return false
	}
	assert(tuple.kind == Type_Tuple)
	for i in 0 ..< len(tuple.Tuple.variables) {
		var := tuple.Tuple.variables[i]
		var_decl := var.decl_info
		if var_decl == nil {
			continue
		}

		for dep in var_decl.deps.entries {
			if dep == end {
				path := make([dynamic]^Entity, allocator)
				append(&path, dep)
				path_^ = path
				return true
			}
			next_path := find_entity_path(dep, end, allocator, visited)
			if len(next_path) > 0 {
				append(&next_path, dep)
				path_^ = next_path
				return true
			}
		}
	}

	return false
}

// gb_internal Array<Entity *> find_entity_path(Entity *start, Entity *end, gbAllocator allocator, PtrSet<Entity *> *visited)
find_entity_path :: proc(
	start: ^Entity,
	end: ^Entity,
	allocator: Allocator,
	visited: ^PtrSet(^Entity) = nil,
) -> [dynamic]^Entity {
	visited := visited
	visited_: PtrSet(^Entity)
	made_visited := false
	if visited == nil {
		made_visited = true
		visited = &visited_
	}
	defer if made_visited {
		ptr_set_destroy(&visited_)
	}

	empty_path: [dynamic]^Entity

	if ptr_set_update(visited, start) {
		return empty_path
	}

	decl := start.decl_info
	if decl != nil {
		if start.kind == Entity_Procedure {
			t := base_type(start.type)
			assert(t.kind == Type_Proc)

			path: [dynamic]^Entity
			if find_entity_path_tuple(
				t.Proc.params,
				end,
				allocator,
				visited,
				&path,
			) {
				return path
			}
			if find_entity_path_tuple(
				t.Proc.results,
				end,
				allocator,
				visited,
				&path,
			) {
				return path
			}
		} else {
			for dep in decl.deps.entries {
				if dep == end {
					path := make([dynamic]^Entity, allocator)
					append(&path, dep)
					return path
				}
				next_path := find_entity_path(dep, end, allocator, visited)
				if len(next_path) > 0 {
					append(&next_path, dep)
					return next_path
				}
			}
		}
	}
	return empty_path
}

// gb_internal WORKER_TASK_PROC(calculate_global_init_order_worker)
calculate_global_init_order_worker :: proc(data: rawptr) -> int {
	order := cast(^GlobalInitOrderData)data
	info := order.info
	G := order.dep_graph[:]

	edge_count := 0
	for n in G {
		n.index = 0
	}
	for n in G {
		n.dep_count = len(n.succ.entries)
		edge_count += n.dep_count
		for m in n.succ.entries {
			m.index += 1
		}
	}
	preds := make([]^EntityGraphNode, edge_count, heap_allocator())
	defer delete(preds)
	pred_offset := 0
	for n in G {
		n.pred = preds[pred_offset:pred_offset + n.index]
		pred_offset += n.index
		n.index = 0
	}
	for n in G {
		for m in n.succ.entries {
			index := m.index
			m.index += 1
			m.pred[index] = n
		}
	}
	for n in G {
		n.index = 0
	}

	emitted: PtrSet(^DeclInfo)
	ptr_set_init(&emitted, len(G))
	defer ptr_set_destroy(&emitted)
	shim_alloc_assert(reserve(&info.variable_init_order, len(G)))

	emitted_count := 0

	// NOTE(bill, 2022-10-05): The order is by the dependencies left, then by the source.
	// So without a cycle the next is the first in the source of those with none left:
	// those with none to begin with are sorted once, and those which reach none later go into a heap rather than every node being in a priority queue
	ready := make([dynamic]^EntityGraphNode, 0, len(G), heap_allocator())
	defer delete(ready)
	for n in G {
		if n.dep_count == 0 {
			append(&ready, n)
		}
	}
	slice.stable_sort_by(ready[:], proc(x, y: ^EntityGraphNode) -> bool {
		return entity_source_order_cmp(x.entity, y.entity) < 0
	})

	later: priority_queue.Priority_Queue(^EntityGraphNode)
	priority_queue.init_from_dynamic_array(
		&later,
		make([dynamic]^EntityGraphNode, heap_allocator()),
		proc(x, y: ^EntityGraphNode) -> bool {
			data := [?]^EntityGraphNode{x, y}
			return entity_graph_node_source_order_cmp(&data[0], 0, 1) < 0
		},
		swap,
	)
	defer priority_queue.destroy(&later)
	next_ready := 0
	for {
		n: ^EntityGraphNode
		if next_ready < len(ready) &&
		   (len(later.queue) == 0 ||
				   entity_source_order_cmp(
					   ready[next_ready].entity,
					   later.queue[0].entity,
				   ) <
					   0) {
			n = ready[next_ready]
			next_ready += 1
		} else if len(later.queue) > 0 {
			n = priority_queue.pop(&later)
		} else {
			break
		}
		for p in n.pred {
			p.dep_count -= 1
			if p.dep_count == 0 {
				shim_alloc_assert(priority_queue.push(&later, p))
			}
		}
		emit(n, &emitted_count, &emitted, info)
	}

	if emitted_count < len(G) {
		rest := make(
			[dynamic]^EntityGraphNode,
			0,
			len(G) - emitted_count,
			heap_allocator(),
		)
		for n in G {
			if n.index >= 0 {
				n.index = len(rest)
				append(&rest, n)
			}
		}
		// NOTE(bill): Priority queue
		pq: priority_queue.Priority_Queue(^EntityGraphNode)
		priority_queue.init_from_dynamic_array(
			&pq,
			rest,
			proc(x, y: ^EntityGraphNode) -> bool {
				data := [?]^EntityGraphNode{x, y}
				return entity_graph_node_cmp(&data[0], 0, 1) < 0
			},
			swap,
		)
		defer priority_queue.destroy(&pq)

		for len(pq.queue) > 0 {
			n := priority_queue.pop(&pq)
			e := n.entity

			if n.dep_count > 0 {
				path := find_entity_path(e, e, temporary_allocator())
				defer delete(path)

				if len(path) > 0 {
					e := path[0]
					error(e.token, "Cyclic initialization of '%s'", e.token.string)
					for i := len(path) - 1; i >= 0; i -= 1 {
						error(e.token, "\t'%s' refers to", e.token.string)
						e = path[i]
					}
					error(e.token, "\t'%s'", e.token.string)
				}
			}

			for p in n.pred {
				p.dep_count -= 1
				p.dep_count = max(p.dep_count, 0)
				if 0 <= p.index && p.index < len(pq.queue) {
					priority_queue.fix(&pq, p.index)
				}
			}
			emit(n, &emitted_count, &emitted, info)
		}
	}

	if false {
		host.printf("Variable Initialization Order:\n")
		for i in 0 ..< len(info.variable_init_order) {
			d := info.variable_init_order[i]
			e := sync.atomic_load(&d.entity)
			host.printf("\t'%s' %d\n", e.token.string, u64(e.order_in_src))
		}
		host.printf("\n")
	}
	return 0

	swap :: proc(data: []^EntityGraphNode, i, j: int) {
		entity_graph_node_swap(raw_data(data), i, j)
	}

	emit :: proc(
		n: ^EntityGraphNode,
		emitted_count: ^int,
		emitted: ^PtrSet(^DeclInfo),
		info: ^CheckerInfo,
	) {
		n.index = -1
		emitted_count^ += 1

		e := n.entity
		d := decl_info_of_entity(e)
		if e.kind != Entity_Variable {
			return
		}
		// IMPORTANT NOTE(bill, 2019-08-29): Just add it regardless of the ordering
		// because it does not need any initialization other than zero
		// if (!decl_info_has_init(d)) {
		// 	return;
		// }
		if ptr_set_update(emitted, d) {
			return
		}

		append(&info.variable_init_order, d)
	}
}

// NOTE(bill): Appends to the current error where each polymorphic instantiation it is within was instantiated
// e.g.
//     main.odin(9:7) instantiated as 'add($T=bool)'
// gb_internal void error_out_instantiations(void)
error_out_instantiations :: proc() {
	max_shown := 8
	count := 0
	for r := global_error_context.instantiations.records; r != nil; r = r.prev {
		old_count := count
		count += 1
		if old_count < max_shown {
			error_out(
				"\t%s instantiated as '%s'\n",
				token_pos_to_string(ast_token(r.site).pos),
				r.named_type.Named.name,
			)
		}
	}
	for pi := global_error_context.instantiations.proc_;
	    pi != nil;
	    pi = pi.poly_parent {
		old_count := count
		count += 1
		if old_count >= max_shown {
			continue
		}
		// NOTE(bill): the polymorphic parameters are the type names and constants declared before the body
		scope := pi.type.Proc.scope
		body_offset := ast_token(pi.body).pos.offset
		params := make([dynamic]^Entity, 0, 8, heap_allocator())
		defer delete(params)
		rw_mutex_shared_lock(&scope.mutex)
		it := scope_map_begin(&scope.elements)
		end := scope_map_end(&scope.elements)
		for !ScopeMapIterator_operator_equal(&it, end) {
			entry := ScopeMapIterator_operator_cast(&it)
			e := entry[0].value
			defer ScopeMapIterator_operator_increment(&it)
			if e == nil ||
			   (e.kind != Entity_TypeName && e.kind != Entity_Constant) ||
			   e.token.pos.offset >= body_offset {
				continue
			}
			append(&params, e)
			for j := len(params) - 1;
			    j > 0 && params[j - 1].token.pos.offset > e.token.pos.offset;
			    j -= 1 {
				params[j] = params[j - 1]
				params[j - 1] = e
			}
		}
		rw_mutex_shared_unlock(&scope.mutex)
		s := gb_string_make(heap_allocator(), "")
		defer gb_string_free(s)
		s = gb_string_append_fmt(s, "%s(", pi.token.string)
		for e, i in params {
			s = gb_string_append_fmt(s, "%s$%s", i > 0 ? ", " : "", e.token.string)
			if e.kind == Entity_TypeName {
				if e.type != nil && e.type.kind != Type_Generic {
					s = gb_string_append_fmt(s, "=")
					s = write_type_to_string(s, e.type, false)
				}
			} else if e.Constant.value.kind != ExactValue_Invalid {
				s = gb_string_append_fmt(s, "=")
				s = write_exact_value_to_string(s, e.Constant.value)
			}
		}
		s = gb_string_append_fmt(s, ")")
		if pi.poly_def_node != nil {
			error_out(
				"\t%s instantiated as '%s'\n",
				token_pos_to_string(ast_token(pi.poly_def_node).pos),
				strings.to_string(s),
			)
		} else {
			error_out("\tinstantiated as '%s'\n", strings.to_string(s))
		}
	}
	if count > max_shown {
		error_out("\t... and %d more\n", count - max_shown)
	}
}

// gb_internal bool check_proc_info(Checker *c, ProcInfo *pi, UntypedExprInfoMap *untyped)
check_proc_info :: proc(
	c: ^Checker,
	pi: ^ProcInfo,
	untyped: ^UntypedExprInfoMap,
) -> bool {
	if pi == nil || pi.type == nil {
		return false
	}
	if !mutex_try_lock(&pi.decl.proc_.proc_checked_mutex) {
		return false
	}
	defer mutex_unlock(&pi.decl.proc_.proc_checked_mutex)
	e := sync.atomic_load(&pi.decl.entity)
	#partial switch sync.atomic_load(&pi.decl.proc_.proc_checked_state) {
	case ProcCheckedState_InProgress:
		if e != nil {
			assert(global_procedure_body_in_worker_queue)
		}
		return false
	case ProcCheckedState_Checked:
		if e != nil {
			assert((sync.atomic_load(&e.flags) & EntityFlag_ProcBodyChecked) != 0)
		}
		return true
	case ProcCheckedState_Unchecked:
	// okay
	case:
		panic("invalid ProcCheckedState")
	}
	sync.atomic_store(
		&pi.decl.proc_.proc_checked_state,
		ProcCheckedState_InProgress,
	)
	assert(pi.type.kind == Type_Proc)
	pt := &pi.type.Proc
	name := pi.token.string
	if pt.is_polymorphic && !pt.is_poly_specialized {
		token := pi.token
		if pi.poly_def_node != nil {
			token = ast_token(pi.poly_def_node)
		}
		if len(name) == 0 && pi.decl.proc_lit != nil {
			error(pi.decl.proc_lit, "Unspecialized polymorphic procedure literal")
		} else {
			error(token, "Unspecialized polymorphic procedure '%s'", name)
		}
		sync.atomic_store(
			&pi.decl.proc_.proc_checked_state,
			ProcCheckedState_Unchecked,
		)
		return false
	}
	if pt.is_polymorphic && pt.is_poly_specialized {
		e := sync.atomic_load(&pi.decl.entity)
		assert(e != nil)
		fmt.assertf(
			(sync.atomic_load(&e.flags) & EntityFlag_Used) != 0,
			"unused specialization '%s' queued for checking",
			name,
		)
	}
	ctx: CheckerContext
	init_checker_context(&ctx, c)
	defer destroy_checker_context(&ctx)
	reset_checker_context(&ctx, pi.file, untyped)
	ctx.decl = pi.decl
	bounds_check := (pi.tags & ProcTag_bounds_check) != 0
	no_bounds_check := (pi.tags & ProcTag_no_bounds_check) != 0
	type_assert := (pi.tags & ProcTag_type_assert) != 0
	no_type_assert := (pi.tags & ProcTag_no_type_assert) != 0
	if bounds_check {
		ctx.state_flags |= StateFlag_bounds_check
		ctx.state_flags &~= StateFlag_no_bounds_check
	} else if no_bounds_check {
		ctx.state_flags |= StateFlag_no_bounds_check
		ctx.state_flags &~= StateFlag_bounds_check
	}
	if type_assert {
		ctx.state_flags |= StateFlag_type_assert
		ctx.state_flags &~= StateFlag_no_type_assert
	} else if no_type_assert {
		ctx.state_flags |= StateFlag_no_type_assert
		ctx.state_flags &~= StateFlag_type_assert
	}
	prev_instantiations := global_error_context.instantiations
	global_error_context.instantiations = {
		pi.generated_from_polymorphic ? pi : pi.poly_parent,
		nil,
	}
	body_was_checked := check_proc_body(
		&ctx,
		pi.token,
		pi.decl,
		pi.type,
		pi.body,
	)
	global_error_context.instantiations = prev_instantiations
	if body_was_checked {
		pi.decl.proc_.proc_info = pi
		if analysis_in_use(AnalysisFlag_Escape) ||
		   analysis_in_use(AnalysisFlag_Atomic) ||
		   !build_context.no_bounds_check ||
		   build_context.optimization_level >= i32(OptimizationLevel_Size) {
			per_thread_array_add(&c.info.checked_bodies_queue, pi)
		}
		sync.atomic_store(
			&pi.decl.proc_.proc_checked_state,
			ProcCheckedState_Checked,
		)
		if pi.body != nil {
			e := sync.atomic_load(&pi.decl.entity)
			if e != nil {
				sync.atomic_or(&e.flags, EntityFlag_ProcBodyChecked)}
		}
	} else {
		sync.atomic_store(
			&pi.decl.proc_.proc_checked_state,
			ProcCheckedState_Unchecked,
		)
		if pi.body != nil {
			e := sync.atomic_load(&pi.decl.entity)
			if e != nil {
				sync.atomic_and(&e.flags, ~u64(EntityFlag_ProcBodyChecked))}
		}
	}
	// NOTE(bill): the nested procedures that waited for this body, see `check_proc_info_worker_proc`
	mutex_lock(&pi.decl.proc_.next_mutex)
	nested := pi.decl.proc_.nested_to_check
	pi.decl.proc_.nested_to_check = {}
	pi.decl.proc_.nested_to_check.allocator = heap_allocator()
	mutex_unlock(&pi.decl.proc_.next_mutex)
	for nested_pi in nested {
		thread_pool_add_task(check_proc_info_worker_proc, nested_pi)
	}
	delete(nested)
	add_untyped_expressions(&c.info, ctx.untyped)
	return true
}

// gb_internal void check_min_dep_bodies_were_checked(Checker *c)
check_min_dep_bodies_were_checked :: proc(c: ^Checker) {
	assert(len(c.procs_to_check) == 0)
	global_after_checking_procedure_bodies = true
	if any_errors() {
		// e.g. a body is not checked when its `where` clauses fail
		return
	}
	for e_ in c.info.entities {
		e := e_
		if e.kind != Entity_Procedure ||
		   sync.atomic_load_explicit(&e.min_dep_count, .Relaxed) == 0 {
			continue
		}
		original := e
		for (sync.atomic_load(&e.flags) & EntityFlag_Overridden) != 0 && e.aliased_of != nil {
			e = e.aliased_of
		}
		if e.Procedure.is_foreign || (sync.atomic_load(&e.flags) & EntityFlag_ProcBodyChecked) != 0 {
			continue
		}
		type_ := base_type(e.type)
		if type_ == t_invalid ||
		   (is_type_polymorphic(type_) && !type_.Proc.is_poly_specialized) {
			continue
		}
		decl := e.decl_info
		if decl == nil ||
		   decl.proc_lit == nil ||
		   decl.proc_lit.ProcLit.body == nil {
			continue
		}
		panic(
			fmt.tprintf(
				"the body of '%s' :: %s was never checked (%s)",
				original.token.string,
				type_to_string(e.type),
				token_pos_to_string(e.token.pos),
			),
		)
	}
}

// gb_internal void check_safety_all_procedures_for_unchecked(Checker *c)
check_safety_all_procedures_for_unchecked :: proc(c: ^Checker) {
	assert(DEBUG_CHECK_ALL_PROCEDURES)
	untyped: UntypedExprInfoMap
	defer map_destroy(&untyped)
	reserve(&c.info.all_procedures, mpsc_count(&c.info.all_procedures_queue))
	for {
		pi: ^ProcInfo
		if !mpsc_dequeue(&c.info.all_procedures_queue, &pi) {
			break
		}
		assert(pi != nil)
		assert(pi.decl != nil)
		e := sync.atomic_load(&pi.decl.entity)
		proc_checked_state := sync.atomic_load(&pi.decl.proc_.proc_checked_state)
		_ = proc_checked_state
		if e != nil && (sync.atomic_load(&e.flags) & EntityFlag_ProcBodyChecked) == 0 {
			if (sync.atomic_load(&e.flags) & EntityFlag_Used) != 0 {
				// debugf("%.*s :: %s\n", LIT(e->token.string), type_to_string(e->type));
				// debugf("proc body unchecked\n");
				// debugf("Checked State: %s\n\n", ProcCheckedState_strings[proc_checked_state]);
				consume_proc_info(c, pi, &untyped)
			}
		}
		append(&c.info.all_procedures, pi)
	}
}

// gb_internal void remove_neighbouring_duplicate_entires_from_sorted_array(Array<Entity *> *array)
remove_neighbouring_duplicate_entires_from_sorted_array :: proc(
	array: ^[dynamic]^Entity,
) {
	prev: ^Entity
	for i := 0; i < len(array^); {
		curr := array^[i]
		if prev == curr {
			ordered_remove(array, i)
		} else {
			prev = curr
			i += 1
		}
	}
}

// gb_internal void check_test_procedures(Checker *c)
check_test_procedures :: proc(c: ^Checker) {
	gb_sort(
		raw_data(c.info.testing_procedures),
		len(c.info.testing_procedures),
		size_of(^Entity),
		init_procedures_cmp,
	)
	remove_neighbouring_duplicate_entires_from_sorted_array(
		&c.info.testing_procedures,
	)
}

// gb_internal bool consume_proc_info(Checker *c, ProcInfo *pi, UntypedExprInfoMap *untyped)
consume_proc_info :: proc(
	c: ^Checker,
	pi: ^ProcInfo,
	untyped: ^UntypedExprInfoMap,
) -> bool {
	assert(pi.decl != nil)
	#partial switch sync.atomic_load(&pi.decl.proc_.proc_checked_state) {
	case ProcCheckedState_InProgress:
		return false
	case ProcCheckedState_Checked:
		return true
	}
	if pi.decl.parent != nil && sync.atomic_load(&pi.decl.parent.entity) != nil {
		parent := sync.atomic_load(&pi.decl.parent.entity)
		// NOTE(bill): Only check a nested procedure if its parent's body has been checked first
		// This is prevent any possible race conditions in evaluation when multithreaded
		// NOTE(bill): In single threaded mode, this should never happen
		if parent.kind == Entity_Procedure &&
		   (sync.atomic_load(&parent.flags) & EntityFlag_ProcBodyChecked) == 0 {
			pt := base_type(parent.type)
			if !pt.Proc.is_polymorphic || pt.Proc.is_poly_specialized {
				check_procedure_later(c, pi)
				return false
			}
		}
	}
	if untyped != nil {
		map_clear(untyped)
	}
	if check_proc_info(c, pi, untyped) {
		sync.atomic_add_explicit(&total_bodies_checked, 1, .Relaxed)
		return true
	}
	return false
}

// gb_internal WORKER_TASK_PROC(check_proc_info_worker_proc)
check_proc_info_worker_proc :: proc(data: rawptr) -> int {
	wd := &check_procedure_bodies_worker_data[current_thread_index()]
	untyped := &wd.untyped
	c := wd.c
	pi := cast(^ProcInfo)data
	assert(pi.decl != nil)
	if pi.decl.parent != nil && sync.atomic_load(&pi.decl.parent.entity) != nil {
		parent := sync.atomic_load(&pi.decl.parent.entity)
		// NOTE(bill): Only check a nested procedure if its parent's body has been checked first
		// This is prevent any possible race conditions in evaluation when multithreaded
		// NOTE(bill): In single threaded mode, this should never happen
		if parent.kind == Entity_Procedure &&
		   (sync.atomic_load(&parent.flags) & EntityFlag_ProcBodyChecked) == 0 {
			pt := base_type(parent.type)
			if !pt.Proc.is_polymorphic || pt.Proc.is_poly_specialized {
				// NOTE(bill): waits for the parent's body to be checked, which then adds it again,
				// rather than adding itself again and again until then
				pd := pi.decl.parent
				mutex_lock(&pd.proc_.next_mutex)
				waiting := (sync.atomic_load(&parent.flags) & EntityFlag_ProcBodyChecked) == 0
				if waiting {
					append(&pd.proc_.nested_to_check, pi)
				}
				mutex_unlock(&pd.proc_.next_mutex)
				if waiting {
					return 1
				}
			}
		}
	}
	map_clear(untyped)
	if check_proc_info(c, pi, untyped) {
		sync.atomic_add_explicit(&total_bodies_checked, 1, .Relaxed)
		return 0
	}
	return 1
}

// gb_internal void check_queued_asm_template_body(Checker *c, Entity *e, UntypedExprInfoMap *untyped)
// NOTE(bill): the body of an asm template which is not within a procedure body, see `check_asm_template_body_later`
check_queued_asm_template_body :: proc(
	c: ^Checker,
	e: ^Entity,
	untyped: ^UntypedExprInfoMap,
) {
	assert(e.file != nil)
	map_clear(untyped)

	ctx: CheckerContext
	init_checker_context(&ctx, c)
	defer destroy_checker_context(&ctx)
	reset_checker_context(&ctx, e.file, untyped)

	check_asm_template_body_from_entity(&ctx, e)
	add_untyped_expressions(&c.info, ctx.untyped)
}

// gb_internal WORKER_TASK_PROC(check_asm_template_body_worker_proc)
check_asm_template_body_worker_proc :: proc(data: rawptr) -> int {
	wd := &check_procedure_bodies_worker_data[current_thread_index()]
	check_queued_asm_template_body(wd.c, cast(^Entity)data, &wd.untyped)
	return 0
}

// gb_internal void check_init_worker_data(Checker *c)
check_init_worker_data :: proc(c: ^Checker) {
	thread_count := thread_pool_thread_count(&global_thread_pool)
	check_procedure_bodies_worker_data = raw_data(
		make([]CheckProcedureBodyWorkerData, thread_count, permanent_allocator()),
	)
	for i in 0 ..< thread_count {
		check_procedure_bodies_worker_data[i].c = c
		map_init(&check_procedure_bodies_worker_data[i].untyped)
	}
}

// gb_internal void check_procedure_bodies(Checker *c)
check_procedure_bodies :: proc(c: ^Checker) {
	assert(c != nil)
	thread_count := u32(thread_pool_thread_count(&global_thread_pool))
	if build_context.no_threaded_checker {thread_count = 1}
	if thread_count == 1 {
		untyped := &check_procedure_bodies_worker_data[0].untyped
		// NOTE(bill): either can queue the other, e.g. a procedure body which uses an asm template of a lazy file
		for len(c.procs_to_check) != 0 || len(c.asm_templates_to_check) != 0 {
			for i := 0;
			    i < len(c.procs_to_check);
			    i += 1 {consume_proc_info(c, c.procs_to_check[i], untyped)}
			clear(&c.procs_to_check)
			for i in 0 ..< len(c.asm_templates_to_check) {
				check_queued_asm_template_body(c, c.asm_templates_to_check[i], untyped)
			}
			clear(&c.asm_templates_to_check)
		}
		debugf(
			"Total Procedure Bodies Checked: %d\n",
			sync.atomic_load_explicit(&total_bodies_checked, .Relaxed),
		)
		return
	}
	global_procedure_body_in_worker_queue = true
	prev_procs_to_check_count := len(c.procs_to_check)
	for i := 0;
	    i < len(c.procs_to_check);
	    i += 1 {thread_pool_add_task(check_proc_info_worker_proc, c.procs_to_check[i])}
	assert(prev_procs_to_check_count == len(c.procs_to_check))
	clear(&c.procs_to_check)
	prev_asm_templates_to_check_count := len(c.asm_templates_to_check)
	for e in c.asm_templates_to_check {
		thread_pool_add_task(check_asm_template_body_worker_proc, e)
	}
	assert(prev_asm_templates_to_check_count == len(c.asm_templates_to_check))
	clear(&c.asm_templates_to_check)
	thread_pool_wait()
	global_procedure_body_in_worker_queue = false
}

// gb_internal void add_untyped_expressions(CheckerInfo *cinfo, UntypedExprInfoMap *untyped)
add_untyped_expressions :: proc(
	cinfo: ^CheckerInfo,
	untyped: ^UntypedExprInfoMap,
) {
	if untyped == nil {return}
	for entry in untyped.entries {
		expr := entry.key
		info := entry.value
		if expr != nil &&
		   info !=
			   nil {per_thread_array_add(&cinfo.checker.global_untyped_queue, UntypedExprInfo{expr, info})}
	}
	map_clear(untyped)
}

// gb_internal Type *tuple_to_pointers(Type *ot)
tuple_to_pointers :: proc(ot: ^Type) -> ^Type {
	if ot == nil {return nil}
	assert(ot.kind == Type_Tuple)
	t := alloc_type_tuple()
	t.Tuple.variables = make(
		[]^Entity,
		len(ot.Tuple.variables),
		permanent_allocator(),
	)
	scope: ^Scope
	for i in 0 ..< len(t.Tuple.variables) {
		e := ot.Tuple.variables[i]
		t.Tuple.variables[i] = alloc_entity_variable(
			scope,
			e.token,
			alloc_type_pointer(e.type),
		)
	}
	t.Tuple.is_packed = ot.Tuple.is_packed
	return t
}

// gb_internal void check_deferred_procedures(Checker *c)
check_deferred_procedures :: proc(c: ^Checker) {
	src: ^Entity
	for mpsc_dequeue(&c.procs_with_deferred_to_check, &src) {
		assert(src.kind == Entity_Procedure)
		dst_kind := src.Procedure.deferred_procedure.kind
		dst := src.Procedure.deferred_procedure.entity
		assert(dst != nil)
		assert(dst.kind == Entity_Procedure)
		attribute := "deferred_none"
		switch dst_kind {
		case DeferredProcedure_none:
			attribute = "deferred_none"
		case DeferredProcedure_in:
			attribute = "deferred_in"
		case DeferredProcedure_out:
			attribute = "deferred_out"
		case DeferredProcedure_in_out:
			attribute = "deferred_in_out"
		case DeferredProcedure_in_by_ptr:
			attribute = "deferred_in_by_ptr"
		case DeferredProcedure_out_by_ptr:
			attribute = "deferred_out_by_ptr"
		case DeferredProcedure_in_out_by_ptr:
			attribute = "deferred_in_out_by_ptr"
		}
		if src == dst {
			error(
				src.token,
				"'%s' cannot be used as its own %s",
				dst.token.string,
				attribute,
			)
			continue
		}
		if entity_has_deferred_procedure(dst) {
			error(
				src.token,
				"Deferred procedure '%s' cannot be used as the target of '%s' because it has a deferred procedure itself (deferred procedure chaining is not allowed)",
				dst.token.string,
				src.token.string,
			)
			continue
		}
		if dst.Procedure.is_objc_impl_or_import && dst.Procedure.is_foreign {
			// NOTE(bill): An imported Objective-C method is a message send at each call site; there is no procedure to defer to
			error(
				src.token,
				"Imported Objective-C method '%s' cannot be used as a %s procedure, call it from a procedure and use that instead",
				dst.token.string,
				attribute,
			)
			continue
		}
		src_poly := is_type_polymorphic_or_specialized_proc(src.type)
		dst_poly := is_type_polymorphic_or_specialized_proc(dst.type)
		if dst_poly && !src_poly {
			error(
				src.token,
				"A polymorphic deferred procedure '%s' requires the initial procedure '%s' to be polymorphic as well",
				dst.token.string,
				src.token.string,
			)
			continue
		}
		if dst_poly && dst_kind == DeferredProcedure_none {
			error(
				src.token,
				"'deferred_none' cannot be used with a polymorphic deferred procedure, as it has no inputs from which to determine its polymorphic types",
			)
			continue
		}
		if (sync.atomic_load(&dst.flags) & EntityFlag_Disabled) != 0 {
			// Prevent procedures that have been disabled from acting as deferrals.
			src.Procedure.deferred_procedure = {}
			continue
		}
		if !is_type_proc(src.type) {
			error(
				src.token,
				"Invalid procedure type found during deferred procedure checking",
			)
			continue
		}
		assert(is_type_proc(dst.type))
		src_params := base_type(src.type).Proc.params
		src_results := base_type(src.type).Proc.results
		dst_params := base_type(dst.type).Proc.params
		by_ptr := false
		#partial switch dst_kind {
		case DeferredProcedure_in_by_ptr:
			by_ptr = true
			src_params = tuple_to_pointers(src_params)
		case DeferredProcedure_out_by_ptr:
			by_ptr = true
			src_results = tuple_to_pointers(src_results)
		case DeferredProcedure_in_out_by_ptr:
			by_ptr = true
			src_params = tuple_to_pointers(src_params)
			src_results = tuple_to_pointers(src_results)
		}
		_ = by_ptr
		switch dst_kind {
		case DeferredProcedure_none:
			if dst_params == nil { 	// Okay
				continue
			}
			error(
				src.token,
				"Deferred procedure '%s' must have no input parameters",
				dst.token.string,
			)
		case DeferredProcedure_in, DeferredProcedure_in_by_ptr:
			if src_params == nil && dst_params == nil { 	// Okay
				continue
			}
			if (src_params == nil && dst_params != nil) ||
			   (src_params != nil && dst_params == nil) {
				error(
					src.token,
					"Deferred procedure '%s' parameters do not match the inputs of initial procedure '%s'",
					dst.token.string,
					src.token.string,
				)
				continue
			}
			assert(src_params.kind == Type_Tuple)
			assert(dst_params.kind == Type_Tuple)
			if src_poly || dst_poly || are_types_identical(src_params, dst_params) {
				// Okay!
			} else {
				s := type_to_string(src_params)
				d := type_to_string(dst_params)
				error(
					src.token,
					"Deferred procedure '%s' parameters do not match the inputs of initial procedure '%s':\n\t(%s) =/= (%s)",
					dst.token.string,
					src.token.string,
					strings.to_string(d),
					strings.to_string(s),
				)
				gb_string_free(d)
				gb_string_free(s)
				continue
			}
		case DeferredProcedure_out, DeferredProcedure_out_by_ptr:
			if src_results == nil && dst_params == nil { 	// Okay
				continue
			}
			if (src_results == nil && dst_params != nil) ||
			   (src_results != nil && dst_params == nil) {
				error(
					src.token,
					"Deferred procedure '%s' parameters do not match the results of initial procedure '%s'",
					dst.token.string,
					src.token.string,
				)
				continue
			}
			assert(src_results.kind == Type_Tuple)
			assert(dst_params.kind == Type_Tuple)
			if src_poly || dst_poly || are_types_identical(src_results, dst_params) {
				// Okay!
			} else {
				s := type_to_string(src_results)
				d := type_to_string(dst_params)
				error(
					src.token,
					"Deferred procedure '%s' parameters do not match the results of initial procedure '%s':\n\t(%s) =/= (%s)",
					dst.token.string,
					src.token.string,
					strings.to_string(d),
					strings.to_string(s),
				)
				gb_string_free(d)
				gb_string_free(s)
				continue
			}
		case DeferredProcedure_in_out, DeferredProcedure_in_out_by_ptr:
			if src_params == nil && src_results == nil && dst_params == nil { 	// Okay
				continue
			}
			if dst_params == nil {
				error(
					src.token,
					"Deferred procedure must have parameters for %s",
					attribute,
				)
				continue
			}
			assert(dst_params.kind == Type_Tuple)
			tsrc := alloc_type_tuple()
			sv := &tsrc.Tuple.variables
			dv := &dst_params.Tuple.variables
			_ = dv
			len_ := 0
			if src_params != nil {
				assert(src_params.kind == Type_Tuple)
				len_ += len(src_params.Tuple.variables)
			}
			if src_results != nil {
				assert(src_results.kind == Type_Tuple)
				len_ += len(src_results.Tuple.variables)
			}
			sv^ = make([]^Entity, len_, heap_allocator())
			offset := 0
			if src_params != nil {
				for i in 0 ..< len(src_params.Tuple.variables) {
					sv[offset] = src_params.Tuple.variables[i]
					offset += 1
				}
			}
			if src_results != nil {
				for i in 0 ..< len(src_results.Tuple.variables) {
					sv[offset] = src_results.Tuple.variables[i]
					offset += 1
				}
			}
			assert(offset == len_)
			if src_poly || dst_poly || are_types_identical(tsrc, dst_params) {
				// Okay!
			} else {
				s := type_to_string(tsrc)
				d := type_to_string(dst_params)
				error(
					src.token,
					"Deferred procedure '%s' parameters do not match the results of initial procedure '%s':\n\t(%s) =/= (%s)",
					dst.token.string,
					src.token.string,
					strings.to_string(d),
					strings.to_string(s),
				)
				gb_string_free(d)
				gb_string_free(s)
				continue
			}
		}
	}
}

// gb_internal void check_objc_context_provider_procedures(Checker *c)
check_objc_context_provider_procedures :: proc(c: ^Checker) {
	e: ^Entity
	for mpsc_dequeue(&c.procs_with_objc_context_provider_to_check, &e) {
		assert(e.kind == .Entity_TypeName)
		proc_entity := e.TypeName.objc_context_provider
		assert(proc_entity.kind == .Entity_Procedure)
		proc_ := &proc_entity.type.Proc
		return_type :=
			t_untyped_nil if proc_.result_count != 1 else base_named_type(proc_.results.Tuple.variables[0].type)
		if return_type != t_context {
			error(
				proc_entity.token,
				"The @(objc_context_provider) procedure must only return a context.",
			)
		}
		self_param_err: cstring = "The @(objc_context_provider) procedure must take as a parameter a single pointer to the @(objc_type) value."
		if proc_.param_count != 1 {
			error(proc_entity.token, "%s", self_param_err)
		}
		self_param := base_type(proc_.params.Tuple.variables[0].type)
		if self_param.kind != .Type_Pointer {
			error(proc_entity.token, "%s", self_param_err)
		}
		self_type := base_named_type(self_param.Pointer.elem)
		if !internal_check_is_assignable_to(self_type, e.type) &&
		   !(e.TypeName.objc_ivar != nil &&
				   internal_check_is_assignable_to(self_type, e.TypeName.objc_ivar)) {
			error(proc_entity.token, "%s", self_param_err)
		}
		if proc_.calling_convention != .ProcCC_CDecl &&
		   proc_.calling_convention != .ProcCC_Contextless {
			error(e.token, "%s", self_param_err)
		}
		if proc_.is_polymorphic {
			error(e.token, "%s", self_param_err)
		}
	}
}

// gb_internal bool check_unique_package_names(Checker *c)
check_unique_package_names :: proc(c: ^Checker) -> bool {
	begin_error_block()
	defer end_error_block()
	ok := true
	pkgs: StringMap(^AstPackage) // Key: package name
	string_map_init(&pkgs, 2 * len(c.info.packages.entries))
	defer string_map_destroy(&pkgs)
	for entry in c.info.packages.entries {
		pkg := entry.value
		if len(pkg.files) == 0 {
			continue // Sanity check
		}
		name := pkg.name
		key := string_hash_string(name)
		found := string_map_get(&pkgs, key)
		if found == nil {
			string_map_set(&pkgs, key, pkg)
			continue
		}
		curr := pkg.files[0].pkg_decl
		prev := found^.files[0].pkg_decl
		if curr == prev {
			// NOTE(bill): A false positive was found, ignore it
			continue
		}
		ok = false
		if build_context.workspace {
			// packages checked together may be of different programs, so a name may be used by each
			continue
		}
		begin_error_block()
		error(curr, "Duplicate declaration of 'package %s'", name)
		error_line(
			"\tA package name must be unique\n\tThere is no relation between a package name and the directory that contains it, so they can be completely different\n\tA package name is required for link name prefixing to have a consistent ABI\n",
		)
		error_line(
			"%s found at previous location\n",
			token_pos_to_string(ast_token(prev).pos),
		)
		// NOTE(Jeroen): Check if the conflicting imports are the same case-folded directory
		//               See https://github.com/odin-lang/Odin/issues/5080
		when ODIN_OS == .Windows {
			str_eq_ignore_case :: proc(a, b: string) -> bool {
				if len(a) == len(b) {
					for i in 0 ..< len(a) {
						x, y := a[i], b[i]
						if x >= 'A' && x <= 'Z' {
							x += 'a' - 'A'
						}
						if y >= 'A' && y <= 'Z' {
							y += 'a' - 'A'
						}
						if x != y {
							return false
						}
					}
					return true
				}
				return false
			}
			dir_a := pkg.files[0].directory
			dir_b := found^.files[0].directory
			if str_eq_ignore_case(dir_a, dir_b) {
				error_line(
					"\tRemember that Windows case-folds paths, and so %s and %s are the same directory.\n",
					dir_a,
					dir_b,
				)
				// Could also perform a FS lookup to check which of the two is the actual directory and suggest it, but this should be enough.
			}
		}
		end_error_block()
	}
	return ok
}

// gb_internal void check_add_entities_from_queues(Checker *c)
check_add_entities_from_queues :: proc(c: ^Checker) {
	per_thread_array_gather(&c.info.entity_queue, &c.info.entities)
}

// gb_internal void check_add_definitions_from_queues(Checker *c)
check_add_definitions_from_queues :: proc(c: ^Checker) {
	per_thread_array_gather(&c.info.definition_queue, &c.info.definitions)
}

// gb_internal bool check_add_entities_from_files(Checker *c)
check_add_entities_from_files :: proc(c: ^Checker) -> bool {
	c.info.entities_by_file = false
	in_order := len(c.info.entities) == 0
	packages := make(
		[dynamic]^AstPackage,
		0,
		len(c.parser.packages),
		heap_allocator(),
	)
	defer delete(packages)
	for pkg in c.parser.packages {
		append(&packages, pkg)
		in_order = in_order && pkg.order > 0
	}
	slice.sort_by(
		packages[:],
		proc(x, y: ^AstPackage) -> bool {return x.order < y.order},
	)
	count := 0
	for pkg in packages {
		for f in pkg.files {
			count += len(f.collected_entities)
		}
	}
	reserve(&c.info.entities, len(c.info.entities) + count)
	for pkg in packages {
		for f in pkg.files {
			if f.collected_entities_out_of_order {
				slice.sort_by(
					f.collected_entities[:],
					proc(x, y: ^Entity) -> bool {return(
							entity_source_order_cmp(x, y) <
							0 \
						)},
				)
			}
			append(&c.info.entities, ..f.collected_entities[:])
			delete(f.collected_entities)
			f.collected_entities = {}
		}
	}
	return in_order && per_thread_array_count(&c.info.entity_queue) == 0
}

// gb_internal void check_merge_queues_into_arrays(Checker *c)
check_merge_queues_into_arrays :: proc(c: ^Checker) {
	t: ^Type
	for mpsc_dequeue(&c.soa_types_to_complete, &t) {
		complete_soa_type(c, t, false)
	}
	check_add_entities_from_queues(c)
	check_add_definitions_from_queues(c)
}

// gb_internal GB_COMPARE_PROC(init_procedures_cmp)
init_procedures_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	return entity_source_order_cmp((^^Entity)(a)^, (^^Entity)(b)^)
}

// gb_internal GB_COMPARE_PROC(fini_procedures_cmp)
fini_procedures_cmp :: proc(a: rawptr, b: rawptr) -> i32 {
	return init_procedures_cmp(b, a)
}

// gb_internal void check_sort_init_and_fini_procedures(Checker *c)
check_sort_init_and_fini_procedures :: proc(c: ^Checker) {
	slice.sort_by(
		c.info.init_procedures[:],
		proc(x, y: ^Entity) -> bool {return entity_source_order_cmp(x, y) < 0},
	)
	slice.sort_by(
		c.info.fini_procedures[:],
		proc(x, y: ^Entity) -> bool {return entity_source_order_cmp(y, x) < 0},
	)
	// NOTE(bill): remove possible duplicates from the init/fini lists
	// NOTE(bill): because the arrays are sorted, you only need to check the previous element
	remove_neighbouring_duplicate_entires_from_sorted_array(
		&c.info.init_procedures,
	)
	remove_neighbouring_duplicate_entires_from_sorted_array(
		&c.info.fini_procedures,
	)
}

// gb_internal WORKER_TASK_PROC(check_scope_usage_file_worker)
check_scope_usage_file_worker :: proc(data: rawptr) -> int {
	c := sync.atomic_load_explicit(&global_checker_ptr, .Relaxed)
	f := (^AstFile)(data)
	vet_flags := ast_file_vet_flags(f)
	check_scope_usage(c, f.scope, vet_flags)
	return 0
}

// gb_internal WORKER_TASK_PROC(check_scope_usage_pkg_worker)
check_scope_usage_pkg_worker :: proc(data: rawptr) -> int {
	c := sync.atomic_load_explicit(&global_checker_ptr, .Relaxed)
	pkg := (^AstPackage)(data)
	check_scope_usage_internal(c, pkg.scope, 0, true)
	return 0
}

// gb_internal void start_check_all_scope_usages(Checker *c, TaskGroup *group)
start_check_all_scope_usages :: proc(c: ^Checker, group: ^TaskGroup) {
	for entry in c.info.files.entries {
		f := entry.value
		thread_pool_add_task(group, check_scope_usage_file_worker, f)
	}
	for entry in c.info.packages.entries {
		pkg := entry.value
		thread_pool_add_task(group, check_scope_usage_pkg_worker, pkg)
	}
}

// gb_internal void add_untyped_expression_values(UntypedExprInfo *untyped, isize count)
add_untyped_expression_values :: proc(untyped: ^UntypedExprInfo, count: int) {
	c := sync.atomic_load_explicit(&global_checker_ptr, .Relaxed)
	for i in 0 ..< count {
		u := &([^]UntypedExprInfo)(untyped)[i]
		assert(u.expr != nil && u.info != nil)
		if is_type_typed(u.info.type) {
			compiler_error(
				"%s (type %s) is typed!",
				expr_to_string(u.expr),
				type_to_string(u.info.type),
			)
		}
		add_type_and_value(
			&c.builtin_ctx,
			u.expr,
			u.info.mode,
			u.info.type,
			u.info.value,
		)
	}
}

// gb_internal void hash_type_info_pairs(TypeInfoPair *pairs, isize count)
hash_type_info_pairs :: proc(pairs: ^TypeInfoPair, count: int) {
	for i in 0 ..< count {
		pair := &([^]TypeInfoPair)(pairs)[i]
		pair.hash = type_hash_canonical_type(pair.type)
	}
}

// gb_internal void check_for_type_and_inline_cycles(Entity **definitions, isize count)
check_for_type_and_inline_cycles :: proc(definitions: ^^Entity, count: int) {
	for i in 0 ..< count {
		e := ([^]^Entity)(definitions)[i]
		#partial switch e.kind {
		case .Entity_TypeName:
			// NOTE(bill): Check for illegal cyclic type declarations, which are reported when the layout is computed
			if e.type != nil && is_type_typed(e.type) && !e.TypeName.is_type_alias {
				_ = type_align_of(e.type)
			}
		case .Entity_Procedure:
			decl := e.decl_info
			assert(decl.proc_lit.kind == .Ast_ProcLit)
			pl := &decl.proc_lit.ProcLit
			if pl.inlining == .ProcInlining_inline && ptr_set_exists(&decl.deps, e) {
				error(
					e.token,
					"Cannot inline recursive procedure '%s'",
					e.token.string,
				)
			}
		}
	}
}

// gb_internal void check_export_entities_post(Checker *c)
check_export_entities_post :: proc(c: ^Checker) {
	group: TaskGroup
	check_export_entities(c, &group)
	thread_pool_wait(&group)
}

// gb_internal void check_parsed_files(Checker *c)
check_parsed_files :: proc(c: ^Checker) {
	sync.atomic_store_explicit(&global_checker_ptr, c, .Relaxed)

	add_type_info_type(&c.builtin_ctx, t_invalid)

	// Map full filepaths to Scopes
	for p in c.parser.packages {
		scope := p.scope // made once it is parsed, see `check_collect_package_entities_worker_proc` for more information
		assert(scope != nil)
		string_map_set(&c.info.packages, p.fullpath, p)
		for f in p.files {
			string_map_set(&c.info.files, f.fullpath, f)
		}

		if (sync.atomic_load(&scope.flags) & ScopeFlag_Init) != 0 {
			c.info.init_package = p
			c.info.init_scope = scope
		}
		if p.kind == Package_Runtime {
			assert(c.info.runtime_package == nil)
			c.info.runtime_package = p
		}
	}

	check_init_worker_data(c)

	// NOTE: Timing Section handled internally, which also exports the entities collected so far
	check_import_entities(c)

	// NOTE(bill): The global entities are gathered from the files' lists whilst the type aliases are corrected which also adds none
	group: TaskGroup
	stage_start := global_import_stage_begin()
	for pkg in c.parser.packages {
		thread_pool_add_task(&group, correct_type_aliases_worker_proc, pkg)
	}
	entities_in_order := check_add_entities_from_files(c)
	thread_pool_wait(&group)
	global_import_stage_end(GlobalImportStage_TypeAliases, stage_start)

	check_export_entities_post(c)

	// NOTE: no global name is declared from here on, so their scopes are read without locking
	for pkg in c.parser.packages {
		sync.atomic_or(&pkg.scope.flags, ScopeFlag_ReadOnly)
		for f in pkg.files {
			sync.atomic_or(&f.scope.flags, ScopeFlag_ReadOnly)
		}
	}
	sync.atomic_or(&builtin_pkg.scope.flags, ScopeFlag_ReadOnly)
	sync.atomic_or(&intrinsics_pkg.scope.flags, ScopeFlag_ReadOnly)

	check_merge_queues_into_arrays(c)

	if !entities_in_order {
		// NOTE(bill): The queues are filled by parallel workers, meaning when their order differs between runs,
		// but each file's entities are in source order, which a natural merge sort only has to merge
		slice.stable_sort_by(c.info.entities[:], entity_source_order_less)
	}

	entity_count := len(c.info.entities)
	check_all_global_entities(c)

	check_file_directives(c)

	// NOTE(bill): lazy entities are added once checked, which with several threads is in no fixed order
	slice.stable_sort_by(
		c.info.entities[entity_count:],
		entity_source_order_less,
	)

	destroy_global_groups(&global_groups)

	init_preload(c)

	add_untyped_expressions(&c.info, &c.info.global_untyped)

	prev_context := c.builtin_ctx
	defer c.builtin_ctx = prev_context
	c.builtin_ctx.decl = make_decl_info(nil, nil)

	check_procedure_bodies(c)

	check_foreign_import_fullpaths(c)

	check_merge_queues_into_arrays(c)

	// Add "Basic" type information
	for i in 0 ..< int(Basic_COUNT) {
		t := &basic_types[i]
		if t.Basic.size > 0 && (t.Basic.flags & BasicFlag_LLVM) == 0 {
			if build_context.bedrock {
				if (t.Basic.flags & BasicFlag_Integer) != 0 && t.Basic.size == 16 {
					// disallow 128-bit integers
					continue
				}
			}

			add_type_info_type(&c.builtin_ctx, t)
		}
	}
	check_merge_queues_into_arrays(c)

	check_deferred_procedures(c)

	check_objc_context_provider_procedures(c)

	graph: EntityGraph
	generate_entity_dependency_graph_nodes(
		&graph,
		&c.info,
		permanent_allocator(),
	)

	cycle_checks: ThreadPoolChunks(^Entity)
	{
		// NOTE(bill): Since both only read what the procedure bodies left they can run alongside the stages below
		// and are waited for only before what changes that
		//
		// When started after the graph's nodes (which then have every thread)
		scope_usages: TaskGroup
		start_check_all_scope_usages(c, &scope_usages)
		thread_pool_start_chunks(
			&cycle_checks,
			raw_data(c.info.definitions),
			len(c.info.definitions),
			1024,
			proc(definitions: [^]^Entity, count: int) {
				check_for_type_and_inline_cycles(cast(^^Entity)definitions, count)
			},
		)

		// NOTE: after them, as it is waited for last, so they are taken first
		start_calculate_global_init_order(&graph, &c.info)

		thread_pool_wait(&scope_usages)

		generate_minimum_dependency_set(c, c.info.entry_point)
	}

	// Hashed alongside the stages below, as only the type info array reads the hashes
	type_info_types := make([dynamic]TypeInfoPair, heap_allocator())
	defer delete(type_info_types)
	per_thread_array_gather(&c.info.min_dep_type_info_queue, &type_info_types)
	type_info_hashes: ThreadPoolChunks(TypeInfoPair)
	thread_pool_start_chunks(
		&type_info_hashes,
		raw_data(type_info_types),
		len(type_info_types),
		128,
		proc(pairs: [^]TypeInfoPair, count: int) {
			hash_type_info_pairs(cast(^TypeInfoPair)pairs, count)
		},
	)

	check_min_dep_bodies_were_checked(c)

	// NOTE(laytan): has to be ran after generate_minimum_dependency_set,
	// because that collects the test procedures.
	check_test_procedures(c)

	thread_pool_wait_chunks(&cycle_checks)

	thread_pool_wait(&graph.tasks)

	check_merge_queues_into_arrays(c)
	thread_pool_wait()

	if build_context.build_mode == BuildMode_Executable &&
	   !build_context.no_entry_point &&
	   build_context.command_kind != Command_test {
		s := c.info.init_scope
		assert(s != nil)
		assert((sync.atomic_load(&s.flags) & ScopeFlag_Init) != 0)
		e := scope_lookup_current(s, string_interner_insert("main"))
		if e == nil {
			token: Token
			token.pos.file_id = 0
			token.pos.line = 1
			token.pos.column = 1
			if len(s.pkg.files) > 0 {
				f := s.pkg.files[0]
				token = f.first_token
			}

			error(token, "Undefined entry point procedure 'main'")
		}
	} else if build_context.build_mode == BuildMode_DynamicLibrary &&
	   build_context.no_entry_point {
		c.info.entry_point = nil
	}

	thread_pool_wait()
	assert(len(c.procs_to_check) == 0)
	assert(len(c.asm_templates_to_check) == 0)

	when DEBUG_CHECK_ALL_PROCEDURES {
		check_safety_all_procedures_for_unchecked(c)
	}

	debugf(
		"Total Procedure Bodies Checked: %d\n",
		sync.atomic_load_explicit(&total_bodies_checked, .Relaxed),
	)

	check_link_name_uses(c)

	package_names_are_unique := check_unique_package_names(c)

	check_merge_queues_into_arrays(c)
	assert(per_thread_array_count(&c.info.entity_queue) == 0)
	assert(per_thread_array_count(&c.info.definition_queue) == 0)

	{
		if (c.info.instrumentation_enter_entity != nil) !=
		   (c.info.instrumentation_exit_entity != nil) {
			e := c.info.instrumentation_enter_entity
			if e == nil {e = c.info.instrumentation_exit_entity}
			error(
				e.token,
				"Both @(instrumentation_enter) and @(instrumentation_exit) must be defined",
			)
		}
	}

	untyped := make([dynamic]UntypedExprInfo, heap_allocator())
	defer delete(untyped)
	per_thread_array_gather(&c.global_untyped_queue, &untyped)
	thread_pool_for_chunks(
		raw_data(untyped),
		len(untyped),
		512,
		proc(values: [^]UntypedExprInfo, count: int) {
			add_untyped_expression_values(cast(^UntypedExprInfo)values, count)
		},
	)

	{
		thread_pool_wait_chunks(&type_info_hashes)
		slice.stable_sort_by(type_info_types[:], proc(x, y: TypeInfoPair) -> bool {
			return x.hash < y.hash
		})

		// identical types collected through different `Type *`s are one entry
		unique_count := 0
		for i in 0 ..< len(type_info_types) {
			tt := type_info_types[i]
			exists := false
			for j := unique_count - 1;
			    j >= 0 && type_info_types[j].hash == tt.hash;
			    j -= 1 {
				if are_types_identical_unique_tuples(
					type_info_types[j].type,
					tt.type,
				) {
					exists = true
					break
				}
			}
			if !exists {
				type_info_types[unique_count] = tt
				unique_count += 1
			}
		}
		shim_alloc_assert(resize(&type_info_types, unique_count))

		table, err := make(
			[dynamic]TypeInfoPair,
			len(type_info_types) * 2 + 1,
			heap_allocator(),
		)
		shim_alloc_assert(err)
		c.info.type_info_types_hash_map = table
		map_reserve(&c.info.min_dep_type_info_index_map, len(type_info_types))

		hash_map_len := len(c.info.type_info_types_hash_map)
		for tt in type_info_types {
			index := type_info_table_home_index(tt.hash, hash_map_len)
			// NOTE(bill): no need for a sanity check since there
			// will always be enough space for the entries
			for {
				if index == 0 || c.info.type_info_types_hash_map[index].hash != 0 {
					index = (index + 1) % hash_map_len
					continue
				}
				break
			}
			c.info.type_info_types_hash_map[index] = tt

			exists := map_set_if_not_previously_exists(
				&c.info.min_dep_type_info_index_map,
				tt.hash,
				index,
			)
			// Because we've already written a nice error about a duplicate package declaration, skip this panic if the package names aren't unique.
			if package_names_are_unique && exists {
				for entry in c.info.min_dep_type_info_index_map.entries {
					if entry.key != tt.hash {
						continue
					}
					other := &c.info.type_info_types_hash_map[entry.value]
					if are_types_identical_unique_tuples(tt.type, other.type) {
						continue
					}
					t := temp_canonical_string(tt.type)
					o := temp_canonical_string(other.type)
					panic(
						fmt.tprintf(
							"%s (%s) %d vs %s (%s) %d",
							strings.to_string(type_to_string(tt.type, false)),
							strings.to_string(t),
							tt.hash,
							strings.to_string(type_to_string(other.type, false)),
							strings.to_string(o),
							other.hash,
						),
					)
				}
			}
		}

		assert(
			len(c.info.min_dep_type_info_index_map.entries) <= len(type_info_types),
		)
	}

	check_sort_init_and_fini_procedures(c)

	entry_point_called_outside_runtime := false
	if mpsc_count(&c.info.intrinsics_entry_point_usage) > 0 {
		node: ^Ast
		for mpsc_dequeue(&c.info.intrinsics_entry_point_usage, &node) {
			if node != nil && Ast_file(node).pkg.kind != Package_Runtime {
				entry_point_called_outside_runtime = true
				if c.info.entry_point == nil && !build_context.no_entry_point {
					error(
						node,
						"usage of intrinsics.__entry_point will be a no-op: the program does not define 'main'",
					)
				}
			}
		}
	}

	// NOTE(bill): The runtime does not call `main` when an Android library is loaded. Only a package calling
	// `intrinsics.__entry_point` does, such as `core:sys/android/native_app_glue` once its activity is created.
	if selected_subtarget == Subtarget_Android &&
	   c.info.entry_point != nil &&
	   !entry_point_called_outside_runtime {
		error(
			c.info.entry_point.token,
			"Nothing calls 'main' on Android: import \"core:sys/android/native_app_glue\" to run it, or remove it",
		)
	}

	// destroy_checker_info requires the queue to be empty.
	for mpsc_dequeue(&c.info.raddbg_type_views_queue, nil) {}

	entity_source_order_less :: proc(x, y: ^Entity) -> bool {
		return entity_source_order_cmp(x, y) < 0
	}
}

check_rtti_type_disallowed :: proc {
	check_rtti_type_disallowed_Token,
	check_rtti_type_disallowed_Ast,
}

check_vet_flags :: proc {
	check_vet_flags_CheckerContext,
	check_vet_flags_Ast,
}

check_feature_flags :: proc {
	check_feature_flags_CheckerContext,
	check_feature_flags_Entity,
}

type_info_index :: proc {
	type_info_index_TypeInfoPair,
	type_info_index_Type,
}

add_semantic_ident :: proc {
	add_semantic_ident_Token,
	add_semantic_ident_Ast,
}

add_entity_with_name :: proc {
	add_entity_with_name_CheckerContext,
	add_entity_with_name_CheckerInfo,
}

check_procedure_later :: proc {
	check_procedure_later_ProcInfo,
	check_procedure_later_AstFile,
}
