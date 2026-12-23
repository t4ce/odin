package checker

import "../host"
import "core:fmt"
import "core:strings"
import "core:sync"

in_global_entity_stage: bool // to tell the checks of the global stage from those during 'when' resolution
global_when_cycle_count: int
global_when_cycle_sources: int
global_decl_sources: [dynamic]^GlobalDeclSource
global_decl_sources_resolving: bool
global_decl_source_stack: [dynamic]GlobalDeclSourceFrame
global_placeholder_scopes: [dynamic]^Scope
global_decl_source_export_ctx: CheckerContext
global_decl_source_export_untyped: UntypedExprInfoMap
global_when_trial_count: int

global_import_stage_begin :: proc() -> u64 {return 0}
global_import_stage_end :: proc(part: GlobalImportStagePart, start: u64) {}
global_entity_timing_begin :: proc(
	e: ^Entity,
) -> GlobalEntityTimingFrame {return {}}
global_entity_timing_end :: proc(f: GlobalEntityTimingFrame, e: ^Entity) {}

// -1 when 'private' has a value that is not a string literal
syntactic_visibility :: proc(attributes: [dynamic]^Ast) -> i32 {
	for attr in attributes {
		if attr.kind != Ast_Attribute {continue}
		for elem in attr.Attribute.elems {
			if elem.kind == Ast_Ident &&
			   elem.Ident.token.string ==
				   "private" {return i32(EntityVisiblity_PrivateToPackage)}
			if elem.kind == Ast_FieldValue &&
			   elem.FieldValue.field.kind == Ast_Ident &&
			   elem.FieldValue.field.Ident.token.string == "private" {
				value := elem.FieldValue.value
				if value != nil &&
				   AstTypeAndValue_value(&value.tav).kind == ExactValue_String {
					return(
						i32(EntityVisiblity_PrivateToFile) if AstTypeAndValue_value(&value.tav).value_string == "file" else i32(EntityVisiblity_PrivateToPackage) \
					)
				}
				return -1
			}
		}
	}
	return i32(EntityVisiblity_Public)
}
has_syntactic_attribute :: proc(
	attributes: [dynamic]^Ast,
	name: string,
) -> bool {
	for attr in attributes {
		if attr.kind != Ast_Attribute {continue}
		for elem in attr.Attribute.elems {
			field := elem.FieldValue.field if elem.kind == Ast_FieldValue else elem
			if field.kind == Ast_Ident &&
			   field.Ident.token.string == name {return true}
		}
	}
	return false
}
add_placeholder :: proc(
	scan: ^GlobalDeclScan,
	s: ^Scope,
	name: InternedString,
	src: ^GlobalDeclSource,
) {
	if name.value == 0 || interned_string_is_blank(name) {return}
	if s.placeholders == nil {
		s.placeholders = permanent_alloc_item(MultiMap(u64, ^GlobalDeclSource))
		multi_map_init(s.placeholders)
		append(&scan.placeholder_scopes, s)
	}
	key := u64(name.value)
	for e := multi_map_find_first(s.placeholders, key);
	    e != nil;
	    e = multi_map_find_next(s.placeholders, e) {
		if e.value == src {return}
	}
	multi_map_insert(s.placeholders, key, src)
}
add_placeholders :: proc(
	scan: ^GlobalDeclScan,
	f: ^AstFile,
	scopes: u8,
	name: InternedString,
	src: ^GlobalDeclSource,
	decl: ^Ast,
	in_else: bool,
) {
	if name.value == 0 || interned_string_is_blank(name) {return}
	if src.names.allocator.procedure ==
	   nil {src.names = make([dynamic]GlobalDeclSourceName, heap_allocator())}
	if scopes & PlaceholderScope_File != 0 {
		add_placeholder(scan, f.scope, name, src)
		append(&src.names, GlobalDeclSourceName{name, f.scope, decl, in_else})
	}
	if scopes & PlaceholderScope_Pkg != 0 {
		add_placeholder(scan, f.pkg.scope, name, src)
		append(&src.names, GlobalDeclSourceName{name, f.pkg.scope, decl, in_else})
	}
}
add_global_decl_source :: proc(
	scan: ^GlobalDeclScan,
	node: ^Ast,
	f: ^AstFile,
	parent: ^GlobalDeclSource,
	in_else: bool,
) -> ^GlobalDeclSource {
	src := permanent_alloc_item(GlobalDeclSource)
	src.node = node
	src.file = f
	src.parent = parent
	src.in_else = in_else
	src.reachable = true
	src.state = EntityState_Unresolved
	append(&scan.sources, src)
	return src
}
scan_global_when_stmt :: proc(
	scan: ^GlobalDeclScan,
	f: ^AstFile,
	node: ^Ast,
	parent: ^GlobalDeclSource,
	in_else: bool,
	foreign_visibility: i32,
) {
	assert(node.kind == Ast_WhenStmt)
	ws := &node.WhenStmt
	src := add_global_decl_source(scan, node, f, parent, in_else)
	if ws.body != nil &&
	   ws.body.kind ==
		   Ast_BlockStmt {scan_global_decl_sources(scan, f, ws.body.BlockStmt.stmts, src, false, foreign_visibility)}
	if ws.else_stmt != nil {
		#partial switch ws.else_stmt.kind {
		case Ast_BlockStmt:
			scan_global_decl_sources(
				scan,
				f,
				ws.else_stmt.BlockStmt.stmts,
				src,
				true,
				foreign_visibility,
			)
		case Ast_WhenStmt:
			scan_global_when_stmt(
				scan,
				f,
				ws.else_stmt,
				src,
				true,
				foreign_visibility,
			)
		}
	}
}
scan_global_decl_sources :: proc(
	scan: ^GlobalDeclScan,
	f: ^AstFile,
	stmts: []^Ast,
	owner: ^GlobalDeclSource,
	in_else: bool,
	foreign_visibility: i32,
) {
	// NOTE(bill): `owner == nullptr` is the file scope itself, whose other declarations are already collected
	for decl in stmts {
		#partial switch decl.kind {
		case Ast_ValueDecl:
			vd := &decl.ValueDecl
			if owner == nil {break}
			visibility := syntactic_visibility(vd.attributes)
			if visibility ==
			   i32(EntityVisiblity_Public) {visibility = foreign_visibility}
			if visibility == i32(EntityVisiblity_Public) &&
			   (f.flags & AstFile_IsPrivateFile) !=
				   0 {visibility = i32(EntityVisiblity_PrivateToFile)}
			scopes: u8 = PlaceholderScope_Pkg
			if visibility ==
			   i32(
				   EntityVisiblity_PrivateToFile,
			   ) {scopes = PlaceholderScope_File} else if visibility < 0 {scopes = PlaceholderScope_File | PlaceholderScope_Pkg}
			for name in vd.names {if name.kind == Ast_Ident {add_placeholders(scan, f, scopes, name.Ident.interned, owner, decl, in_else)}}
		case Ast_ForeignImportDecl:
			fl := &decl.ForeignImportDecl
			if owner == nil {break}
			library_name := fl.library_name.string
			if len(library_name) == 0 &&
			   len(fl.fullpaths) !=
				   0 {library_name = path_to_entity_name(fl.library_name.string, fl.fullpaths[0])}
			if len(library_name) != 0 {
				scopes: u8 =
					PlaceholderScope_Pkg if has_syntactic_attribute(fl.attributes, "export") else PlaceholderScope_File
				add_placeholders(
					scan,
					f,
					scopes,
					string_interner_insert(library_name),
					owner,
					decl,
					in_else,
				)
			}
		case Ast_ForeignBlockDecl:
			fb := &decl.ForeignBlockDecl
			if owner == nil && is_foreign_block_collected_with_its_file(decl) {break}
			src := add_global_decl_source(scan, decl, f, owner, in_else)
			if fb.body != nil &&
			   fb.body.kind ==
				   Ast_BlockStmt {scan_global_decl_sources(scan, f, fb.body.BlockStmt.stmts, src, false, syntactic_visibility(fb.attributes))}
		case Ast_WhenStmt:
			scan_global_when_stmt(scan, f, decl, owner, in_else, foreign_visibility)
		case Ast_ExprStmt:
			es := &decl.ExprStmt
			if owner == nil &&
			   es.expr.kind == Ast_CallExpr &&
			   es.expr.CallExpr.proc_.kind == Ast_BasicDirective &&
			   (decl.state_flags & StateFlag_BeenHandled) == 0 {
				decl.state_flags |= StateFlag_BeenHandled
				append(&f.delayed_decls_queues[AstDelayQueue_Expr], es.expr)
			}
		}
	}
}
is_global_decl_source_in_when :: proc(src: ^GlobalDeclSource) -> bool {
	src := src
	for ; src != nil;
	    src = src.parent {if src.node.kind == Ast_WhenStmt {return true}}
	return false
}
global_decl_source_taken_stmts :: proc(src: ^GlobalDeclSource) -> []^Ast {
	if src.node.kind == Ast_ForeignBlockDecl {
		body := src.node.ForeignBlockDecl.body
		if body != nil && body.kind == Ast_BlockStmt {return body.BlockStmt.stmts}
		return nil
	}
	assert(src.node.kind == Ast_WhenStmt)
	ws := &src.node.WhenStmt
	if ws.determined_cond {
		if ws.body != nil &&
		   ws.body.kind == Ast_BlockStmt {return ws.body.BlockStmt.stmts}
	} else if ws.else_stmt != nil &&
	   ws.else_stmt.kind == Ast_BlockStmt {return ws.else_stmt.BlockStmt.stmts}
	return nil
}
collect_global_decl_source_stmts :: proc(ctx: ^CheckerContext, stmts: []^Ast) {
	f := ctx.file
	for decl in stmts {if decl.kind == Ast_ValueDecl {check_collect_value_decl(ctx, decl)}}
	check_export_entities_in_pkg(
		&global_decl_source_export_ctx,
		f.pkg,
		&global_decl_source_export_untyped,
	)
	// NOTE(bill): after the value declarations, as their attributes are evaluated
	for decl in stmts {
		#partial switch decl.kind {
		case Ast_ForeignImportDecl:
			check_add_foreign_import_decl(ctx, decl)
		case Ast_ExprStmt:
			es := &decl.ExprStmt
			if es.expr.kind == Ast_CallExpr &&
			   es.expr.CallExpr.proc_.kind == Ast_BasicDirective &&
			   (decl.state_flags & StateFlag_BeenHandled) == 0 {
				decl.state_flags |= StateFlag_BeenHandled
				append(&f.delayed_decls_queues[AstDelayQueue_Expr], es.expr)
			}
		}
	}
}
global_decl_source_token :: proc(src: ^GlobalDeclSource) -> Token {
	if src.node.kind == Ast_WhenStmt {return src.node.WhenStmt.token}
	return src.node.ForeignBlockDecl.token
}
report_global_decl_source_cycle :: proc(
	src: ^GlobalDeclSource,
	needed: InternedString,
) {
	if src.reported_cycle {return}
	src.reported_cycle = true
	start := 0
	for i := len(global_decl_source_stack) - 1; i >= 0; i -= 1 {
		if global_decl_source_stack[i].source == src {start = i; break}
	}
	begin_error_block()
	defer end_error_block()
	token := global_decl_source_token(src)
	error(
		token,
		"Cyclic dependency between global '%s' declarations",
		token.string,
	)
	for i := start; i < len(global_decl_source_stack); i += 1 {
		t := global_decl_source_token(global_decl_source_stack[i].source)
		name :=
			global_decl_source_stack[i].needs if i + 1 < len(global_decl_source_stack) else needed
		error_line(
			"\t'%s' at %s needs '%s', which may be declared by\n",
			t.string,
			token_pos_to_string(t.pos),
			string_interner_load_cstring(name),
		)
	}
	error_line("\t'%s' at %s\n", token.string, token_pos_to_string(token.pos))
}
resolve_global_decl_source_internal :: proc(
	src: ^GlobalDeclSource,
	needed: InternedString,
) {
	if src.state == EntityState_InProgress {
		report_global_decl_source_cycle(src, needed)
		return
	}
	if src.cycle != nil && !src.cycle.searched {
		search_global_when_cycle(src.cycle)
		if src.state == EntityState_Resolved {
			return
		}
	}

	foreign_block: ^GlobalDeclSource
	if src.parent != nil {
		parent := src.parent
		resolve_global_decl_source(parent, needed)
		if parent.state != EntityState_Resolved {
			return
		}
		reachable := parent.reachable
		if parent.node.kind == Ast_WhenStmt {
			reachable =
				reachable && parent.node.WhenStmt.determined_cond != src.in_else
		}
		if !reachable {
			src.reachable = false
			src.state = EntityState_Resolved
			return
		}
		for p := parent; p != nil; p = p.parent {
			if p.node.kind == Ast_ForeignBlockDecl {
				foreign_block = p
				break
			}
		}
	}

	src.state = EntityState_InProgress
	append(&global_decl_source_stack, GlobalDeclSourceFrame{src, {}})

	ctx: CheckerContext
	init_checker_context(
		&ctx,
		sync.atomic_load_explicit(&global_checker_ptr, .Relaxed),
	)
	untyped: UntypedExprInfoMap
	reset_checker_context(&ctx, src.file, &untyped)
	if foreign_block != nil {
		ctx.foreign_context = foreign_block.foreign_context
	}

	if src.node.kind == Ast_WhenStmt {
		ws := &src.node.WhenStmt
		fmt.assertf(
			src.node.kind == Ast_WhenStmt,
			"expected '%s' got '%s'",
			ast_strings[Ast_WhenStmt],
			ast_strings[src.node.kind],
		)
		if src.predetermined {
			ws.is_cond_determined = true
			ws.determined_cond = src.predetermined_cond
		} else {
			operand := Operand {
				mode = Addressing_Invalid,
			}
			check_expr(&ctx, &operand, ws.cond)
			if operand.mode != Addressing_Invalid && !is_type_boolean(operand.type) {
				error(ws.cond, "Non-boolean condition in 'when' statement")
			}
			if operand.mode != Addressing_Constant {
				error(ws.cond, "Non-constant condition in 'when' statement")
			}
			ws.is_cond_determined = true
			ws.determined_cond =
				operand.value.kind == ExactValue_Bool && operand.value.value_bool
		}

		if build_context.export_semantics_format != SemanticsFormat_Invalid {
			per_thread_array_add(
				&ctx.info.semantic_when_queue,
				SemanticWhen{ws, ws.determined_cond},
			)
		}

		if ws.body == nil || ws.body.kind != Ast_BlockStmt {
			error(ws.cond, "Invalid body for 'when' statement")
		} else if ws.else_stmt != nil &&
		   ws.else_stmt.kind != Ast_BlockStmt &&
		   ws.else_stmt.kind != Ast_WhenStmt {
			error(ws.else_stmt, "Invalid 'else' statement in 'when' statement")
		}
	} else {
		fb := &src.node.ForeignBlockDecl
		fmt.assertf(
			src.node.kind == Ast_ForeignBlockDecl,
			"expected '%s' got '%s'",
			ast_strings[Ast_ForeignBlockDecl],
			ast_strings[src.node.kind],
		)
		if fb.foreign_library.kind == Ast_Ident {
			ctx.foreign_context.curr_library = fb.foreign_library
		} else {
			error(
				fb.foreign_library,
				"Foreign block name must be an identifier or 'export'",
			)
			ctx.foreign_context.curr_library = nil
		}
		foreign_block_decl_attribute_ := DeclAttributeProc(
			foreign_block_decl_attribute,
		)
		check_decl_attributes(
			&ctx,
			fb.attributes,
			&foreign_block_decl_attribute_,
			nil,
		)
		src.foreign_context = ctx.foreign_context
	}

	// NOTE(bill): resolved before its declarations are collected, which evaluates the attributes of 'foreign import's
	src.state = EntityState_Resolved
	pop(&global_decl_source_stack)

	collect_global_decl_source_stmts(&ctx, global_decl_source_taken_stmts(src))

	add_untyped_expressions(ctx.info, &untyped)
	map_destroy(&untyped)
	destroy_checker_context(&ctx)
}
resolve_global_decl_source :: proc(
	src: ^GlobalDeclSource,
	needed: InternedString,
) {
	if src.state == EntityState_Resolved {return}
	trial := global_when_trial
	mute_depth := global_error_context.mute_depth
	global_when_trial = nil
	global_error_context.mute_depth = 0
	resolve_global_decl_source_internal(src, needed)
	global_when_trial = trial
	global_error_context.mute_depth = mute_depth
}
force_scope_placeholders :: proc(
	s: ^Scope,
	name: InternedString,
	hash: u32,
) -> ^Entity {
	if !global_decl_sources_resolving {
		return nil
	}
	m := s.placeholders
	forced := false
	for e := multi_map_find_first(m, u64(name.value));
	    e != nil;
	    e = multi_map_find_next(m, e) {
		src := e.value
		if global_when_trial != nil && src.cycle == global_when_trial.cycle {
			// NOTE: the trial's lookup decides what these declare
			continue
		}
		if src.state != EntityState_Resolved {
			if len(global_decl_source_stack) > 0 {
				global_decl_source_stack[len(global_decl_source_stack) - 1].needs =
					name
			}
			resolve_global_decl_source(src, name)
			forced = true
		}
	}
	if !forced {
		return nil
	}
	rw_mutex_shared_lock(&s.mutex)
	found := scope_map_get(&s.elements, name, hash)
	rw_mutex_shared_unlock(&s.mutex)
	return found
}
check_vet_when_shadowing_entity :: proc(e: ^Entity) {
	if e == nil || e.scope == nil || (sync.atomic_load(&e.scope.flags) & ScopeFlag_File) == 0 {
		return
	}
	name := entity_interned_name(e)
	hash := sync.atomic_load_explicit(&e.interned_name_hash, .Relaxed)
	outer := e.scope.parent
	if scope_map_get(&e.scope.elements, name, hash) != e {
		outer = outer.parent // in the package scope
	}
	if outer == nil {
		return
	}
	shadowed := scope_lookup(outer, name, hash)
	if shadowed == nil || shadowed == e {
		return
	}
	if shadowed.scope == builtin_pkg.scope {
		error(
			e.token,
			"Declaration of '%s' within a global 'when' shadows the builtin '%s'",
			e.token.string,
			e.token.string,
		)
	} else {
		error(
			e.token,
			"Declaration of '%s' within a global 'when' shadows the declaration at %s",
			e.token.string,
			token_pos_to_string(shadowed.token.pos),
		)
	}
}
check_vet_when_shadowing :: proc() {
	for src in global_decl_sources {
		if !src.reachable || src.state != EntityState_Resolved {
			continue
		}
		if (ast_file_vet_flags(src.file) & VetFlag_WhenShadowing) == 0 ||
		   !is_global_decl_source_in_when(src) {
			continue
		}
		for decl in global_decl_source_taken_stmts(src) {
			if decl.kind == Ast_ValueDecl {
				for name in decl.ValueDecl.names {
					if name.kind == Ast_Ident {
						check_vet_when_shadowing_entity(
							sync.atomic_load(&name.Ident.entity),
						)
					}
				}
			} else if decl.kind == Ast_ForeignImportDecl {
				token := decl.ForeignImportDecl.library_name
				name := string_interner_insert(token.string)
				for s := src.file.scope;
				    s != nil && s != builtin_pkg.scope;
				    s = s.parent {
					e := scope_map_get(&s.elements, name, interned_string_hash(name))
					if e != nil &&
					   e.kind == Entity_LibraryName &&
					   e.LibraryName.decl == decl {
						check_vet_when_shadowing_entity(e)
						break
					}
				}
			}
		}
	}
}
scan_global_decl_sources_worker_proc :: proc(data: rawptr) -> int {
	task := cast(^GlobalDeclScanTask)data
	for f in task.pkg.files {
		scan_global_decl_sources(
			task.scan,
			f,
			f.decls[:],
			nil,
			false,
			i32(EntityVisiblity_Public),
		)
	}
	return 0
}
start_global_decl_scans :: proc(
	c: ^Checker,
	group: ^TaskGroup,
) -> [dynamic]GlobalDeclScan {
	scans := make(
		[dynamic]GlobalDeclScan,
		len(c.parser.packages),
		allocator = heap_allocator(),
	)
	for pkg in c.parser.packages {
		scan := &scans[pkg.id - 1]
		scan.sources = make(
			[dynamic]^GlobalDeclSource,
			allocator = heap_allocator(),
		)
		scan.placeholder_scopes = make(
			[dynamic]^Scope,
			allocator = heap_allocator(),
		)
		task := permanent_alloc_item(GlobalDeclScanTask)
		task^ = {scan, pkg}
		thread_pool_add_task(group, scan_global_decl_sources_worker_proc, task)
	}
	return scans
}
resolve_global_decl_sources :: proc(
	c: ^Checker,
	package_order: [dynamic]^ImportGraphNode,
	scans: [dynamic]GlobalDeclScan,
) {
	scans := scans
	global_decl_sources = make(
		[dynamic]^GlobalDeclSource,
		allocator = heap_allocator(),
	)
	global_decl_source_stack = make(
		[dynamic]GlobalDeclSourceFrame,
		allocator = heap_allocator(),
	)
	global_placeholder_scopes = make(
		[dynamic]^Scope,
		allocator = heap_allocator(),
	)
	init_checker_context(&global_decl_source_export_ctx, c)
	defer destroy_checker_context(&global_decl_source_export_ctx)

	stage_start := global_import_stage_begin()
	for node in package_order {
		scan := &scans[node.pkg.id - 1]
		append(&global_decl_sources, ..scan.sources[:])
		append(&global_placeholder_scopes, ..scan.placeholder_scopes[:])
		delete(scan.sources)
		delete(scan.placeholder_scopes)
	}
	delete(scans)
	global_decl_sources_resolving = true
	find_global_when_cycles()
	global_import_stage_end(GlobalImportStage_Placeholders, stage_start)

	stage_start = global_import_stage_begin()
	for src in global_decl_sources {
		resolve_global_decl_source(src, {})
	}
	assert(len(global_decl_source_stack) == 0)

	for s in global_placeholder_scopes {
		multi_map_destroy(s.placeholders)
		s.placeholders = nil
	}
	clear(&global_placeholder_scopes)

	check_vet_when_shadowing()
	global_import_stage_end(GlobalImportStage_DeclSources, stage_start)

	map_destroy(&global_decl_source_export_untyped)
}
// Global entities are checked in groups: the strongly connected components of a dependency graph built
// from syntax, in dependency order. A group only names entities of its own or of finished groups, which
// `-internal-check-global-edges` verifies

// Iterative Tarjan; components are numbered so that every edge v->w has comp(w) <= comp(v)
global_graph_scc :: proc(
	node_count: i32,
	offsets: [dynamic]i32,
	targets: [dynamic]i32,
	comp_of_: ^[dynamic]i32,
) -> i32 {
	Frame :: struct {
		v:   i32,
		pos: i32,
	}
	index := make([dynamic]i32, int(node_count), allocator = heap_allocator())
	low := make([dynamic]i32, int(node_count), allocator = heap_allocator())
	on_stack := make(
		[dynamic]bool,
		int(node_count),
		allocator = heap_allocator(),
	)
	stack := make([dynamic]i32, 0, int(node_count), heap_allocator())
	frames := make([dynamic]Frame, 0, 64, heap_allocator())
	defer delete(index)
	defer delete(low)
	defer delete(on_stack)
	defer delete(stack)
	defer delete(frames)
	for v: i32 = 0; v < node_count; v += 1 {
		index[v] = -1
		low[v] = 0
		on_stack[v] = false
		comp_of_[v] = -1
	}
	counter: i32 = 0
	comp_count: i32 = 0
	for root: i32 = 0; root < node_count; root += 1 {
		if index[root] >= 0 {continue}
		index[root] = counter
		low[root] = counter
		counter += 1
		append(&stack, root)
		on_stack[root] = true
		append(&frames, Frame{root, 0})
		for len(frames) > 0 {
			top := &frames[len(frames) - 1]
			v := top.v
			if offsets[v] + top.pos < offsets[v + 1] {
				w := targets[offsets[v] + top.pos]
				top.pos += 1
				if index[w] < 0 {
					index[w] = counter
					low[w] = counter
					counter += 1
					append(&stack, w)
					on_stack[w] = true
					append(&frames, Frame{w, 0})
				} else if on_stack[w] {
					low[v] = min(low[v], index[w])
				}
				continue
			}
			if low[v] == index[v] {
				for {
					w := pop(&stack)
					on_stack[w] = false
					comp_of_[w] = comp_count
					if w == v {break}
				}
				comp_count += 1
			}
			pop(&frames)
			if len(frames) > 0 {
				u := frames[len(frames) - 1].v
				low[u] = min(low[u], low[v])
			}
		}
	}
	return comp_count
}
global_graph_csr :: proc(
	node_count: i32,
	edge_from: [dynamic]i32,
	edge_to: [dynamic]i32,
	offsets: ^[dynamic]i32,
	targets: ^[dynamic]i32,
) {
	offsets^ = make(
		[dynamic]i32,
		int(node_count + 1),
		allocator = heap_allocator(),
	)
	targets^ = make([dynamic]i32, len(edge_to), allocator = heap_allocator())
	for v: i32 = 0; v <= node_count; v += 1 {offsets[v] = 0}
	for from in edge_from {offsets[from + 1] += 1}
	for v: i32 = 0; v < node_count; v += 1 {offsets[v + 1] += offsets[v]}
	fill := make([dynamic]i32, len(offsets^), allocator = heap_allocator())
	copy(fill[:], offsets^[:])
	defer delete(fill)
	for i in 0 ..< len(edge_from) {
		j := fill[edge_from[i]]
		fill[edge_from[i]] += 1
		targets[j] = edge_to[i]
	}
}
global_graph_print_entity :: proc(e: ^Entity) {
	if e == nil {
		host.eprint("?")
		return
	}
	pkg := e.pkg.name if e.pkg != nil else "?"
	file := filename_without_directory(e.file.fullpath) if e.file != nil else "?"
	host.eprintf("%s.%s (%s:%d)", pkg, e.token.string, file, e.token.pos.line)
}
global_graph_lookup :: proc(
	w: ^GlobalGraphWalk,
	s: ^Scope,
	ident: ^Ast,
	parents: bool,
) -> ^Entity {
	name := ident.Ident.interned
	hash := ident.Ident.hash
	if w.hits ==
	   nil {return scope_lookup(s, name, hash) if parents else scope_lookup_current(s, name, hash)}
	s := s
	for ; s != nil; s = s.parent {
		e := scope_map_get(&s.elements, name, hash)
		if e != nil {return e}
		if s.placeholders != nil &&
		   multi_map_find_first(s.placeholders, u64(name.value)) !=
			   nil {append(w.hits, GlobalPlaceholderHit{s, name})}
		if !parents {break}
	}
	return nil
}
global_graph_walk_slice :: proc(w: ^GlobalGraphWalk, nodes: []^Ast) {
	for node in nodes {global_graph_walk(w, node)}
}
global_graph_add_ref :: proc(w: ^GlobalGraphWalk, e: ^Entity) {
	if e != nil {append(w.refs, e)}
}
// NOTE: names bound within the expression (parameters, fields, '$T') are also looked up globally, which at
// worst adds an edge; only the bodies of procedures and asm templates are skipped, as they are checked after this stage
global_graph_walk :: proc(w: ^GlobalGraphWalk, node: ^Ast) {

	if node == nil {
		return
	}
	#partial switch node.kind {
	case .Ast_Ident:
		global_graph_add_ref(w, global_graph_lookup(w, w.scope, node, true))

	case .Ast_SelectorExpr:
		expr := node.SelectorExpr.expr
		selector := node.SelectorExpr.selector
		if expr != nil && expr.kind == .Ast_Ident {
			e := global_graph_lookup(w, w.scope, expr, true)
			if e != nil &&
			   e.kind == .Entity_ImportName &&
			   selector != nil &&
			   selector.kind == .Ast_Ident {
				global_graph_add_ref(
					w,
					global_graph_lookup(w, e.ImportName.scope, selector, false),
				)
			} else {
				global_graph_add_ref(w, e)
			}
		} else {
			global_graph_walk(w, expr)
		}

	case .Ast_PolyType:
		global_graph_walk(w, node.PolyType.specialization)

	case .Ast_Ellipsis:
		global_graph_walk(w, node.Ellipsis.expr)

	case .Ast_ProcGroup:
		global_graph_walk_slice(w, node.ProcGroup.args)

	case .Ast_AsmGroup:
		global_graph_walk_slice(w, node.AsmGroup.args)

	case .Ast_ProcLit:
		global_graph_walk(w, node.ProcLit.type)
		global_graph_walk_slice(w, node.ProcLit.where_clauses)

	case .Ast_CompoundLit:
		global_graph_walk(w, node.CompoundLit.type)
		global_graph_walk_slice(w, node.CompoundLit.elems)
		global_graph_walk(w, node.CompoundLit.tag)

	case .Ast_TagExpr:
		global_graph_walk(w, node.TagExpr.expr)

	case .Ast_UnaryExpr:
		global_graph_walk(w, node.UnaryExpr.expr)

	case .Ast_BinaryExpr:
		global_graph_walk(w, node.BinaryExpr.left)
		global_graph_walk(w, node.BinaryExpr.right)

	case .Ast_ParenExpr:
		global_graph_walk(w, node.ParenExpr.expr)

	case .Ast_SelectorCallExpr:
		global_graph_walk(w, node.SelectorCallExpr.expr)
		global_graph_walk(w, node.SelectorCallExpr.call)

	case .Ast_IndexExpr:
		global_graph_walk(w, node.IndexExpr.expr)
		global_graph_walk(w, node.IndexExpr.index)

	case .Ast_MatrixIndexExpr:
		global_graph_walk(w, node.MatrixIndexExpr.expr)
		global_graph_walk(w, node.MatrixIndexExpr.row_index)
		global_graph_walk(w, node.MatrixIndexExpr.column_index)

	case .Ast_DerefExpr:
		global_graph_walk(w, node.DerefExpr.expr)

	case .Ast_SliceExpr:
		global_graph_walk(w, node.SliceExpr.expr)
		global_graph_walk(w, node.SliceExpr.low)
		global_graph_walk(w, node.SliceExpr.high)

	case .Ast_CallExpr:
		global_graph_walk(w, node.CallExpr.proc_)
		global_graph_walk_slice(w, node.CallExpr.args)

	case .Ast_FieldValue:
		global_graph_walk(w, node.FieldValue.field)
		global_graph_walk(w, node.FieldValue.value)

	case .Ast_EnumFieldValue:
		global_graph_walk(w, node.EnumFieldValue.value)

	case .Ast_TernaryIfExpr:
		global_graph_walk(w, node.TernaryIfExpr.x)
		global_graph_walk(w, node.TernaryIfExpr.cond)
		global_graph_walk(w, node.TernaryIfExpr.y)

	case .Ast_TernaryWhenExpr:
		global_graph_walk(w, node.TernaryWhenExpr.x)
		global_graph_walk(w, node.TernaryWhenExpr.cond)
		global_graph_walk(w, node.TernaryWhenExpr.y)

	case .Ast_OrElseExpr:
		global_graph_walk(w, node.OrElseExpr.x)
		global_graph_walk(w, node.OrElseExpr.y)

	case .Ast_OrReturnExpr:
		global_graph_walk(w, node.OrReturnExpr.expr)

	case .Ast_OrBranchExpr:
		global_graph_walk(w, node.OrBranchExpr.expr)

	case .Ast_TypeAssertion:
		global_graph_walk(w, node.TypeAssertion.expr)
		global_graph_walk(w, node.TypeAssertion.type)

	case .Ast_TypeCast:
		global_graph_walk(w, node.TypeCast.type)
		global_graph_walk(w, node.TypeCast.expr)

	case .Ast_AutoCast:
		global_graph_walk(w, node.AutoCast.expr)

	case .Ast_Field:
		global_graph_walk(w, node.Field.type)
		global_graph_walk(w, node.Field.default_value)

	case .Ast_BitFieldField:
		global_graph_walk(w, node.BitFieldField.type)
		global_graph_walk(w, node.BitFieldField.bit_size)

	case .Ast_FieldList:
		global_graph_walk_slice(w, node.FieldList.list)

	case .Ast_TypeidType:
		global_graph_walk(w, node.TypeidType.specialization)

	case .Ast_HelperType:
		global_graph_walk(w, node.HelperType.type)

	case .Ast_DistinctType:
		global_graph_walk(w, node.DistinctType.type)

	case .Ast_ProcType:
		global_graph_walk(w, node.ProcType.params)
		global_graph_walk(w, node.ProcType.results)

	case .Ast_RelativeType:
		global_graph_walk(w, node.RelativeType.tag)
		global_graph_walk(w, node.RelativeType.type)

	case .Ast_PointerType:
		global_graph_walk(w, node.PointerType.type)
		global_graph_walk(w, node.PointerType.tag)

	case .Ast_MultiPointerType:
		global_graph_walk(w, node.MultiPointerType.type)

	case .Ast_ArrayType:
		global_graph_walk(w, node.ArrayType.count)
		global_graph_walk(w, node.ArrayType.elem)
		global_graph_walk(w, node.ArrayType.tag)

	case .Ast_DynamicArrayType:
		global_graph_walk(w, node.DynamicArrayType.elem)
		global_graph_walk(w, node.DynamicArrayType.tag)

	case .Ast_FixedCapacityDynamicArrayType:
		global_graph_walk(w, node.FixedCapacityDynamicArrayType.elem)
		global_graph_walk(w, node.FixedCapacityDynamicArrayType.capacity)
		global_graph_walk(w, node.FixedCapacityDynamicArrayType.tag)

	case .Ast_StructType:
		global_graph_walk_slice(w, node.StructType.fields)
		global_graph_walk(w, node.StructType.polymorphic_params)
		global_graph_walk(w, node.StructType.align)
		global_graph_walk(w, node.StructType.min_field_align)
		global_graph_walk(w, node.StructType.max_field_align)
		global_graph_walk_slice(w, node.StructType.where_clauses)

	case .Ast_UnionType:
		global_graph_walk_slice(w, node.UnionType.variants)
		global_graph_walk(w, node.UnionType.polymorphic_params)
		global_graph_walk_slice(w, node.UnionType.where_clauses)

	case .Ast_EnumType:
		global_graph_walk(w, node.EnumType.base_type)
		for field in node.EnumType.fields {
			if field.kind == .Ast_EnumFieldValue {
				global_graph_walk(w, field.EnumFieldValue.value)
			}
		}

	case .Ast_BitSetType:
		global_graph_walk(w, node.BitSetType.elem)
		global_graph_walk(w, node.BitSetType.underlying)

	case .Ast_BitFieldType:
		global_graph_walk(w, node.BitFieldType.backing_type)
		global_graph_walk_slice(w, node.BitFieldType.fields)

	case .Ast_MapType:
		global_graph_walk(w, node.MapType.count)
		global_graph_walk(w, node.MapType.key)
		global_graph_walk(w, node.MapType.value)

	case .Ast_MatrixType:
		global_graph_walk(w, node.MatrixType.row_count)
		global_graph_walk(w, node.MatrixType.column_count)
		global_graph_walk(w, node.MatrixType.elem)

	case .Ast_AsmTemplate:
		// NOTE: like a procedure literal, the rest of it is checked after this stage, see `check_asm_template_body_later`
		global_graph_walk(w, node.AsmTemplate.signature)

	}

}
global_graph_walk_attribute_values :: proc(
	w: ^GlobalGraphWalk,
	attributes: [dynamic]^Ast,
) {
	for attr in attributes {
		if attr.kind != .Ast_Attribute {continue}
		for elem in attr.Attribute.elems {
			if elem.kind ==
			   .Ast_FieldValue {global_graph_walk(w, elem.FieldValue.value)}
		}
	}
}
global_graph_walk_entity :: proc(
	w: ^GlobalGraphWalk,
	e: ^Entity,
	d: ^DeclInfo,
) {
	w.scope = d.scope
	global_graph_walk(w, d.type_expr)
	global_graph_walk(w, d.init_expr)
	global_graph_walk_attribute_values(w, d.attributes)
	if e.kind ==
	   .Entity_Procedure {global_graph_walk(w, e.Procedure.foreign_library_ident)} else if e.kind == .Entity_Variable {global_graph_walk(w, e.Variable.foreign_library_ident)}
}
is_global_graph_node :: proc(e: ^Entity) -> bool {
	if sync.atomic_load(&e.state) == .EntityState_Resolved {return false}
	d := e.decl_info
	if d == nil ||
	   e.scope == nil ||
	   d.scope != e.scope ||
	   (sync.atomic_load(&e.scope.flags) & ScopeFlag_File) == 0 {return false}
	#partial switch e.kind {
	case .Entity_Constant,
	     .Entity_TypeName,
	     .Entity_Variable,
	     .Entity_Procedure,
	     .Entity_ProcGroup,
	     .Entity_AsmTemplate:
		return true
	}
	return false
}
global_graph_add_node :: proc(g: ^GlobalGroupGraph, e: ^Entity) -> i32 {
	if e.global_graph_node != 0 {return e.global_graph_node - 1}
	v := i32(len(g.nodes))
	e.global_graph_node = v + 1
	append(&g.nodes, e)
	return v
}
global_group_random :: proc(state: ^u64) -> u64 {
	state^ = state^ * 6364136223846793005 + 1442695040888963407
	return state^ >> 33
}
global_graph_walk_worker :: proc(data: rawptr) -> int {
	task := cast(^GlobalGraphWalkTask)data
	g := task.g
	refs := make([dynamic]^Entity, 0, 64, heap_allocator())
	defer delete(refs)
	w: GlobalGraphWalk
	w.refs = &refs
	// NOTE: in small batches taken by every task, as a few declarations take far longer than the rest
	BATCH_SIZE: i32 : 16
	for {
		lo := sync.atomic_add_explicit(task.next, BATCH_SIZE, .Relaxed)
		if lo >= task.node_count {break}
		hi := min(lo + BATCH_SIZE, task.node_count)
		for v := lo; v < hi; v += 1 {
			e := g.nodes[v]
			d := e.decl_info
			n := &task.walked[v]
			n.task = task.index
			n.targets_lo = i32(len(task.targets))
			n.refs_lo = i32(len(task.refs))
			clear(&refs)
			global_graph_walk_entity(&w, e, d)
			for r in refs {
				if r.global_graph_node !=
				   0 {append(&task.targets, r.global_graph_node - 1)} else if (sync.atomic_load(&r.flags) & EntityFlag_Lazy) != 0 {append(&task.refs, r)}
			}
			n.target_count = i32(len(task.targets)) - n.targets_lo
			n.ref_count = i32(len(task.refs)) - n.refs_lo
			n.shares_decl =
				v > 0 &&
				d.decl_node != nil &&
				g.nodes[v - 1].decl_info.decl_node == d.decl_node
		}
	}
	return 0
}
global_graph_fill_worker :: proc(data: rawptr) -> int {
	chunk := (^GlobalGraphFillChunk)(data)
	g := chunk.g
	for v := chunk.lo; v < chunk.hi; v += 1 {
		n := &chunk.walked[v]
		task := &chunk.tasks[n.task]
		dst := g.offsets[v]
		if n.shares_decl {
			g.targets[dst] = n.first_of_decl
			dst += 1
		}
		copy(
			g.targets[dst:dst + n.target_count],
			task.targets[n.targets_lo:n.targets_lo + n.target_count],
		)
		dst += n.target_count
		for i := n.refs_lo; i < n.refs_lo + n.ref_count; i += 1 {
			if task.ref_nodes[i] >= 0 {
				g.targets[dst] = task.ref_nodes[i]
				dst += 1
			}
		}
		if !n.shares_decl {
			for m := v + 1;
			    m < chunk.initial_count && chunk.walked[m].shares_decl;
			    m += 1 {
				g.targets[dst] = m
				dst += 1
			}
		}
	}
	return 0
}
global_graph_find_nodes_worker :: proc(data: rawptr) -> int {
	chunk := (^GlobalGraphNodesChunk)(data)
	for e in chunk.entities {
		if (sync.atomic_load(&e.flags) & EntityFlag_Lazy) == 0 && is_global_graph_node(e) {
			append(&chunk.nodes, e)
		}
	}
	return 0
}
global_graph_number_nodes_worker :: proc(data: rawptr) -> int {
	chunk := (^GlobalGraphNodesChunk)(data)
	for i in 0 ..< len(chunk.nodes) {
		e := chunk.nodes[i]
		v := chunk.first + i32(i)
		chunk.g.nodes[v] = e
		e.global_graph_node = v + 1
	}
	return 0
}
build_global_groups :: proc(c: ^Checker, g: ^GlobalGroupGraph) {
	NODE_CHUNK_SIZE :: 4096
	entity_count := len(c.info.entities)
	node_chunks := make(
		[dynamic]GlobalGraphNodesChunk,
		0,
		entity_count / NODE_CHUNK_SIZE + 1,
		heap_allocator(),
	)
	defer delete(node_chunks)
	for i := 0; i < entity_count; i += NODE_CHUNK_SIZE {
		entities := c.info.entities[i:min(i + NODE_CHUNK_SIZE, entity_count)]
		append(
			&node_chunks,
			GlobalGraphNodesChunk {
				g = g,
				entities = entities,
				nodes = make([dynamic]^Entity, 0, 0, heap_allocator()),
			},
		)
	}
	{
		group: TaskGroup
		for &chunk in node_chunks {
			thread_pool_add_task(&group, global_graph_find_nodes_worker, &chunk)
		}
		thread_pool_wait(&group)
	}
	found_count: i32
	for &chunk in node_chunks {
		chunk.first = found_count
		found_count += i32(len(chunk.nodes))
	}
	g.nodes = make(
		[dynamic]^Entity,
		int(found_count),
		entity_count,
		heap_allocator(),
	)
	{
		group: TaskGroup
		for &chunk in node_chunks {
			thread_pool_add_task(&group, global_graph_number_nodes_worker, &chunk)
		}
		thread_pool_wait(&group)
	}
	for &chunk in node_chunks {
		delete(chunk.nodes)
	}

	// NOTE: walked in parallel, as nothing writes to the scopes now
	initial_count := i32(len(g.nodes))
	task_count := max(build_context.thread_count, 1) + 1
	walked := make(
		[dynamic]GlobalGraphWalkNode,
		int(initial_count),
		heap_allocator(),
	)
	tasks := make([dynamic]GlobalGraphWalkTask, task_count, heap_allocator())
	defer delete(walked)
	defer delete(tasks)
	next_to_walk: i32
	any_refs := false
	{
		group: TaskGroup
		for i in 0 ..< task_count {
			task := &tasks[i]
			task^ = {}
			task.g = g
			task.walked = raw_data(walked)
			task.next = &next_to_walk
			task.node_count = initial_count
			task.index = i32(i)
			task.targets = make(
				[dynamic]i32,
				0,
				2 * int(initial_count) / task_count + 64,
				heap_allocator(),
			)
			task.refs = make([dynamic]^Entity, 0, 0, heap_allocator())
			thread_pool_add_task(&group, global_graph_walk_worker, task)
		}
		thread_pool_wait(&group)
		for &task in tasks {
			any_refs |= len(task.refs) != 0
		}
	}

	later_from := make([dynamic]i32, 0, 0, heap_allocator())
	later_to := make([dynamic]i32, 0, 0, heap_allocator())
	refs := make([dynamic]^Entity, 0, 64, heap_allocator())
	defer delete(later_from)
	defer delete(later_to)
	defer delete(refs)

	// NOTE: a lazy entity becomes a node once a node names it, which is decided in node order so its index does not
	// depend on the walk
	ref_node :: proc(g: ^GlobalGroupGraph, r: ^Entity) -> i32 {
		if r.global_graph_node != 0 {
			return r.global_graph_node - 1
		} else if (sync.atomic_load(&r.flags) & EntityFlag_Lazy) != 0 && is_global_graph_node(r) {
			return global_graph_add_node(g, r)
		}
		return -1
	}
	if any_refs {
		for &task in tasks {
			task.ref_nodes = make([dynamic]i32, len(task.refs), heap_allocator())
		}
		for v in 0 ..< initial_count {
			n := &walked[v]
			task := &tasks[n.task]
			for i := n.refs_lo; i < n.refs_lo + n.ref_count; i += 1 {
				task.ref_nodes[i] = ref_node(g, task.refs[i])
			}
		}
	}

	first_of_decl := initial_count - 1
	for first_of_decl > 0 && walked[first_of_decl].shares_decl {
		first_of_decl -= 1
	}
	w: GlobalGraphWalk
	w.refs = &refs
	for v := initial_count; v < i32(len(g.nodes)); v += 1 {
		e := g.nodes[v]
		d := e.decl_info
		if first_of_decl >= 0 &&
		   d.decl_node != nil &&
		   g.nodes[first_of_decl].decl_info.decl_node == d.decl_node {
			append(&later_from, v)
			append(&later_to, first_of_decl)
			append(&later_from, first_of_decl)
			append(&later_to, v)
		} else {
			first_of_decl = v
		}
		clear(&refs)
		global_graph_walk_entity(&w, e, d)
		for r in refs {
			target := ref_node(g, r)
			if target >= 0 {
				append(&later_from, v)
				append(&later_to, target)
			}
		}
	}

	node_count := i32(len(g.nodes))
	g.offsets = make([dynamic]i32, int(node_count + 1), heap_allocator())
	first: i32 = -1
	for v in 0 ..< initial_count {
		n := &walked[v]
		if !n.shares_decl {
			first = v
		}
		n.first_of_decl = first
		count := n.target_count
		for i := n.refs_lo; i < n.refs_lo + n.ref_count; i += 1 {
			count += i32(tasks[n.task].ref_nodes[i] >= 0)
		}
		if n.shares_decl {
			count += 1
			g.offsets[first + 1] += 1
		}
		g.offsets[v + 1] += count
	}
	for from in later_from {
		g.offsets[from + 1] += 1
	}
	for v in 0 ..< node_count {
		g.offsets[v + 1] += g.offsets[v]
	}
	g.targets = make([dynamic]i32, int(g.offsets[node_count]), heap_allocator())
	{
		group: TaskGroup
		fill_chunks := make(
			[dynamic]GlobalGraphFillChunk,
			task_count,
			heap_allocator(),
		)
		defer delete(fill_chunks)
		per_chunk := i32((int(initial_count) + task_count - 1) / task_count)
		for i in 0 ..< task_count {
			chunk := &fill_chunks[i]
			chunk.g = g
			chunk.walked = raw_data(walked)
			chunk.tasks = raw_data(tasks)
			chunk.lo = min(i32(i) * per_chunk, initial_count)
			chunk.hi = min(chunk.lo + per_chunk, initial_count)
			chunk.initial_count = initial_count
			thread_pool_add_task(&group, global_graph_fill_worker, chunk)
		}
		thread_pool_wait(&group)
	}
	if len(later_from) > 0 {
		// NOTE: after each node's other edges and in their order, so filled backwards from the end of its edges
		cursor := make([dynamic]i32, int(node_count), heap_allocator())
		defer delete(cursor)
		for v in 0 ..< node_count {
			cursor[v] = g.offsets[v + 1]
		}
		for i := len(later_from) - 1; i >= 0; i -= 1 {
			to := later_to[i]
			cursor[later_from[i]] -= 1
			g.targets[cursor[later_from[i]]] = to
		}
	}
	for &task in tasks {
		delete(task.targets)
		delete(task.refs)
		delete(task.ref_nodes)
	}

	g.group_of = make([dynamic]i32, int(node_count), heap_allocator())
	group_count := global_graph_scc(
		node_count,
		g.offsets,
		g.targets,
		&g.group_of,
	)

	g.groups = make([dynamic]GlobalGroup, int(group_count), heap_allocator())
	g.members = make([dynamic]i32, int(node_count), heap_allocator())
	for gi in 0 ..< group_count {
		g.groups[gi].start = 0
		g.groups[gi].count = 0
		sync.atomic_store(&g.groups[gi].done, false)
	}
	for v in 0 ..< node_count {
		g.groups[g.group_of[v]].count += 1
	}
	start: i32
	for gi in 0 ..< group_count {
		g.groups[gi].start = start
		start += g.groups[gi].count
		g.groups[gi].count = 0
	}
	// NOTE: in source order, as `c->info.entities` is sorted; lazy nodes come last, but are not checked here
	for v in 0 ..< node_count {
		group := &g.groups[g.group_of[v]]
		member := group.start + group.count
		group.count += 1
		g.members[member] = v
	}
}
// Called when `e` starts being checked: it must be in the current group or a finished one
global_group_check_edge :: proc(ctx: ^CheckerContext, e: ^Entity) {
	g := &global_groups
	if !g.active {
		return
	}
	v := e.global_graph_node - 1
	if v < 0 {
		if !is_global_graph_node(e) {
			return
		}
	} else {
		gi := g.group_of[v]
		if &g.groups[gi] == global_group_context.group ||
		   sync.atomic_load(&g.groups[gi].done) {
			return
		}
	}

	sync.atomic_add(&g.missing_edges, 1)
	if build_context.internal_check_global_edges {
		by := sync.atomic_load(&ctx.decl.entity) if ctx.decl != nil else nil
		host.eprint("Missing global dependency: ")
		global_graph_print_entity(by)
		host.eprint(" needs ")
		global_graph_print_entity(e)
		host.eprint(", which is not in the graph" if v < 0 else "")
		if global_group_context.entity != by {
			host.eprint(", while checking ")
			global_graph_print_entity(global_group_context.entity)
		}
		host.eprint("\n")
	}
}
// NOTE: members in a fixed order, as which member of a cycle is entered first can decide whether it checks,
// e.g. an enum whose values are `union_variant_index`es of a union with pointers back to it
// NOTE: a group's untyped expressions and '#soa' types are its own, so it touches no shared queue meanwhile
check_global_group :: proc(c: ^Checker, g: ^GlobalGroupGraph, gi: i32) {
	group := &g.groups[gi]
	members := g.members[group.start:]

	untyped: UntypedExprInfoMap
	soa_types := make([dynamic]^Type, 0, 0, heap_allocator())
	global_group_context.soa_types = &soa_types

	global_group_context.group = group
	for k in 0 ..< group.count {
		e := g.nodes[members[k]]
		if (sync.atomic_load(&e.flags) & EntityFlag_Lazy) != 0 {
			// NOTE: only checked when something uses it; the group orders it after what it names
			continue
		}
		global_group_context.entity = e
		timing_frame := global_entity_timing_begin(e)
		check_single_global_entity(c, e, e.decl_info, &untyped)
		if e.type != nil && is_type_typed(e.type) {
			for t in soa_types {
				complete_soa_type(c, t, false)
			}
			clear(&soa_types)

			_ = type_size_of(e.type)
			_ = type_align_of(e.type)
		}
		global_entity_timing_end(timing_frame, e)
	}
	for t in soa_types {
		complete_soa_type(c, t, false)
	}
	global_group_context.soa_types = nil
	delete(soa_types)

	add_untyped_expressions(&c.info, &untyped)
	map_destroy(&untyped)

	sync.atomic_store(&group.done, true)
	global_group_context.group = nil
	global_group_context.entity = nil
}
build_global_group_dependents :: proc(g: ^GlobalGroupGraph) {
	group_count := i32(len(g.groups))
	edge_from := make([dynamic]i32, 0, int(group_count), heap_allocator())
	edge_to := make([dynamic]i32, 0, int(group_count), heap_allocator())
	seen := make([dynamic]i32, int(group_count), heap_allocator())
	defer delete(edge_from)
	defer delete(edge_to)
	defer delete(seen)

	g.pending = raw_data(make([]i32, int(group_count), heap_allocator()))
	for gi in 0 ..< group_count {
		seen[gi] = -1
		sync.atomic_store(&g.pending[gi], 0)
	}
	for gi in 0 ..< group_count {
		group := &g.groups[gi]
		for k in 0 ..< group.count {
			v := g.members[group.start + k]
			for i := g.offsets[v]; i < g.offsets[v + 1]; i += 1 {
				dep := g.group_of[g.targets[i]]
				if dep != gi && seen[dep] != gi {
					seen[dep] = gi
					append(&edge_from, dep)
					append(&edge_to, gi)
					sync.atomic_add(&g.pending[gi], 1)
				}
			}
		}
	}
	global_graph_csr(
		group_count,
		edge_from,
		edge_to,
		&g.dependent_offsets,
		&g.dependents,
	)
}
check_global_group_worker :: proc(data: rawptr) -> int {
	check_global_group_and_release(&global_groups, i32(int(uintptr(data))), nil)
	return 0
}
check_global_group_and_release :: proc(
	g: ^GlobalGroupGraph,
	gi: i32,
	ready: ^[dynamic]i32,
) {
	check_global_group(g.checker, g, gi)
	for i := g.dependent_offsets[gi]; i < g.dependent_offsets[gi + 1]; i += 1 {
		next := g.dependents[i]
		if sync.atomic_sub(&g.pending[next], 1) == 1 {
			if ready != nil {
				append(ready, next)
			} else {
				thread_pool_add_task(
					check_global_group_worker,
					rawptr(uintptr(int(next))),
				)
			}
		}
	}
}
check_global_groups :: proc(c: ^Checker, g: ^GlobalGroupGraph) {
	group_count := i32(len(g.groups))
	seed := build_context.internal_shuffle_global_entities
	g.checker = c

	if seed == 0 &&
	   (build_context.thread_count <= 1 || build_context.no_threaded_checker) {
		for gi: i32 = 0; gi < group_count; gi += 1 {
			check_global_group(c, g, gi)
		}
		return
	}

	build_global_group_dependents(g)

	// NOTE: all found before any is checked, as checking one releases others
	ready := make([dynamic]i32, 0, group_count, heap_allocator())
	defer delete(ready)
	for gi: i32 = 0; gi < group_count; gi += 1 {
		if sync.atomic_load(&g.pending[gi]) == 0 {
			append(&ready, gi)
		}
	}

	if seed == 0 {
		for gi in ready {
			thread_pool_add_task(check_global_group_worker, rawptr(uintptr(gi)))
		}
		thread_pool_wait()
	} else {
		state := seed
		for len(ready) > 0 {
			i := int(global_group_random(&state) % u64(len(ready)))
			gi := ready[i]
			ready[i] = ready[len(ready) - 1]
			pop(&ready)
			check_global_group_and_release(g, gi, &ready)
		}
	}

	for gi: i32 = 0; gi < group_count; gi += 1 {
		assert(sync.atomic_load(&g.groups[gi].done))
	}
}
destroy_global_groups :: proc(g: ^GlobalGroupGraph) {
	delete(g.nodes)
	g.nodes = {}
	delete(g.offsets)
	g.offsets = {}
	delete(g.targets)
	g.targets = {}
	delete(g.group_of)
	g.group_of = {}
	delete(g.groups)
	g.groups = {}
	delete(g.members)
	g.members = {}
	delete(g.dependent_offsets)
	g.dependent_offsets = {}
	delete(g.dependents)
	g.dependents = {}
	if g.pending != nil {
		free(g.pending, heap_allocator())
		g.pending = nil
	}
}
check_all_global_entities :: proc(c: ^Checker) {
	sync.atomic_store_explicit(&in_global_entity_stage, true, .Relaxed)

	// NOTE(bill): the runtime types the checker looks up by name rather than through a declaration
	init_preload(c)
	{
		hash: u32
		name := string_interner_insert("Load_Directory_File", 0, &hash)
		if scope_lookup_current(c.info.runtime_package.scope, name, hash) != nil {
			init_core_load_directory_file(c)
		}
	}

	t: ^Type
	for mpsc_dequeue(&c.soa_types_to_complete, &t) {
		complete_soa_type(c, t, false)
	}

	g := &global_groups
	build_global_groups(c, g)

	g.active = true
	check_global_groups(c, g)
	g.active = false

	if build_context.internal_check_global_edges &&
	   sync.atomic_load(&g.missing_edges) > 0 {
		host.eprintf(
			"%d missing global dependencies\n",
			sync.atomic_load(&g.missing_edges),
		)
		host.api->exit(1)
	}

	sync.atomic_store_explicit(&in_global_entity_stage, false, .Relaxed)
}
// NOTE(bill, 2026-10-01)
//
// Cycles of global 'when's: a 'when' whose condition may need what its own branch declares,
// directly or through other 'when's. Found from syntax before anything is resolved: the nodes
// are the 'when's and 'foreign' blocks, the declarations in their branches, and the global
// entities their conditions reach.
//
// Each cycle is decided by trying every choice of its branches; exactly one choice must be consistent
find_global_when_cycles :: proc() {
	nodes := make(
		[dynamic]GlobalWhenNode,
		0,
		len(global_decl_sources),
		heap_allocator(),
	)
	edge_from := make(
		[dynamic]i32,
		0,
		len(global_decl_sources),
		heap_allocator(),
	)
	edge_to := make([dynamic]i32, 0, len(global_decl_sources), heap_allocator())
	refs := make([dynamic]^Entity, 0, 64, heap_allocator())
	hits := make([dynamic]GlobalPlaceholderHit, 0, 16, heap_allocator())
	defer delete(nodes)
	defer delete(edge_from)
	defer delete(edge_to)
	defer delete(refs)
	defer delete(hits)

	node_of: PtrMap(rawptr, i32)
	map_init(&node_of, 2 * len(global_decl_sources))
	defer map_destroy(&node_of)

	add_node :: proc(
		node_of: ^PtrMap(rawptr, i32),
		nodes: ^[dynamic]GlobalWhenNode,
		key: rawptr,
		node: GlobalWhenNode,
	) -> i32 {
		found := map_get(node_of, key)
		if found != nil {
			return found^
		}
		v := i32(len(nodes^))
		map_set(node_of, key, v)
		append(nodes, node)
		return v
	}
	add_edge :: proc(edge_from, edge_to: ^[dynamic]i32, from, to: i32) {
		append(edge_from, from)
		append(edge_to, to)
	}

	for src in global_decl_sources {
		add_node(
			&node_of,
			&nodes,
			src,
			GlobalWhenNode{kind = GlobalWhenNode_Source, source = src},
		)
	}

	w: GlobalGraphWalk
	w.refs = &refs
	w.hits = &hits
	for v: i32 = 0; int(v) < len(nodes); v += 1 {
		node := nodes[v]
		clear(&refs)
		clear(&hits)
		switch node.kind {
		case GlobalWhenNode_Source:
			w.scope = node.source.file.scope
			if node.source.node.kind == Ast_WhenStmt {
				global_graph_walk(&w, node.source.node.WhenStmt.cond)
			} else {
				global_graph_walk_attribute_values(
					&w,
					node.source.node.ForeignBlockDecl.attributes,
				)
			}
			if node.source.parent != nil {
				add_edge(
					&edge_from,
					&edge_to,
					v,
					map_get(&node_of, rawptr(node.source.parent))^,
				)
			}
		case GlobalWhenNode_Decl:
			w.scope = node.source.file.scope
			if node.decl.kind == Ast_ValueDecl {
				global_graph_walk(&w, node.decl.ValueDecl.type)
				global_graph_walk_slice(&w, node.decl.ValueDecl.values)
				global_graph_walk_attribute_values(&w, node.decl.ValueDecl.attributes)
			} else if node.decl.kind == Ast_ForeignImportDecl {
				global_graph_walk_attribute_values(
					&w,
					node.decl.ForeignImportDecl.attributes,
				)
			}
			add_edge(
				&edge_from,
				&edge_to,
				v,
				map_get(&node_of, rawptr(node.source))^,
			)
		case GlobalWhenNode_Entity:
			global_graph_walk_entity(&w, node.entity, node.entity.decl_info)
		}

		for e in refs {
			if e.decl_info != nil &&
			   e.scope != nil &&
			   (sync.atomic_load(&e.scope.flags) & ScopeFlag_File) != 0 {
				add_edge(
					&edge_from,
					&edge_to,
					v,
					add_node(
						&node_of,
						&nodes,
						e,
						GlobalWhenNode{kind = GlobalWhenNode_Entity, entity = e},
					),
				)
			}
		}

		// NOTE(bill):: a name that may be declared by a 'when' depends on its declarations there, and on that 'when'
		for &hit in hits {
			m := hit.scope.placeholders
			for entry := multi_map_find_first(m, u64(hit.name.value));
			    entry != nil;
			    entry = multi_map_find_next(m, entry) {
				src := entry.value
				for &n in src.names {
					if n.name == hit.name && n.scope == hit.scope {
						add_edge(
							&edge_from,
							&edge_to,
							v,
							add_node(
								&node_of,
								&nodes,
								n.decl,
								GlobalWhenNode {
									kind = GlobalWhenNode_Decl,
									source = src,
									decl = n.decl,
								},
							),
						)
					}
				}
			}
		}
	}

	node_count := i32(len(nodes))
	offsets: [dynamic]i32
	targets: [dynamic]i32
	defer delete(offsets)
	defer delete(targets)

	global_graph_csr(node_count, edge_from, edge_to, &offsets, &targets)
	comp_of := make([dynamic]i32, node_count, heap_allocator())
	defer delete(comp_of)

	comp_count := global_graph_scc(node_count, offsets, targets, &comp_of)

	comp_size := make([dynamic]i32, comp_count, heap_allocator())
	comp_cycle := make([dynamic]^GlobalWhenCycle, comp_count, heap_allocator())
	defer delete(comp_size)
	defer delete(comp_cycle)

	for ci: i32 = 0; ci < comp_count; ci += 1 {
		comp_size[ci] = 0
		comp_cycle[ci] = nil
	}
	for v: i32 = 0; v < node_count; v += 1 {
		comp_size[comp_of[v]] += 1
	}
	is_cyclic :: proc(
		comp_size, comp_of, offsets, targets: [dynamic]i32,
		v: i32,
	) -> bool {
		if comp_size[comp_of[v]] > 1 {
			return true
		}
		for i := offsets[v]; i < offsets[v + 1]; i += 1 {
			if targets[i] == v {
				return true
			}
		}
		return false
	}

	// NOTE: sources are the first nodes, in source order
	for v: i32 = 0; int(v) < len(global_decl_sources); v += 1 {
		if !is_cyclic(comp_size, comp_of, offsets, targets, v) {
			continue
		}
		cycle := &comp_cycle[comp_of[v]]
		if cycle^ == nil {
			cycle^ = permanent_alloc_item(GlobalWhenCycle)
			cycle^.sources = make([dynamic]^GlobalDeclSource, 0, 8, heap_allocator())
			ptr_set_init(&cycle^.decls)
			global_when_cycle_count += 1
		}
		src := nodes[v].source
		src.cycle = cycle^
		src.cycle_index = i32(len(cycle^.sources))
		append(&cycle^.sources, src)
		global_when_cycle_sources += 1
	}
	for v: i32 = 0; v < node_count; v += 1 {
		cycle := comp_cycle[comp_of[v]]
		if cycle == nil {
			continue
		}
		if nodes[v].kind == GlobalWhenNode_Decl {
			ptr_set_add(&cycle.decls, nodes[v].decl)
		} else if nodes[v].kind == GlobalWhenNode_Entity &&
		   nodes[v].entity.decl_info.decl_node != nil {
			ptr_set_add(&cycle.decls, nodes[v].entity.decl_info.decl_node)
		}
	}
}
global_decl_source_foreign_context :: proc(
	src: ^GlobalDeclSource,
) -> ForeignContext {
	for p := src; p != nil; p = p.parent {
		if p.node.kind == Ast_ForeignBlockDecl {
			return p.foreign_context
		}
	}
	return {}
}
// Scratch entities for a declaration, made as `check_collect_value_decl` would but put nowhere
global_when_trial_entity :: proc(
	t: ^GlobalWhenTrial,
	decl: ^Ast,
	file: ^AstFile,
	foreign_context: ForeignContext,
	name: InternedString,
) -> ^Entity {
	found := map_get(&t.decl_entities, decl)
	entities := found^ if found != nil else nil
	if entities == nil {
		entities = new([dynamic]^Entity, heap_allocator())
		entities^ = make([dynamic]^Entity, 0, 8, heap_allocator())
		map_set(&t.decl_entities, decl, entities)
		if decl.kind != Ast_ValueDecl {
			t.unsupported = true
			return nil
		}
		ctx: CheckerContext
		init_checker_context(
			&ctx,
			sync.atomic_load_explicit(&global_checker_ptr, .Relaxed),
		)
		untyped: UntypedExprInfoMap
		reset_checker_context(&ctx, file, &untyped)
		ctx.decl = make_decl_info(file.scope, nil) // not a child of the package's
		ctx.foreign_context = foreign_context
		ctx.trial_entities = entities
		clone := clone_ast(decl)
		clone.state_flags &~= StateFlag_BeenHandled
		check_collect_value_decl(&ctx, clone)
		map_destroy(&untyped)
		destroy_checker_context(&ctx)
		for e in entities^ {
			ptr_set_add(&t.scratch, e)
		}
	}
	for e in entities^ {
		if entity_interned_name(e) == name {
			return e
		}
	}
	t.unsupported = true
	return nil
}
// Every scope lookup during a trial: `found` is what the scope itself holds
global_when_trial_lookup :: proc(
	s: ^Scope,
	name: InternedString,
	hash: u32,
	found: ^Entity,
) -> ^Entity {
	t := global_when_trial
	cycle := t.cycle
	if found != nil {
		d := found.decl_info
		if d == nil ||
		   d.decl_node == nil ||
		   !ptr_set_exists(&cycle.decls, d.decl_node) ||
		   ptr_set_exists(&t.scratch, found) {
			return found
		}
		if t.real_depth > 0 {
			t.broken = true
			return found
		}
		if (found.kind == EntityKind.Entity_Procedure &&
			   found.Procedure.is_foreign) ||
		   (found.kind == EntityKind.Entity_Variable &&
				   found.Variable.is_foreign) {
			t.unsupported = true
			return found
		}
		copy := global_when_trial_entity(t, d.decl_node, found.file, {}, name)
		return copy if copy != nil else found
	}
	if s.placeholders == nil {
		return nil
	}
	m := s.placeholders
	for entry := multi_map_find_first(m, u64(name.value));
	    entry != nil;
	    entry = multi_map_find_next(m, entry) {
		src := entry.value
		if src.cycle != cycle {
			continue
		}
		if t.real_depth > 0 {
			t.broken = true
			return nil
		}
		bit := u32(1) << u32(src.cycle_index)
		if (t.reachable & bit) == 0 {
			continue
		}
		in_else := (t.mask & bit) == 0
		for &n in src.names {
			if n.name == name && n.scope == s && n.in_else == in_else {
				// NOTE(bill): the branches around it are needed too
				for p := src; p != nil && p.cycle == cycle; p = p.parent {
					t.used |= u32(1) << u32(p.cycle_index)
				}
				return global_when_trial_entity(
					t,
					n.decl,
					src.file,
					global_decl_source_foreign_context(src),
					name,
				)
			}
		}
	}
	return nil
}
// An entity outside the trial is checked for real, with errors shown; a scratch procedure is not checked,
// as its body would be queued
global_when_trial_begin_entity :: proc(
	e: ^Entity,
	scope: ^GlobalWhenTrialEntityScope,
) -> bool {
	t := global_when_trial
	scope^ = {}
	if ptr_set_exists(&t.scratch, e) {
		if e.kind == EntityKind.Entity_Procedure ||
		   e.kind == EntityKind.Entity_AsmTemplate {
			t.unsupported = true
			e.type = t_invalid
			sync.atomic_store(&e.state, EntityState_Resolved)
			return false
		}
		return true
	}
	scope.trial = t
	scope.mute_depth = global_error_context.mute_depth
	global_error_context.mute_depth = 0
	t.real_depth += 1
	return true
}
global_when_trial_end_entity :: proc(scope: ^GlobalWhenTrialEntityScope) {
	if scope.trial != nil {
		scope.trial.real_depth -= 1
		global_error_context.mute_depth = scope.mute_depth
	}
}
try_global_when_choice :: proc(
	cycle: ^GlobalWhenCycle,
	mask: u32,
	reachable: u32,
) -> GlobalWhenTrialResult {
	res: GlobalWhenTrialResult
	k := i32(len(cycle.sources))
	used: [32]u32

	for i: i32 = 0; i < k; i += 1 {
		if (reachable & (u32(1) << u32(i))) == 0 {
			continue
		}
		src := cycle.sources[i]
		assert(src.node.kind == Ast_WhenStmt)
		ws := &src.node.WhenStmt

		t: GlobalWhenTrial
		t.cycle = cycle
		t.mask = mask
		t.reachable = reachable

		map_init(&t.decl_entities)
		defer {
			for entry in t.decl_entities.entries {
				delete(entry.value^)
				free(entry.value, heap_allocator())
			}
			map_destroy(&t.decl_entities)
		}

		ptr_set_init(&t.scratch)
		defer ptr_set_destroy(&t.scratch)

		ctx: CheckerContext
		init_checker_context(
			&ctx,
			sync.atomic_load_explicit(&global_checker_ptr, .Relaxed),
		)
		defer destroy_checker_context(&ctx)

		untyped: UntypedExprInfoMap
		defer map_destroy(&untyped)

		reset_checker_context(&ctx, src.file, &untyped)
		// so no dependency is recorded
		ctx.decl = make_decl_info(src.file.scope, nil)
		ctx.foreign_context = global_decl_source_foreign_context(src)

		prev := global_when_trial
		global_when_trial = &t

		cond := clone_ast(ws.cond)
		muted := error_mute_count()
		begin_error_mute()

		o: Operand
		check_expr(&ctx, &o, cond)
		end_error_mute()
		global_when_trial = prev
		global_when_trial_count += 1

		ok :=
			error_mute_count() == muted &&
			o.mode == Addressing_Constant &&
			o.value.kind == ExactValue_Bool
		used[i] = t.used
		res.unsupported = t.unsupported
		res.broken = t.broken

		if res.unsupported || res.broken {
			return res
		}
		if !ok || o.value.value_bool != ((mask & (u32(1) << u32(i))) != 0) {
			res.failure =
				ok ? GlobalWhenFailure_Disagrees : GlobalWhenFailure_Invalid
			res.source = i
			res.value = ok && o.value.value_bool
			return res
		}
	}

	// NOTE: the chosen branches must be decidable in some order, each from earlier ones
	decided: u32
	for {
		progress := false
		for i: i32 = 0; i < k; i += 1 {
			bit := u32(1) << u32(i)
			if (reachable & bit) != 0 &&
			   (decided & bit) == 0 &&
			   (used[i] &~ decided) == 0 {
				decided |= bit
				progress = true
			}
		}
		if !progress {
			break
		}
	}
	if decided != reachable {
		res.failure = GlobalWhenFailure_OwnBranch
	}
	return res
}
global_when_cycle_reachable :: proc(
	cycle: ^GlobalWhenCycle,
	mask: u32,
	unreachable: u32,
) -> u32 {
	reachable: u32 = 0
	for i in 0 ..< len(cycle.sources) {
		src := cycle.sources[i]
		p := src.parent
		r := (unreachable & (u32(1) << uint(i))) == 0
		// NOTE(bill): a parent outside the cycle has no parent in it and its parents come first in source order
		if r && p != nil && p.cycle == cycle {
			pb := u32(1) << u32(p.cycle_index)
			r = (reachable & pb) != 0
			if p.node.kind == Ast_WhenStmt {
				r = r && ((mask & pb) != 0) != src.in_else
			}
		}
		if r {
			reachable |= u32(1) << uint(i)
		}
	}
	return reachable
}
global_when_choice_string :: proc(
	s: gbString,
	cycle: ^GlobalWhenCycle,
	mask: u32,
	reachable: u32,
) -> gbString {
	s := s
	for i in 0 ..< len(cycle.sources) {
		bit := u32(1) << uint(i)
		s = gb_string_append_fmt(
			s,
			"%s%s",
			i > 0 ? ", " : "",
			(reachable & bit) == 0 ? "unreachable" : (mask & bit) != 0 ? "taken" : "not taken",
		)
	}
	return s
}
error_line_global_when_sources :: proc(cycle: ^GlobalWhenCycle) {
	for src in cycle.sources {
		cond := expr_to_string(src.node.WhenStmt.cond)
		error_line(
			"\t'when' at %s: %s\n",
			token_pos_to_string(src.node.WhenStmt.token.pos),
			strings.to_string(cond),
		)
		gb_string_free(cond)
	}
}
commit_global_when_cycle :: proc(
	cycle: ^GlobalWhenCycle,
	mask: u32,
	check_conditions: bool,
) {
	for src in cycle.sources {
		src.predetermined = true
		src.predetermined_cond = (mask & (u32(1) << u32(src.cycle_index))) != 0
	}
	for src in cycle.sources {
		resolve_global_decl_source(src, {})
	}
	if !check_conditions {
		return
	}
	// NOTE: for real, now that every chosen branch is collected, which must give the same values
	for src in cycle.sources {
		if !src.reachable {
			continue
		}
		assert(src.node.kind == Ast_WhenStmt)
		ws := &src.node.WhenStmt

		ctx: CheckerContext
		init_checker_context(
			&ctx,
			sync.atomic_load_explicit(&global_checker_ptr, .Relaxed),
		)
		defer destroy_checker_context(&ctx)

		untyped: UntypedExprInfoMap
		reset_checker_context(&ctx, src.file, &untyped)
		defer map_destroy(&untyped)

		ctx.foreign_context = global_decl_source_foreign_context(src)

		o: Operand
		check_expr(&ctx, &o, ws.cond)
		if o.mode != Addressing_Constant ||
		   o.value.kind != ExactValue_Bool ||
		   o.value.value_bool != ws.determined_cond {
			error(
				ws.token,
				"Internal compiler error: this global 'when' changed its branch after its cycle was decided",
			)
		}
		add_untyped_expressions(ctx.info, &untyped)
	}
}
search_global_when_cycle :: proc(cycle: ^GlobalWhenCycle) {
	cycle.searched = true
	k := i32(len(cycle.sources))
	for src in cycle.sources {
		if src.node.kind != Ast_WhenStmt {
			// NOTE(bill): resolved on demand where a cycle is reported as such
			return
		}
	}
	token := cycle.sources[0].node.WhenStmt.token

	MAX_SOURCES :: 8 // 2^8 == 256 combinations
	if k > MAX_SOURCES {
		begin_error_block()
		defer end_error_block()
		error(
			token,
			"Too many combinations of global 'when' branches: %d 'when's depend on each other, which gives 2^%d combinations, more than %d",
			k,
			k,
			1 << MAX_SOURCES,
		)
		error_line_global_when_sources(cycle)
		return
	}

	// The parents outside the cycle are decided for real first
	unreachable: u32
	for src in cycle.sources {
		p := src.parent
		if p == nil || p.cycle == cycle {
			continue
		}
		resolve_global_decl_source(p, {})
		r := p.state == EntityState_Resolved && p.reachable
		if p.node.kind == Ast_WhenStmt {
			r = r && p.node.WhenStmt.determined_cond != src.in_else
		}
		if !r {
			unreachable |= u32(1) << u32(src.cycle_index)
		}
	}

	consistent := make([dynamic]u32, heap_allocator())
	failures := make([dynamic]GlobalWhenTrialResult, heap_allocator())
	failed := make([dynamic]u32, heap_allocator())
	defer delete(consistent)
	defer delete(failures)
	defer delete(failed)

	for mask: u32 = 0; mask < (u32(1) << u32(k)); mask += 1 {
		reachable := global_when_cycle_reachable(cycle, mask, unreachable)
		if (mask &~ reachable) != 0 {
			// An unreachable 'when' is only counted as not taken
			continue
		}
		result := try_global_when_choice(cycle, mask, reachable)
		if result.broken {
			error(
				token,
				"Internal compiler error: deciding this cycle of global 'when's checked a declaration that depends on it",
			)
			return
		}
		if result.unsupported {
			// Needs a procedure or library declared in the cycle, so it is resolved on demand instead
			return
		}
		if result.failure == GlobalWhenFailure_None {
			append(&consistent, mask)
		} else {
			append(&failures, result)
			append(&failed, mask)
		}
	}

	if len(consistent) == 1 {
		commit_global_when_cycle(cycle, consistent[0], true)
		return
	}

	begin_error_block()
	defer end_error_block()
	if len(consistent) == 0 {
		error(
			token,
			"Contradictory global 'when' conditions: no choice of their branches is consistent",
		)
		error_line_global_when_sources(cycle)
		for i := 0; i < len(failed) && i < 16; i += 1 {
			r := &failures[i]
			reachable := global_when_cycle_reachable(cycle, failed[i], unreachable)
			s := global_when_choice_string(
				gb_string_make(heap_allocator(), ""),
				cycle,
				failed[i],
				reachable,
			)
			defer gb_string_free(s)
			pos := cycle.sources[r.source].node.WhenStmt.token.pos
			#partial switch r.failure {
			case GlobalWhenFailure_Invalid:
				error_line(
					"\t[%s]: the 'when' at %s cannot be evaluated\n",
					strings.to_string(s),
					token_pos_to_string(pos),
				)
			case GlobalWhenFailure_Disagrees:
				error_line(
					"\t[%s]: the 'when' at %s evaluates to %s\n",
					strings.to_string(s),
					token_pos_to_string(pos),
					r.value ? "true" : "false",
				)
			case GlobalWhenFailure_OwnBranch:
				error_line(
					"\t[%s]: a taken branch is needed to decide its own condition\n",
					strings.to_string(s),
				)
			}
		}
		commit_global_when_cycle(cycle, 0, false)
	} else {
		error(
			token,
			"Ambiguous global 'when' conditions: %d choices of their branches are consistent",
			len(consistent),
		)
		error_line_global_when_sources(cycle)
		for i in 0 ..< len(consistent) {
			reachable := global_when_cycle_reachable(
				cycle,
				consistent[i],
				unreachable,
			)
			s := global_when_choice_string(
				gb_string_make(heap_allocator(), ""),
				cycle,
				consistent[i],
				reachable,
			)
			defer gb_string_free(s)
			error_line("\tchoice %d: %s\n", i + 1, strings.to_string(s))
		}
		commit_global_when_cycle(cycle, consistent[0], false)
	}
}
// `-internal-global-entity-graph`
// The groups weighted by the measured self time of their entities
global_graph_sort_item_desc :: proc(
	a: rawptr,
	b: rawptr,
) -> i32 {unimplemented()}
global_graph_ms :: proc(ticks: u64, freq: u64) -> f64 {unimplemented()}
print_global_group :: proc(
	g: ^GlobalGroupGraph,
	gi: i32,
	ticks: u64,
	freq: u64,
	max_names: int,
) {unimplemented()}
print_global_groups :: proc(g: ^GlobalGroupGraph) {unimplemented()}
