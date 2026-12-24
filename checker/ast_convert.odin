package checker

import "../vendored/odin/ast"
import ts "../vendored/odin/tokenizer"
import "core:sync"

@(private = "file")
Ast_Conversion :: struct {
	file:     ^AstFile,
	text:     string,
	tokens:   []ts.Token,
	groups:   []^ast.Comment_Group,
	nodes:    map[^ast.Node]^Ast,
	comments: map[^ast.Comment_Group]^CommentGroup,
	ok:       bool,
}

convert_ast_file :: proc(f: ^AstFile, source: ^ast.File) -> bool {
	if source.pkg_decl == nil || source.syntax_error_count != 0 {
		return false
	}
	errors_before := sync.atomic_load(&global_error_collector.count)

	c := Ast_Conversion {
		file     = f,
		text     = source.src,
		groups   = source.comments[:],
		nodes    = make(map[^ast.Node]^Ast, context.temp_allocator),
		comments = make(
			map[^ast.Comment_Group]^CommentGroup,
			context.temp_allocator,
		),
		ok       = true,
	}
	defer delete(c.tokens, context.temp_allocator)
	defer delete(c.nodes)
	defer delete(c.comments)
	// Some core AST nodes record only positions, or omit punctuation altogether.
	lexer: ts.Tokenizer
	ts.init(&lexer, c.text, source.fullpath, nil)
	lexer.flags += {.Insert_Semicolon}
	tokens := make([]ts.Token, len(c.text)/2 + 64, context.temp_allocator)
	token_count := 0
	for {
		tok := ts.scan(&lexer)
		if token_count == len(tokens) {
			return false
		}
		tokens[token_count] = tok
		token_count += 1
		if tok.kind == .EOF {
			break
		}
	}
	c.tokens = tokens[:token_count]
	if lexer.error_count != 0 {
		return false
	}

	f.pkg_decl = convert_ast_node(&c, source.pkg_decl)
	f.package_token = f.pkg_decl.PackageDecl.token
	f.package_name = f.pkg_decl.PackageDecl.name.string
	f.docs = f.pkg_decl.PackageDecl.docs
	f.comments = make(
		[dynamic]^CommentGroup,
		0,
		len(source.comments),
		ast_allocator(f),
	)
	for comment in source.comments {
		append(&f.comments, convert_ast_comment(&c, comment))
	}
	f.decls = convert_ast_nodes(&c, source.decls[:])[:]
	return(
		c.ok &&
		sync.atomic_load(&global_error_collector.count) == errors_before \
	)
}

@(private = "file")
convert_ast_pos :: proc(c: ^Ast_Conversion, p: ts.Pos) -> TokenPos {
	if p.line == 0 {
		return {}
	}
	assert(0 <= p.offset && p.offset <= len(c.text))
	start := max(0, p.offset - p.column + 1)
	column := 1
	for _ in c.text[start:p.offset] {
		column += 1
	}
	return {c.file.id, i32(p.offset), i32(p.line), i32(column)}
}

@(private = "file")
convert_ast_token_kind :: proc(kind: ts.Token_Kind) -> TokenKind {
	// The pinned enums differ by the two range tokens and C++'s backslash token.
	#assert(int(ts.Token_Kind.Ellipsis) == int(Token_Ellipsis))
	#assert(int(ts.Token_Kind.Matrix) + 1 == int(Token_matrix))
	#partial switch kind {
	case .Range_Full:
		return Token_RangeFull
	case .Range_Half:
		return Token_RangeHalf
	case:
		if kind > .Range_Full {
			return TokenKind(int(kind) + 1)
		}
		return TokenKind(kind)
	}
}

@(private = "file")
convert_ast_token :: proc(c: ^Ast_Conversion, tok: ts.Token) -> Token {
	return {
		kind = convert_ast_token_kind(tok.kind),
		string = tok.text,
		pos = convert_ast_pos(c, tok.pos),
	}
}

@(private = "file")
convert_ast_token_index :: proc(c: ^Ast_Conversion, offset: int) -> int {
	lo, hi := 0, len(c.tokens)
	for lo < hi {
		mid := lo + (hi - lo) / 2
		if c.tokens[mid].pos.offset < offset {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	// Keep conversion usable if a token group has out-of-order recovery
	// positions. The common path still binary-searches the sorted stream.
	if lo == len(c.tokens) {
		for tok, i in c.tokens {
			if tok.pos.offset >= offset do return i
		}
	}
	return lo
}

@(private = "file")
convert_ast_at :: proc(c: ^Ast_Conversion, p: ts.Pos) -> Token {
	if p.line == 0 {
		return {}
	}
	i := convert_ast_token_index(c, p.offset)
	if i < len(c.tokens) && c.tokens[i].pos.offset == p.offset {
		return convert_ast_token(c, c.tokens[i])
	}
	return {pos = convert_ast_pos(c, p)}
}

@(private = "file")
convert_ast_before :: proc(c: ^Ast_Conversion, end: ts.Pos) -> Token {
	i := convert_ast_token_index(c, end.offset)
	if i == 0 {
		return {}
	}
	return convert_ast_token(c, c.tokens[i - 1])
}

@(private = "file")
convert_ast_next :: proc(c: ^Ast_Conversion, offset: int) -> Token {
	for tok in c.tokens[convert_ast_token_index(c, offset):] {
		if tok.kind != .Comment {
			return convert_ast_token(c, tok)
		}
	}
	return {}
}

@(private = "file")
convert_ast_ident_token :: proc(
	c: ^Ast_Conversion,
	p: ts.Pos,
	name: string,
) -> Token {
	tok := convert_ast_at(c, p)
	if tok.string != name {
		tok = {
			kind   = Token_Ident,
			flags  = u8(TokenFlag_Synthesized),
			string = name,
			pos    = convert_ast_pos(c, p),
		}
	}
	return tok
}

@(private = "file")
convert_ast_comment :: proc(
	c: ^Ast_Conversion,
	source: ^ast.Comment_Group,
) -> ^CommentGroup {
	if source == nil {
		return nil
	}
	if group, ok := c.comments[source]; ok {
		return group
	}
	group := permanent_alloc_item(CommentGroup)
	group.list = make([]Token, len(source.list), ast_allocator(c.file))
	for tok, i in source.list {
		group.list[i] = convert_ast_token(c, tok)
	}
	c.comments[source] = group
	return group
}

@(private = "file")
convert_ast_comment_index :: proc(c: ^Ast_Conversion, offset: int) -> int {
	lo, hi := 0, len(c.groups)
	for lo < hi {
		mid := lo + (hi - lo) / 2
		if c.groups[mid].pos.offset < offset {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

@(private = "file")
convert_ast_leading_comment :: proc(
	c: ^Ast_Conversion,
	pos: ts.Pos,
) -> ^CommentGroup {
	i := convert_ast_comment_index(c, pos.offset)
	if i == 0 {
		return nil
	}
	group := c.groups[i - 1]
	if group.end.line + 1 != pos.line {
		return nil
	}
	j := convert_ast_token_index(c, group.pos.offset)
	if j > 0 && c.tokens[j - 1].pos.line == group.pos.line {
		return nil
	}
	if next := convert_ast_next(c, group.end.offset);
	   next.pos.offset != i32(pos.offset) {
		return nil
	}
	return convert_ast_comment(c, group)
}

@(private = "file")
convert_ast_enum_comment :: proc(
	c: ^Ast_Conversion,
	end: ts.Pos,
) -> ^CommentGroup {
	i := convert_ast_comment_index(c, end.offset)
	if i == len(c.groups) {
		return nil
	}
	group := c.groups[i]
	j := convert_ast_token_index(c, end.offset)
	if j == 0 || j >= len(c.tokens) {
		return nil
	}
	last := c.tokens[j - 1]
	if c.tokens[j].kind == .Comma {
		last = c.tokens[j]
		j += 1
		if j >= len(c.tokens) {
			return nil
		}
	}
	if c.tokens[j].pos.offset == group.pos.offset &&
	   last.pos.line == group.pos.line {
		return convert_ast_comment(c, group)
	}
	return nil
}

@(private = "file")
convert_ast_nodes :: proc(c: ^Ast_Conversion, source: []^$T) -> [dynamic]^Ast {
	nodes := make([dynamic]^Ast, len(source), ast_allocator(c.file))
	for node, i in source {
		nodes[i] = convert_ast_node(c, node)
	}
	return nodes
}

@(private = "file")
convert_ast_label :: proc(c: ^Ast_Conversion, expr: ^ast.Expr) -> ^Ast {
	if expr == nil {
		return nil
	}
	name := convert_ast_node(c, expr)
	return ast_label_decl(c.file, ast_token(name), name)
}

@(private = "file")
convert_ast_calling_convention :: proc(
	c: ^Ast_Conversion,
	p: ^ast.Proc_Type,
) -> ProcCallingConvention {
	if p.tok.kind == .Asm {
		return ProcCC_InlineAsm
	}
	switch _ in p.calling_convention {
	case string:
		tok := convert_ast_next(c, p.tok.pos.offset + len(p.tok.text))
		cc := string_to_calling_convention(string_value_from_token(c.file, tok))
		if cc == ProcCC_Invalid {
			syntax_error(
				tok,
				"Unknown procedure calling convention: '%s'",
				tok.string,
			)
			c.ok = false
		}
		return cc
	case ast.Proc_Calling_Convention_Extra:
		return ProcCC_ForeignBlockDefault
	}
	return default_calling_convention()
}

@(private = "file")
convert_ast_proc_tags :: proc(
	c: ^Ast_Conversion,
	signature: ^ast.Proc_Type,
	end: ts.Pos,
	clauses: []^ast.Expr,
) -> u64 {
	start := signature.end
	if len(clauses) != 0 {
		start = clauses[len(clauses) - 1].end
	}
	// The pinned core parser consumes suffix tags even when its tag enum omits them.
	tags: u64
	tokens := c.tokens[convert_ast_token_index(c, start.offset):]
	for i := 0; i < len(tokens) && tokens[i].pos.offset < end.offset; {
		hash := tokens[i]
		i += 1
		if hash.kind == .Comment || ts.is_newline(hash) {
			continue
		}
		if hash.kind != .Hash {
			break
		}
		for i < len(tokens) && tokens[i].kind == .Comment {
			i += 1
		}
		if i >= len(tokens) ||
		   tokens[i].pos.offset >= end.offset ||
		   tokens[i].kind != .Ident {
			break
		}
		name := tokens[i]
		i += 1
		tag: u64
		switch name.text {
		case "bounds_check":
			tag = ProcTag_bounds_check
		case "no_bounds_check":
			tag = ProcTag_no_bounds_check
		case "type_assert":
			tag = ProcTag_type_assert
		case "no_type_assert":
			tag = ProcTag_no_type_assert
		case "optional_ok":
			tag = ProcTag_optional_ok
		case "optional_allocator_error":
			tag = ProcTag_optional_allocator_error
		case "require_results":
			syntax_error(
				convert_ast_token(c, name),
				"#require_results has now been replaced as an attribute @(require_results) on the declaration",
			)
			c.ok = false
		case:
			syntax_error(
				convert_ast_token(c, hash),
				"Unknown procedure type tag #%s",
				name.text,
			)
			c.ok = false
		}
		if tag & tags != 0 {
			syntax_error(
				convert_ast_token(c, hash),
				"Procedure tag already used: %s",
				name.text,
			)
			c.ok = false
		}
		tags |= tag
	}
	if tags & ProcTag_type_assert != 0 && tags & ProcTag_no_type_assert != 0 {
		syntax_error(
			convert_ast_at(c, end),
			"You cannot apply both #type_assert and #no_type_assert to a procedure",
		)
		c.ok = false
	}
	return tags
}

@(private = "file")
convert_ast_field_flags :: proc(flags: ast.Field_Flags) -> u32 {
	fields := [ast.Field_Flag]u32 {
		.Invalid            = FieldFlag_Invalid,
		.Unknown            = FieldFlag_Unknown,
		.Ellipsis           = FieldFlag_ellipsis,
		.Using              = FieldFlag_using,
		.No_Alias           = FieldFlag_no_alias,
		.C_Vararg           = FieldFlag_c_vararg,
		.Const              = FieldFlag_const,
		.Any_Int            = FieldFlag_any_int,
		.Subtype            = FieldFlag_subtype,
		.Soa_Split          = FieldFlag_soa_split,
		.By_Ptr             = FieldFlag_by_ptr,
		.No_Broadcast       = FieldFlag_no_broadcast,
		.No_Capture         = FieldFlag_no_capture,
		.Results            = 0,
		.Tags               = 0,
		.Default_Parameters = 0,
		.Typeid_Token       = 0,
	}
	result: u32
	for flag in ast.Field_Flag {
		if flag in flags {
			result |= fields[flag]
		}
	}
	return result
}

@(private = "file")
convert_ast_node :: proc(c: ^Ast_Conversion, node: ^ast.Node) -> ^Ast {
	if node == nil {
		return nil
	}
	if existing, ok := c.nodes[node]; ok {
		return existing
	}

	f := c.file
	result: ^Ast
	switch n in node.derived {
	case ^ast.Bad_Expr:
		result = ast_bad_expr(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_at(c, n.end),
		)
		c.ok = false
	case ^ast.Ident:
		result = ast_ident(f, convert_ast_ident_token(c, n.pos, n.name))
	case ^ast.Implicit:
		result = ast_implicit(f, convert_ast_token(c, n.tok))
	case ^ast.Undef:
		result = ast_uninit(f, convert_ast_at(c, n.pos))
	case ^ast.Basic_Lit:
		result = ast_basic_lit(f, convert_ast_token(c, n.tok))
		c.ok = c.ok && result.tav.value_ptr != nil
	case ^ast.Basic_Directive:
		hash := convert_ast_token(c, n.tok)
		name := convert_ast_next(c, n.tok.pos.offset + len(n.tok.text))
		result = ast_basic_directive(f, hash, name)
	case ^ast.Ellipsis:
		// The core node starts at its element, rather than at the ellipsis.
		tok := convert_ast_at(c, n.pos)
		if tok.kind != Token_Ellipsis {
			tok = convert_ast_before(c, n.pos)
		}
		result = ast_ellipsis(f, tok, convert_ast_node(c, n.expr))
	case ^ast.Proc_Lit:
		type := convert_ast_node(c, n.type)
		body := convert_ast_node(c, n.body)
		tags := convert_ast_proc_tags(c, n.type, n.end, n.where_clauses)
		type.ProcType.tags = tags
		result = ast_proc_lit(
			f,
			type,
			body,
			tags,
			convert_ast_token(c, n.where_token),
			convert_ast_nodes(c, n.where_clauses),
		)
		result.ProcLit.inlining = ProcInlining(n.inlining)
		result.ProcLit.tailing = ProcTailing(n.tailing)
		if body != nil {
			if tags & ProcTag_bounds_check !=
			   0 {body.state_flags |= StateFlag_bounds_check}
			if tags & ProcTag_no_bounds_check !=
			   0 {body.state_flags |= StateFlag_no_bounds_check}
			if tags & ProcTag_type_assert !=
			   0 {body.state_flags |= StateFlag_type_assert}
			if tags & ProcTag_no_type_assert !=
			   0 {body.state_flags |= StateFlag_no_type_assert}
		}
	case ^ast.Comp_Lit:
		result = ast_compound_lit(
			f,
			convert_ast_node(c, n.type),
			convert_ast_nodes(c, n.elems),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
		)
		result.CompoundLit.tag = convert_ast_node(c, n.tag)
	case ^ast.Tag_Expr:
		name := convert_ast_next(c, n.op.pos.offset + len(n.op.text))
		expr := convert_ast_node(c, n.expr)
		switch name.string {
		case "row_major", "column_major":
			result = expr
			type := unparen_expr(expr)
			if type != nil && type.kind == Ast_MatrixType {
				type.MatrixType.is_row_major = name.string == "row_major"
			} else if type != nil {
				syntax_error(
					type,
					"Expected a matrix type after #%s, got %s",
					name.string,
					ast_strings[type.kind],
				)
				c.ok = false
			}
		case:
			result = ast_tag_expr(f, convert_ast_token(c, n.op), name, expr)
		}
	case ^ast.Unary_Expr:
		result = ast_unary_expr(
			f,
			convert_ast_token(c, n.op),
			convert_ast_node(c, n.expr),
		)
	case ^ast.Binary_Expr:
		result = ast_binary_expr(
			f,
			convert_ast_token(c, n.op),
			convert_ast_node(c, n.left),
			convert_ast_node(c, n.right),
		)
	case ^ast.Paren_Expr:
		result = ast_paren_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
		)
	case ^ast.Selector_Expr:
		result = ast_selector_expr(
			f,
			convert_ast_token(c, n.op),
			convert_ast_node(c, n.expr),
			convert_ast_node(c, n.field),
		)
	case ^ast.Implicit_Selector_Expr:
		result = ast_implicit_selector_expr(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.field),
		)
	case ^ast.Selector_Call_Expr:
		expr := convert_ast_node(c, n.expr)
		call := convert_ast_node(c, n.call)
		result = ast_selector_call_expr(f, expr.SelectorExpr.token, expr, call)
		result.SelectorCallExpr.modified_call = n.modified_call
	case ^ast.Index_Expr:
		result = ast_index_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_node(c, n.index),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
		)
	case ^ast.Deref_Expr:
		result = ast_deref_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_token(c, n.op),
		)
	case ^ast.Slice_Expr:
		result = ast_slice_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
			convert_ast_token(c, n.interval),
			convert_ast_node(c, n.low),
			convert_ast_node(c, n.high),
		)
	case ^ast.Matrix_Index_Expr:
		result = ast_matrix_index_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
			{},
			convert_ast_node(c, n.row_index),
			convert_ast_node(c, n.column_index),
		)
	case ^ast.Call_Expr:
		result = ast_call_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_nodes(c, n.args),
			convert_ast_at(c, n.open),
			convert_ast_at(c, n.close),
			convert_ast_token(c, n.ellipsis),
		)
		result.CallExpr.inlining = ProcInlining(n.inlining)
		result.CallExpr.tailing = ProcTailing(n.tailing)
	case ^ast.Field_Value:
		result = ast_field_value(
			f,
			convert_ast_node(c, n.field),
			convert_ast_node(c, n.value),
			convert_ast_at(c, n.sep),
		)
	case ^ast.Ternary_If_Expr:
		result = ast_ternary_if_expr(
			f,
			convert_ast_node(c, n.x),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.y),
		)
	case ^ast.Ternary_When_Expr:
		result = ast_ternary_when_expr(
			f,
			convert_ast_node(c, n.x),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.y),
		)
	case ^ast.Or_Else_Expr:
		result = ast_or_else_expr(
			f,
			convert_ast_node(c, n.x),
			convert_ast_token(c, n.token),
			convert_ast_node(c, n.y),
		)
	case ^ast.Or_Return_Expr:
		result = ast_or_return_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_token(c, n.token),
		)
	case ^ast.Or_Branch_Expr:
		result = ast_or_branch_expr(
			f,
			convert_ast_node(c, n.expr),
			convert_ast_token(c, n.token),
			convert_ast_node(c, n.label),
		)
	case ^ast.Type_Assertion:
		dot := convert_ast_next(c, n.expr.end.offset)
		assert(dot.kind == Token_Period || dot.kind == Token_Question)
		result = ast_type_assertion(
			f,
			convert_ast_node(c, n.expr),
			dot,
			convert_ast_node(c, n.type),
		)
	case ^ast.Type_Cast:
		result = ast_type_cast(
			f,
			convert_ast_token(c, n.tok),
			convert_ast_node(c, n.type),
			convert_ast_node(c, n.expr),
		)
	case ^ast.Auto_Cast:
		result = ast_auto_cast(
			f,
			convert_ast_token(c, n.op),
			convert_ast_node(c, n.expr),
		)
	case ^ast.Proc_Group:
		tok := convert_ast_token(c, n.tok)
		open, close := convert_ast_at(c, n.open), convert_ast_at(c, n.close)
		args := convert_ast_nodes(c, n.args)
		if tok.kind == Token_asm {
			result = ast_asm_group(f, tok, open, close, args)
		} else {
			result = ast_proc_group(f, tok, open, close, args)
		}
	case ^ast.Typeid_Type:
		result = ast_typeid_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.specialization),
		)
	case ^ast.Helper_Type:
		result = ast_helper_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.type),
		)
	case ^ast.Distinct_Type:
		result = ast_distinct_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.type),
		)
	case ^ast.Poly_Type:
		result = ast_poly_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.type),
			convert_ast_node(c, n.specialization),
		)
	case ^ast.Proc_Type:
		params := convert_ast_node(c, n.params)
		results := convert_ast_node(c, n.results)
		if results != nil {
			// core:odin/parser uses its parameter placeholder for unnamed results too.
			for field in results.FieldList.list {
				if len(field.Field.names) == 1 {
					name := field.Field.names[0]
					token := ast_token(name)
					if name.kind == Ast_Ident &&
					   token.flags & u8(TokenFlag_Synthesized) != 0 {
						token.string = ""
						field.Field.names[0] = ast_ident(f, token)
					}
				}
			}
		}
		result = ast_proc_type(
			f,
			convert_ast_token(c, n.tok),
			params,
			results,
			0,
			convert_ast_calling_convention(c, n),
			n.generic,
			n.diverging,
		)
	case ^ast.Pointer_Type:
		result = ast_pointer_type(
			f,
			convert_ast_at(c, n.pointer),
			convert_ast_node(c, n.elem),
		)
		result.PointerType.tag = convert_ast_node(c, n.tag)
	case ^ast.Multi_Pointer_Type:
		result = ast_multi_pointer_type(
			f,
			convert_ast_at(c, n.open),
			convert_ast_node(c, n.elem),
		)
	case ^ast.Array_Type:
		result = ast_array_type(
			f,
			convert_ast_at(c, n.open),
			convert_ast_node(c, n.len),
			convert_ast_node(c, n.elem),
		)
		result.ArrayType.tag = convert_ast_node(c, n.tag)
	case ^ast.Dynamic_Array_Type:
		result = ast_dynamic_array_type(
			f,
			convert_ast_at(c, n.open),
			convert_ast_node(c, n.elem),
		)
		result.DynamicArrayType.tag = convert_ast_node(c, n.tag)
	case ^ast.Fixed_Capacity_Dynamic_Array_Type:
		result = ast_fixed_capacity_dynamic_array_type(
			f,
			convert_ast_at(c, n.open),
			convert_ast_node(c, n.capacity),
			convert_ast_node(c, n.elem),
		)
		result.FixedCapacityDynamicArrayType.tag = convert_ast_node(c, n.tag)
	case ^ast.Struct_Type:
		fields := convert_ast_nodes(c, n.fields.list)
		result = ast_struct_type(
			f,
			convert_ast_at(c, n.pos),
			fields[:],
			n.name_count,
			convert_ast_node(c, n.poly_params),
			n.is_packed,
			n.is_raw_union,
			n.is_all_or_none,
			n.is_simple,
			convert_ast_node(c, n.align),
			convert_ast_node(c, n.min_field_align),
			convert_ast_node(c, n.max_field_align),
			convert_ast_token(c, n.where_token),
			convert_ast_nodes(c, n.where_clauses),
		)
		result.StructType.is_no_copy = n.is_no_copy
	case ^ast.Union_Type:
		assert(n.kind != .maybe)
		result = ast_union_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_nodes(c, n.variants),
			convert_ast_node(c, n.poly_params),
			convert_ast_node(c, n.align),
			UnionTypeKind(n.kind),
			convert_ast_token(c, n.where_token),
			convert_ast_nodes(c, n.where_clauses),
		)
	case ^ast.Enum_Type:
		fields := make([dynamic]^Ast, len(n.fields), ast_allocator(f))
		for field, i in n.fields {
			name, value := field, (^ast.Expr)(nil)
			if fv, has_value := field.derived.(^ast.Field_Value); has_value {
				name, value = fv.field, fv.value
			}
			docs := convert_ast_leading_comment(c, field.pos)
			comment := convert_ast_enum_comment(c, field.end)
			fields[i] = ast_enum_field_value(
				f,
				convert_ast_node(c, name),
				convert_ast_node(c, value),
				docs,
				comment,
			)
		}
		result = ast_enum_type(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.base_type),
			fields,
		)
		result.EnumType.is_using = n.is_using
	case ^ast.Bit_Set_Type:
		result = ast_bit_set_type(
			f,
			convert_ast_at(c, n.tok_pos),
			convert_ast_node(c, n.elem),
			convert_ast_node(c, n.underlying),
		)
	case ^ast.Map_Type:
		result = ast_map_type(
			f,
			convert_ast_at(c, n.tok_pos),
			convert_ast_node(c, n.key),
			convert_ast_node(c, n.value),
		)
	case ^ast.Relative_Type:
		result = ast_relative_type(
			f,
			convert_ast_node(c, n.tag),
			convert_ast_node(c, n.type),
		)
	case ^ast.Matrix_Type:
		result = ast_matrix_type(
			f,
			convert_ast_at(c, n.tok_pos),
			convert_ast_node(c, n.row_count),
			convert_ast_node(c, n.column_count),
			convert_ast_node(c, n.elem),
		)
	case ^ast.Bit_Field_Type:
		result = ast_bit_field_type(
			f,
			convert_ast_at(c, n.tok_pos),
			convert_ast_node(c, n.backing_type),
			convert_ast_at(c, n.open),
			convert_ast_nodes(c, n.fields),
			convert_ast_at(c, n.close),
		)

	case ^ast.Bad_Stmt:
		result = ast_bad_stmt(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_at(c, n.end),
		)
		c.ok = false
	case ^ast.Empty_Stmt:
		result = ast_empty_stmt(f, convert_ast_at(c, n.pos))
	case ^ast.Expr_Stmt:
		result = ast_expr_stmt(f, convert_ast_node(c, n.expr))
	case ^ast.Tag_Stmt:
		name := convert_ast_next(c, n.op.pos.offset + len(n.op.text))
		syntax_error(
			convert_ast_token(c, n.op),
			"Unknown tag directive used: '%s'",
			name.string,
		)
		result = ast_bad_stmt(f, convert_ast_token(c, n.op), name)
		c.ok = false
	case ^ast.Assign_Stmt:
		result = ast_assign_stmt(
			f,
			convert_ast_token(c, n.op),
			convert_ast_nodes(c, n.lhs),
			convert_ast_nodes(c, n.rhs),
		)
	case ^ast.Block_Stmt:
		stmts := convert_ast_nodes(c, n.stmts)
		open, close := convert_ast_at(c, n.open), convert_ast_at(c, n.close)
		if n.uses_do {
			open = ast_token(stmts[0])
			close = open
		} else if n.open.line == 0 {
			// Switch bodies don't set their brace fields in the core parser.
			open = convert_ast_at(c, n.pos)
			close = convert_ast_before(c, n.end)
		}
		result = ast_block_stmt(f, stmts, open, close)
		result.BlockStmt.label = convert_ast_label(c, n.label)
	case ^ast.If_Stmt:
		result = ast_if_stmt(
			f,
			convert_ast_at(c, n.if_pos),
			convert_ast_node(c, n.init),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.body),
			convert_ast_node(c, n.else_stmt),
		)
		result.IfStmt.label = convert_ast_label(c, n.label)
	case ^ast.When_Stmt:
		result = ast_when_stmt(
			f,
			convert_ast_at(c, n.when_pos),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.body),
			convert_ast_node(c, n.else_stmt),
		)
	case ^ast.Return_Stmt:
		result = ast_return_stmt(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_nodes(c, n.results),
		)
	case ^ast.Defer_Stmt:
		result = ast_defer_stmt(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_node(c, n.stmt),
		)
	case ^ast.For_Stmt:
		result = ast_for_stmt(
			f,
			convert_ast_at(c, n.for_pos),
			convert_ast_node(c, n.init),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.post),
			convert_ast_node(c, n.body),
		)
		result.ForStmt.label = convert_ast_label(c, n.label)
	case ^ast.Range_Stmt:
		vals := convert_ast_nodes(c, n.vals)
		result = ast_range_stmt(
			f,
			convert_ast_at(c, n.for_pos),
			convert_ast_node(c, n.init),
			vals[:],
			convert_ast_at(c, n.in_pos),
			convert_ast_node(c, n.expr),
			convert_ast_node(c, n.body),
		)
		result.RangeStmt.label = convert_ast_label(c, n.label)
		result.RangeStmt.reverse = n.reverse
	case ^ast.Unroll_Range_Stmt:
		args := convert_ast_nodes(c, n.args)
		result = ast_unroll_range_stmt(
			f,
			convert_ast_at(c, n.unroll_pos),
			nil,
			args[:],
			convert_ast_at(c, n.for_pos),
			convert_ast_node(c, n.val0),
			convert_ast_node(c, n.val1),
			convert_ast_at(c, n.in_pos),
			convert_ast_node(c, n.expr),
			convert_ast_node(c, n.body),
		)
	case ^ast.Case_Clause:
		result = ast_case_clause(
			f,
			convert_ast_at(c, n.case_pos),
			convert_ast_nodes(c, n.list),
			convert_ast_nodes(c, n.body),
		)
	case ^ast.Switch_Stmt:
		result = ast_switch_stmt(
			f,
			convert_ast_at(c, n.switch_pos),
			convert_ast_node(c, n.init),
			convert_ast_node(c, n.cond),
			convert_ast_node(c, n.body),
		)
		result.SwitchStmt.label = convert_ast_label(c, n.label)
		result.SwitchStmt.partial = n.partial
	case ^ast.Type_Switch_Stmt:
		result = ast_type_switch_stmt(
			f,
			convert_ast_at(c, n.switch_pos),
			convert_ast_node(c, n.tag),
			convert_ast_node(c, n.body),
		)
		result.TypeSwitchStmt.label = convert_ast_label(c, n.label)
		result.TypeSwitchStmt.partial = n.partial
	case ^ast.Branch_Stmt:
		result = ast_branch_stmt(
			f,
			convert_ast_token(c, n.tok),
			convert_ast_node(c, n.label),
		)
	case ^ast.Using_Stmt:
		result = ast_using_stmt(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_nodes(c, n.list),
		)

	case ^ast.Bad_Decl:
		result = ast_bad_decl(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_at(c, n.end),
		)
		c.ok = false
	case ^ast.Value_Decl:
		result = ast_value_decl(
			f,
			convert_ast_nodes(c, n.names),
			convert_ast_node(c, n.type),
			convert_ast_nodes(c, n.values),
			n.is_mutable,
			convert_ast_comment(c, n.docs),
			convert_ast_comment(c, n.comment),
		)
		result.ValueDecl.is_using = n.is_using
		result.ValueDecl.attributes = convert_ast_nodes(c, n.attributes[:])
	case ^ast.Package_Decl:
		result = ast_package_decl(
			f,
			convert_ast_token(c, n.token),
			convert_ast_ident_token(c, n.pos, n.name),
			convert_ast_leading_comment(c, n.token.pos),
			convert_ast_comment(c, n.comment),
		)
	case ^ast.Import_Decl:
		name := convert_ast_token(c, n.name)
		if name.kind == Token_Invalid {
			name.flags |= u8(TokenFlag_Synthesized)
		}
		if n.is_using {
			syntax_error(
				name,
				"'using import' is not allowed, please use the import name explicitly",
			)
			c.ok = false
		}
		result = ast_import_decl(
			f,
			convert_ast_token(c, n.import_tok),
			convert_ast_token(c, n.relpath),
			name,
			convert_ast_comment(c, n.docs),
			convert_ast_comment(c, n.comment),
		)
		result.ImportDecl.attributes = convert_ast_nodes(c, n.attributes[:])
	case ^ast.Foreign_Block_Decl:
		library: ^Ast
		if n.foreign_library.pos.offset == n.tok.pos.offset {
			library = ast_ident(f, blank_token)
		} else {
			library = convert_ast_node(c, n.foreign_library)
		}
		result = ast_foreign_block_decl(
			f,
			convert_ast_token(c, n.tok),
			library,
			convert_ast_node(c, n.body),
			convert_ast_comment(c, n.docs),
		)
		result.ForeignBlockDecl.attributes = convert_ast_nodes(c, n.attributes[:])
	case ^ast.Foreign_Import_Decl:
		foreign_token := convert_ast_token(c, n.foreign_tok)
		name := Token {
			flags = u8(TokenFlag_Synthesized),
			pos   = foreign_token.pos,
		}
		if n.name != nil {
			name = convert_ast_at(c, n.name.pos)
		}
		multiple := convert_ast_before(c, n.end).kind == Token_CloseBrace
		result = ast_foreign_import_decl(
			f,
			foreign_token,
			convert_ast_nodes(c, n.fullpaths),
			name,
			multiple,
			convert_ast_comment(c, n.docs),
			convert_ast_comment(c, n.comment),
		)
		result.ForeignImportDecl.attributes = convert_ast_nodes(c, n.attributes[:])
	case ^ast.Attribute:
		open, close: Token
		if n.open.line != 0 {
			open, close = convert_ast_at(c, n.open), convert_ast_at(c, n.close)
		}
		result = ast_attribute(
			f,
			convert_ast_at(c, n.pos),
			open,
			close,
			convert_ast_nodes(c, n.elems),
		)
	case ^ast.Field:
		names := convert_ast_nodes(c, n.names)
		type := convert_ast_node(c, n.type)
		if len(names) == 1 &&
		   type != nil &&
		   n.names[0].pos.offset == n.type.pos.offset {
			token := blank_token
			token.pos = ast_token(type).pos
			names[0] = ast_ident(f, token)
		}
		result = ast_field(
			f,
			names,
			type,
			convert_ast_node(c, n.default_value),
			convert_ast_field_flags(n.flags),
			convert_ast_token(c, n.tag),
			convert_ast_comment(c, n.docs),
			convert_ast_comment(c, n.comment),
		)
	case ^ast.Field_List:
		result = ast_field_list(
			f,
			convert_ast_at(c, n.pos),
			convert_ast_nodes(c, n.list),
		)
	case ^ast.Bit_Field_Field:
		result = ast_bit_field_field(
			f,
			convert_ast_node(c, n.name),
			convert_ast_node(c, n.type),
			convert_ast_node(c, n.bit_size),
			convert_ast_token(c, n.tag),
			convert_ast_comment(c, n.docs),
			convert_ast_comment(c, n.comments),
		)

	case ^ast.Asm_Template:
		result = alloc_ast_node(f, Ast_AsmTemplate)
		result.AsmTemplate = {
			token        = convert_ast_token(c, n.token),
			signature    = convert_ast_node(c, n.type),
			specs        = convert_ast_nodes(c, n.specs)[:],
			clobbers     = convert_ast_nodes(c, n.clobbers)[:],
			instructions = convert_ast_nodes(c, n.instructions)[:],
			end          = convert_ast_before(c, n.end),
		}
	case ^ast.Asm_Spec:
		result = alloc_ast_node(f, Ast_AsmSpec)
		result.AsmSpec = {
			name       = convert_ast_node(c, n.name),
			tied_name  = convert_ast_node(c, n.tied_name),
			type       = convert_ast_node(c, n.type),
			value      = convert_ast_node(c, n.value),
			directives = convert_ast_nodes(c, n.directives),
		}
	case ^ast.Asm_Register:
		result = alloc_ast_node(f, Ast_AsmRegister)
		name := convert_ast_next(c, n.token.pos.offset + len(n.token.text))
		flag: Token
		if n.flag != "" {
			dot := convert_ast_next(c, int(name.pos.offset) + len(name.string))
			flag = convert_ast_next(c, int(dot.pos.offset) + len(dot.string))
		}
		result.AsmRegister = {convert_ast_token(c, n.token), name, flag}
	case ^ast.Asm_Clobber:
		result = alloc_ast_node(f, Ast_AsmClobber)
		result.AsmClobber = {
			token = convert_ast_token(c, n.token),
			name  = convert_ast_next(c, n.token.pos.offset + len(n.token.text)),
			value = convert_ast_node(c, n.value),
		}
	case ^ast.Asm_Label:
		result = alloc_ast_node(f, Ast_AsmLabelDecl)
		result.AsmLabelDecl = {
			token = convert_ast_token(c, n.token),
			name  = ast_ident(
				f,
				convert_ast_next(c, n.token.pos.offset + len(n.token.text)),
			),
		}
	case ^ast.Asm_Label_Decl:
		result = convert_ast_node(c, n.label)
	case ^ast.Asm_Instruction:
		result = alloc_ast_node(f, Ast_AsmInstruction)
		result.AsmInstruction.name = convert_ast_node(c, n.name)
		result.AsmInstruction.operands = convert_ast_nodes(c, n.operands)[:]
	case ^ast.Asm_Memory_Operand:
		terms := make([dynamic]^Ast, 0, 3, ast_allocator(f))
		operands := [?]^ast.Expr{n.base, n.index, n.disp}
		operators := [?]Token {
			{kind = Token_Add},
			convert_ast_token(c, n.index_op),
			convert_ast_token(c, n.disp_op),
		}
		for operand, i in operands {
			if operand == nil {
				continue
			}
			term := alloc_ast_node(f, Ast_AsmMemoryTerm)
			term.AsmMemoryTerm.op = operators[i]
			term.AsmMemoryTerm.operand = convert_ast_node(c, operand)
			if i == 1 {
				term.AsmMemoryTerm.scale_op = convert_ast_token(c, n.scale_op)
				term.AsmMemoryTerm.scale = convert_ast_node(c, n.scale)
			}
			append(&terms, term)
		}
		result = alloc_ast_node(f, Ast_AsmMemoryOperand)
		result.AsmMemoryOperand = {
			kind             = AsmMemoryOperandKind(n.kind),
			open             = convert_ast_token(c, n.open),
			segment_override = convert_ast_node(c, n.segment_override),
			terms            = terms[:],
			type             = convert_ast_node(c, n.type),
			close            = convert_ast_token(c, n.close),
		}
	case ^ast.Asm_Register_Group:
		result = alloc_ast_node(f, Ast_AsmRegisterGroup)
		result.AsmRegisterGroup = {
			open        = convert_ast_token(c, n.open),
			registers   = convert_ast_nodes(c, n.registers),
			range_token = convert_ast_token(c, n.range_token),
			close       = convert_ast_token(c, n.close),
			type        = convert_ast_node(c, n.type),
		}
	case ^ast.Asm_Directive:
		result = alloc_ast_node(f, Ast_AsmDirective)
		result.AsmDirective = {
			token    = convert_ast_token(c, n.token),
			name     = convert_ast_next(c, n.token.pos.offset + len(n.token.text)),
			operands = convert_ast_nodes(c, n.operands)[:],
		}
	case ^ast.Package, ^ast.File, ^ast.Comment_Group:
		unreachable()
	}
	assert(result != nil)
	assert(result.file_id == f.id)
	c.nodes[node] = result

	if .Bounds_Check in
	   node.state_flags {result.state_flags |= StateFlag_bounds_check}
	if .No_Bounds_Check in
	   node.state_flags {result.state_flags |= StateFlag_no_bounds_check}
	if .Type_Assert in
	   node.state_flags {result.state_flags |= StateFlag_type_assert}
	if .No_Type_Assert in
	   node.state_flags {result.state_flags |= StateFlag_no_type_assert}
	return result
}
