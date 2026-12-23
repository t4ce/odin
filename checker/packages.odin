package checker

import odin_parser "../parser"
import "core:fmt"
import "core:math/bits"
import "core:mem"
import odin_ast "../vendored/odin/ast"
import odin_tokenizer "../vendored/odin/tokenizer"
import "core:strings"
import "core:sync"
import "core:unicode/utf8"

g_parsing_done: bool

// the analyses a file with `#+analysis` has, so that each runs for them when the command line disables it otherwise
global_tagged_analysis_flags: u64

@(private = "file")
identity_parser: ^Parser

@(private = "file")
illegal_import_runes := [?]rune {
	'"',
	'\'',
	'`',
	'\t',
	'\r',
	'\n',
	'\v',
	'\f',
	'\\', // NOTE(bill): Disallow windows style filepaths
	'!',
	'$',
	'%',
	'^',
	'&',
	'*',
	'(',
	')',
	'=',
	'[',
	']',
	'{',
	'}',
	';',
	':', // NOTE(bill): Disallow windows style absolute filepaths
	'#',
	'|',
	',',
	'<',
	'>',
	'?',
}

@(private = "file")
parser_read_source :: proc(
	path: string,
	a: mem.Allocator,
	size_limit: i64,
) -> (
	[]u8,
	LoadedFileError,
) {
	h := CONFINE_NO_HANDLE
	is_dir: bool
	switch confine_open(path, CONFINE_ANY, &h, &is_dir) {
	case Confine_Ok:
	case Confine_NotExists:
		return nil, LoadedFile_NotExists
	case Confine_Outside:
		return nil, LoadedFile_Outside
	case Confine_Permission:
		return nil, LoadedFile_Permission
	case Confine_Invalid:
		return nil, LoadedFile_Invalid
	}
	defer confine_close(h)
	if is_dir {
		return nil, LoadedFile_Invalid
	}

	file_size := confine_size(h)
	if file_size < 0 {
		return nil, LoadedFile_Invalid
	}
	if file_size > size_limit {
		return nil, LoadedFile_FileTooLarge
	}
	if file_size == 0 {
		return nil, LoadedFile_Empty
	}

	data := make([]u8, int(file_size) + 1, a)
	bytes_read: int
	if !confine_read(h, raw_data(data), int(file_size), &bytes_read) {
		delete(data, a)
		return nil, LoadedFile_Invalid
	}
	data[bytes_read] = 0
	if bytes_read == 0 {
		delete(data, a)
		return nil, LoadedFile_Empty
	}
	return data[:bytes_read], LoadedFile_None
}

@(private = "file")
package_source_pos :: proc(f: ^AstFile, pos: odin_tokenizer.Pos) -> TokenPos {
	column := pos.column
	source := ([^]u8)(f.tokenizer.loaded_file.data)
	if start := pos.offset - pos.column + 1;
	   start >= 0 &&
	   start <= pos.offset &&
	   pos.offset <= int(f.tokenizer.loaded_file.size) {
		column = utf8.rune_count_in_string(string(source[start:pos.offset])) + 1
	}
	return TokenPos {
		f.id,
		i32(pos.offset),
		i32(max(pos.line, 1)),
		i32(max(column, 1)),
	}
}

in_strict_style_packages :: proc(file: ^AstFile) -> bool {
	if file == nil {
		return true
	}

	if file.pkg == nil {
		return true
	}

	if file.pkg_decl == nil {
		return true
	}

	if len(build_context.strict_style_packages.entries) == 0 {
		return true
	}

	pkg_name: string
	if len(file.pkg.name) > 0 {
		pkg_name = file.pkg.name
	} else if file.pkg_decl.kind == Ast_PackageDecl {
		name_token := file.pkg_decl.PackageDecl.name
		if name_token.kind == Token_Ident {
			pkg_name = name_token.string
		}
	}

	if len(pkg_name) == 0 {
		return true
	}
	return string_set_exists(&build_context.strict_style_packages, pkg_name)
}
in_vet_packages :: proc(file: ^AstFile) -> bool {
	if file == nil {
		return true
	}

	if file.pkg == nil {
		return true
	}

	if file.pkg_decl == nil {
		return true
	}

	if len(build_context.vet_packages.entries) == 0 {
		return true
	}

	pkg_name: string
	if len(file.pkg.name) > 0 {
		pkg_name = file.pkg.name
	} else if file.pkg_decl.kind == Ast_PackageDecl {
		name_token := file.pkg_decl.PackageDecl.name
		if name_token.kind == Token_Ident {
			pkg_name = name_token.string
		}
	}

	if len(pkg_name) == 0 {
		return true
	}
	return string_set_exists(&build_context.vet_packages, pkg_name)
}
is_strict_style :: proc(file: ^AstFile) -> bool {
	return build_context.strict_style && in_strict_style_packages(file)
}
ast_file_vet_flags :: proc(f: ^AstFile) -> u64 {
	if f != nil && f.vet_flags_set {
		return f.vet_flags
	}

	found := in_vet_packages(f)
	if found {
		return build_context.vet_flags
	}
	return 0
}
ast_file_analysis_flags :: proc(f: ^AstFile) -> u64 {
	if f != nil && f.analysis_flags_set {
		return f.analysis_flags
	}
	return AnalysisFlag_All &~ build_context.no_analysis_flags
}
ast_file_analysis :: proc(f: ^AstFile, flag: AnalysisFlags) -> bool {
	return (ast_file_analysis_flags(f) & flag) != 0
}
analysis_in_use :: proc(flag: AnalysisFlags) -> bool {
	return(
		(build_context.no_analysis_flags & flag) == 0 ||
		(sync.atomic_load_explicit(&global_tagged_analysis_flags, .Relaxed) &
				flag) !=
			0 \
	)
}
ast_file_vet_style :: proc(f: ^AstFile) -> bool {
	return (ast_file_vet_flags(f) & VetFlag_Style) != 0
}
ast_file_vet_deprecated :: proc(f: ^AstFile) -> bool {
	return (ast_file_vet_flags(f) & VetFlag_Deprecated) != 0
}
ast_file_vet_explicit_allocators :: proc(f: ^AstFile) -> bool {
	return (ast_file_vet_flags(f) & VetFlag_ExplicitAllocators) != 0
}
file_allow_newline :: proc(f: ^AstFile) -> bool {
	is_strict := is_strict_style(f) || ast_file_vet_style(f)
	return !is_strict
}
get_file_line_as_string :: proc(pos: TokenPos, offset_: ^i32) -> gbString {
	file := thread_safe_get_ast_file_from_id(pos.file_id)
	if file == nil {
		return {}
	}
	start := file.tokenizer.start
	end := file.tokenizer.end
	if start == end {
		return {}
	}
	src := ([^]byte)(start)[:int(uintptr(end) - uintptr(start))]

	offset := int(pos.offset)
	if pos.line != 0 && offset == 0 {
		for i: i32 = 1; i < pos.line; i += 1 {
			for offset < len(src) {
				c := src[offset]
				offset += 1
				if c == '\n' {
					break
				}
			}
		}
		for i: i32 = 1; i < pos.column; i += 1 {
			if offset == len(src) {
				return {}
			}
			if (src[offset] & 0x80) != 0 {
				_, width := utf8.decode_rune(src[offset:])
				offset += width
			} else {
				offset += 1
			}
		}
	}

	if len(src) < offset {
		return {}
	}

	// a column past the first cannot belong to a line the offset has already left
	if offset > 0 && pos.column > 1 && src[offset - 1] == '\n' {
		offset -= 1
	}

	line_start := offset
	line_end := offset
	if offset > 0 && line_start < len(src) && src[line_start] == '\n' {
		// Prevent an error token that starts at the boundary of a line that
		// leads to an empty line from advancing off its line.
		line_start -= 1
	}
	for line_start >= 0 {
		if line_start < len(src) && src[line_start] == '\n' {
			line_start += 1
			break
		}
		line_start -= 1
	}
	if line_start == -1 {
		// Prevent an error on the first line from stepping behind the boundary
		// of the text.
		line_start += 1
	}

	for line_end < len(src) && src[line_end] != '\n' {
		line_end += 1
	}
	for line_end > line_start && is_whitespace(src[line_end - 1]) {
		line_end -= 1
	}
	for line_end > line_start && src[line_end - 1] == 0 {
		line_end -= 1
	}
	for line_start < line_end && is_whitespace(src[line_start]) {
		line_start += 1
	}

	if offset_ != nil {
		offset_^ = i32(offset - line_start)
	}
	return gb_string_make(heap_allocator(), string(src[line_start:line_end]))

	is_whitespace :: proc(c: byte) -> bool {
		return c == ' ' || c == '\t' || c == '\n' || c == '\r'
	}
}
ast_node_size :: proc(kind: AstKind) -> int {
	size := int(offset_of(Ast, Ident)) + ast_variant_sizes[kind]
	return mem.align_forward_int(size, align_of(rawptr))
}
// gb_global std::atomic<isize> global_total_node_memory_allocated;
// NOTE(bill): And this below is why is I/we need a new language! Discriminated unions are a pain in C/C++
alloc_ast_node :: proc(f: ^AstFile, kind: AstKind) -> ^Ast {
	size := ast_node_size(kind)

	data, err := mem.alloc(size, 8, permanent_allocator())
	shim_alloc_assert(err)
	node := (^Ast)(data)
	node.kind = kind
	node.file_id = f.id if f != nil else 0

	// global_total_node_memory_allocated.fetch_add(size);

	return node
}
clone_ast_array_dynamic :: proc(
	array: [dynamic]^Ast,
	f: ^AstFile,
) -> [dynamic]^Ast {
	result: [dynamic]^Ast
	if len(array) > 0 {
		result = make([dynamic]^Ast, len(array), ast_allocator(nil))
		for item, i in array {
			result[i] = clone_ast(item, f)
		}
	}
	return result
}
clone_ast_array_slice :: proc(array: []^Ast, f: ^AstFile) -> []^Ast {
	result: []^Ast
	if len(array) > 0 {
		result = make([]^Ast, len(array), ast_allocator(nil))
		copy(result, array)
		for item, i in array {
			result[i] = clone_ast(item, f)
		}
	}
	return result
}
clone_ast_array :: proc {
	clone_ast_array_dynamic,
	clone_ast_array_slice,
}
clone_ast :: proc(node: ^Ast, f: ^AstFile = nil) -> ^Ast {
	if node == nil {
		return nil
	}
	f := f
	if f == nil {
		if sync.atomic_load_explicit(&g_parsing_done, .Relaxed) {
			f = Ast_file(node)
		} else {
			f = Ast_thread_safe_file(node)
		}
	}
	n := alloc_ast_node(f, node.kind)
	size := ast_node_size(node.kind)
	copy(([^]byte)(n)[:size], ([^]byte)(node)[:size])

	#partial switch n.kind {
	case:
		fmt.panicf("Unhandled Ast %s", ast_strings[n.kind])

	case Ast_Invalid:
	case Ast_Ident:
		sync.atomic_store(&n.Ident.entity, nil)
	case Ast_Implicit:
	case Ast_Uninit:
	case Ast_BasicLit:
	case Ast_BasicDirective:

	case Ast_PolyType:
		n.PolyType.type = clone_ast(n.PolyType.type, f)
		n.PolyType.specialization = clone_ast(n.PolyType.specialization, f)
	case Ast_Ellipsis:
		n.Ellipsis.expr = clone_ast(n.Ellipsis.expr, f)
	case Ast_ProcGroup:
		n.ProcGroup.args = clone_ast_array(n.ProcGroup.args, f)
	case Ast_AsmGroup:
		n.AsmGroup.args = clone_ast_array(n.AsmGroup.args, f)
	case Ast_ProcLit:
		n.ProcLit.type = clone_ast(n.ProcLit.type, f)
		n.ProcLit.body = clone_ast(n.ProcLit.body, f)
		n.ProcLit.where_clauses = clone_ast_array(n.ProcLit.where_clauses, f)
	case Ast_CompoundLit:
		n.CompoundLit.type = clone_ast(n.CompoundLit.type, f)
		n.CompoundLit.elems = clone_ast_array(n.CompoundLit.elems, f)

	case Ast_BadExpr:
	case Ast_TagExpr:
		n.TagExpr.expr = clone_ast(n.TagExpr.expr, f)
	case Ast_UnaryExpr:
		n.UnaryExpr.expr = clone_ast(n.UnaryExpr.expr, f)
	case Ast_BinaryExpr:
		n.BinaryExpr.left = clone_ast(n.BinaryExpr.left, f)
		n.BinaryExpr.right = clone_ast(n.BinaryExpr.right, f)
	case Ast_ParenExpr:
		n.ParenExpr.expr = clone_ast(n.ParenExpr.expr, f)
	case Ast_SelectorExpr:
		n.SelectorExpr.expr = clone_ast(n.SelectorExpr.expr, f)
		n.SelectorExpr.selector = clone_ast(n.SelectorExpr.selector, f)
	case Ast_ImplicitSelectorExpr:
		n.ImplicitSelectorExpr.selector = clone_ast(
			n.ImplicitSelectorExpr.selector,
			f,
		)
	case Ast_SelectorCallExpr:
		n.SelectorCallExpr.expr = clone_ast(n.SelectorCallExpr.expr, f)
		n.SelectorCallExpr.call = clone_ast(n.SelectorCallExpr.call, f)
	case Ast_IndexExpr:
		n.IndexExpr.expr = clone_ast(n.IndexExpr.expr, f)
		n.IndexExpr.index = clone_ast(n.IndexExpr.index, f)
	case Ast_MatrixIndexExpr:
		n.MatrixIndexExpr.expr = clone_ast(n.MatrixIndexExpr.expr, f)
		n.MatrixIndexExpr.row_index = clone_ast(n.MatrixIndexExpr.row_index, f)
		n.MatrixIndexExpr.column_index = clone_ast(
			n.MatrixIndexExpr.column_index,
			f,
		)
	case Ast_DerefExpr:
		n.DerefExpr.expr = clone_ast(n.DerefExpr.expr, f)
	case Ast_SliceExpr:
		n.SliceExpr.expr = clone_ast(n.SliceExpr.expr, f)
		n.SliceExpr.low = clone_ast(n.SliceExpr.low, f)
		n.SliceExpr.high = clone_ast(n.SliceExpr.high, f)
	case Ast_CallExpr:
		n.CallExpr.proc_ = clone_ast(n.CallExpr.proc_, f)
		n.CallExpr.args = clone_ast_array(n.CallExpr.args, f)

	case Ast_FieldValue:
		n.FieldValue.field = clone_ast(n.FieldValue.field, f)
		n.FieldValue.value = clone_ast(n.FieldValue.value, f)

	case Ast_EnumFieldValue:
		n.EnumFieldValue.name = clone_ast(n.EnumFieldValue.name, f)
		n.EnumFieldValue.value = clone_ast(n.EnumFieldValue.value, f)

	case Ast_TernaryIfExpr:
		n.TernaryIfExpr.x = clone_ast(n.TernaryIfExpr.x, f)
		n.TernaryIfExpr.cond = clone_ast(n.TernaryIfExpr.cond, f)
		n.TernaryIfExpr.y = clone_ast(n.TernaryIfExpr.y, f)
	case Ast_TernaryWhenExpr:
		n.TernaryWhenExpr.x = clone_ast(n.TernaryWhenExpr.x, f)
		n.TernaryWhenExpr.cond = clone_ast(n.TernaryWhenExpr.cond, f)
		n.TernaryWhenExpr.y = clone_ast(n.TernaryWhenExpr.y, f)
	case Ast_OrElseExpr:
		n.OrElseExpr.x = clone_ast(n.OrElseExpr.x, f)
		n.OrElseExpr.y = clone_ast(n.OrElseExpr.y, f)
	case Ast_OrReturnExpr:
		n.OrReturnExpr.expr = clone_ast(n.OrReturnExpr.expr, f)
	case Ast_OrBranchExpr:
		n.OrBranchExpr.label = clone_ast(n.OrBranchExpr.label, f)
		n.OrBranchExpr.expr = clone_ast(n.OrBranchExpr.expr, f)
	case Ast_TypeAssertion:
		n.TypeAssertion.expr = clone_ast(n.TypeAssertion.expr, f)
		n.TypeAssertion.type = clone_ast(n.TypeAssertion.type, f)
	case Ast_TypeCast:
		n.TypeCast.type = clone_ast(n.TypeCast.type, f)
		n.TypeCast.expr = clone_ast(n.TypeCast.expr, f)
	case Ast_AutoCast:
		n.AutoCast.expr = clone_ast(n.AutoCast.expr, f)

	case Ast_BadStmt:
	case Ast_EmptyStmt:
	case Ast_ExprStmt:
		n.ExprStmt.expr = clone_ast(n.ExprStmt.expr, f)
	case Ast_AssignStmt:
		n.AssignStmt.lhs = clone_ast_array(n.AssignStmt.lhs, f)
		n.AssignStmt.rhs = clone_ast_array(n.AssignStmt.rhs, f)
	case Ast_BlockStmt:
		n.BlockStmt.label = clone_ast(n.BlockStmt.label, f)
		n.BlockStmt.stmts = clone_ast_array(n.BlockStmt.stmts, f)
	case Ast_IfStmt:
		n.IfStmt.label = clone_ast(n.IfStmt.label, f)
		n.IfStmt.init = clone_ast(n.IfStmt.init, f)
		n.IfStmt.cond = clone_ast(n.IfStmt.cond, f)
		n.IfStmt.body = clone_ast(n.IfStmt.body, f)
		n.IfStmt.else_stmt = clone_ast(n.IfStmt.else_stmt, f)
	case Ast_WhenStmt:
		n.WhenStmt.cond = clone_ast(n.WhenStmt.cond, f)
		n.WhenStmt.body = clone_ast(n.WhenStmt.body, f)
		n.WhenStmt.else_stmt = clone_ast(n.WhenStmt.else_stmt, f)
	case Ast_ReturnStmt:
		n.ReturnStmt.results = clone_ast_array(n.ReturnStmt.results, f)
	case Ast_ForStmt:
		n.ForStmt.label = clone_ast(n.ForStmt.label, f)
		n.ForStmt.init = clone_ast(n.ForStmt.init, f)
		n.ForStmt.cond = clone_ast(n.ForStmt.cond, f)
		n.ForStmt.post = clone_ast(n.ForStmt.post, f)
		n.ForStmt.body = clone_ast(n.ForStmt.body, f)
	case Ast_RangeStmt:
		n.RangeStmt.label = clone_ast(n.RangeStmt.label, f)
		n.RangeStmt.init = clone_ast(n.RangeStmt.init, f)
		n.RangeStmt.vals = clone_ast_array(n.RangeStmt.vals, f)
		n.RangeStmt.expr = clone_ast(n.RangeStmt.expr, f)
		n.RangeStmt.body = clone_ast(n.RangeStmt.body, f)
	case Ast_UnrollRangeStmt:
		n.UnrollRangeStmt.args = clone_ast_array(n.UnrollRangeStmt.args, f)
		n.UnrollRangeStmt.init = clone_ast(n.UnrollRangeStmt.init, f)
		n.UnrollRangeStmt.val0 = clone_ast(n.UnrollRangeStmt.val0, f)
		n.UnrollRangeStmt.val1 = clone_ast(n.UnrollRangeStmt.val1, f)
		n.UnrollRangeStmt.expr = clone_ast(n.UnrollRangeStmt.expr, f)
		n.UnrollRangeStmt.body = clone_ast(n.UnrollRangeStmt.body, f)
	case Ast_CaseClause:
		n.CaseClause.list = clone_ast_array(n.CaseClause.list, f)
		n.CaseClause.stmts = clone_ast_array(n.CaseClause.stmts, f)
		n.CaseClause.implicit_entity = nil
	case Ast_SwitchStmt:
		n.SwitchStmt.label = clone_ast(n.SwitchStmt.label, f)
		n.SwitchStmt.init = clone_ast(n.SwitchStmt.init, f)
		n.SwitchStmt.tag = clone_ast(n.SwitchStmt.tag, f)
		n.SwitchStmt.body = clone_ast(n.SwitchStmt.body, f)
	case Ast_TypeSwitchStmt:
		n.TypeSwitchStmt.label = clone_ast(n.TypeSwitchStmt.label, f)
		n.TypeSwitchStmt.tag = clone_ast(n.TypeSwitchStmt.tag, f)
		n.TypeSwitchStmt.body = clone_ast(n.TypeSwitchStmt.body, f)
	case Ast_DeferStmt:
		n.DeferStmt.stmt = clone_ast(n.DeferStmt.stmt, f)
	case Ast_BranchStmt:
		n.BranchStmt.label = clone_ast(n.BranchStmt.label, f)
	case Ast_UsingStmt:
		n.UsingStmt.list = clone_ast_array(n.UsingStmt.list, f)

	case Ast_BadDecl:

	case Ast_ForeignBlockDecl:
		n.ForeignBlockDecl.foreign_library = clone_ast(
			n.ForeignBlockDecl.foreign_library,
			f,
		)
		n.ForeignBlockDecl.body = clone_ast(n.ForeignBlockDecl.body, f)
		n.ForeignBlockDecl.attributes = clone_ast_array(
			n.ForeignBlockDecl.attributes,
			f,
		)
	case Ast_Label:
		n.Label.name = clone_ast(n.Label.name, f)
	case Ast_ValueDecl:
		n.ValueDecl.names = clone_ast_array(n.ValueDecl.names, f)
		n.ValueDecl.type = clone_ast(n.ValueDecl.type, f)
		n.ValueDecl.values = clone_ast_array(n.ValueDecl.values, f)
		n.ValueDecl.attributes = clone_ast_array(n.ValueDecl.attributes, f)

	case Ast_Attribute:
		n.Attribute.elems = clone_ast_array(n.Attribute.elems, f)
	case Ast_Field:
		n.Field.names = clone_ast_array(n.Field.names, f)
		n.Field.type = clone_ast(n.Field.type, f)
	case Ast_BitFieldField:
		n.BitFieldField.name = clone_ast(n.BitFieldField.name, f)
		n.BitFieldField.type = clone_ast(n.BitFieldField.type, f)
		n.BitFieldField.bit_size = clone_ast(n.BitFieldField.bit_size, f)
	case Ast_FieldList:
		n.FieldList.list = clone_ast_array(n.FieldList.list, f)

	case Ast_TypeidType:
		n.TypeidType.specialization = clone_ast(n.TypeidType.specialization, f)
	case Ast_HelperType:
		n.HelperType.type = clone_ast(n.HelperType.type, f)
	case Ast_DistinctType:
		n.DistinctType.type = clone_ast(n.DistinctType.type, f)
	case Ast_ProcType:
		n.ProcType.params = clone_ast(n.ProcType.params, f)
		n.ProcType.results = clone_ast(n.ProcType.results, f)
	case Ast_RelativeType:
		n.RelativeType.tag = clone_ast(n.RelativeType.tag, f)
		n.RelativeType.type = clone_ast(n.RelativeType.type, f)
	case Ast_PointerType:
		n.PointerType.type = clone_ast(n.PointerType.type, f)
		n.PointerType.tag = clone_ast(n.PointerType.tag, f)
	case Ast_MultiPointerType:
		n.MultiPointerType.type = clone_ast(n.MultiPointerType.type, f)
	case Ast_ArrayType:
		n.ArrayType.count = clone_ast(n.ArrayType.count, f)
		n.ArrayType.elem = clone_ast(n.ArrayType.elem, f)
		n.ArrayType.tag = clone_ast(n.ArrayType.tag, f)
	case Ast_DynamicArrayType:
		n.DynamicArrayType.elem = clone_ast(n.DynamicArrayType.elem, f)
		n.DynamicArrayType.tag = clone_ast(n.DynamicArrayType.tag, f)
	case Ast_FixedCapacityDynamicArrayType:
		n.FixedCapacityDynamicArrayType.elem = clone_ast(
			n.FixedCapacityDynamicArrayType.elem,
			f,
		)
		n.FixedCapacityDynamicArrayType.capacity = clone_ast(
			n.FixedCapacityDynamicArrayType.capacity,
			f,
		)
		n.FixedCapacityDynamicArrayType.tag = clone_ast(
			n.FixedCapacityDynamicArrayType.tag,
			f,
		)
	case Ast_StructType:
		n.StructType.fields = clone_ast_array(n.StructType.fields, f)
		n.StructType.polymorphic_params = clone_ast(
			n.StructType.polymorphic_params,
			f,
		)
		n.StructType.align = clone_ast(n.StructType.align, f)
		n.StructType.min_field_align = clone_ast(n.StructType.min_field_align, f)
		n.StructType.max_field_align = clone_ast(n.StructType.max_field_align, f)
		n.StructType.where_clauses = clone_ast_array(n.StructType.where_clauses, f)
	case Ast_UnionType:
		n.UnionType.variants = clone_ast_array(n.UnionType.variants, f)
		n.UnionType.polymorphic_params = clone_ast(
			n.UnionType.polymorphic_params,
			f,
		)
		n.UnionType.where_clauses = clone_ast_array(n.UnionType.where_clauses, f)
	case Ast_EnumType:
		n.EnumType.base_type = clone_ast(n.EnumType.base_type, f)
		n.EnumType.fields = clone_ast_array(n.EnumType.fields, f)
	case Ast_BitSetType:
		n.BitSetType.elem = clone_ast(n.BitSetType.elem, f)
		n.BitSetType.underlying = clone_ast(n.BitSetType.underlying, f)
	case Ast_BitFieldType:
		n.BitFieldType.backing_type = clone_ast(n.BitFieldType.backing_type, f)
		n.BitFieldType.fields = clone_ast_array(n.BitFieldType.fields, f)
	case Ast_MapType:
		n.MapType.count = clone_ast(n.MapType.count, f)
		n.MapType.key = clone_ast(n.MapType.key, f)
		n.MapType.value = clone_ast(n.MapType.value, f)
	case Ast_MatrixType:
		n.MatrixType.row_count = clone_ast(n.MatrixType.row_count, f)
		n.MatrixType.column_count = clone_ast(n.MatrixType.column_count, f)
		n.MatrixType.elem = clone_ast(n.MatrixType.elem, f)

	case Ast_AsmTemplate:
		n.AsmTemplate.signature = clone_ast(n.AsmTemplate.signature, f)
		n.AsmTemplate.specs = clone_ast_array(n.AsmTemplate.specs, f)
		n.AsmTemplate.clobbers = clone_ast_array(n.AsmTemplate.clobbers, f)
		n.AsmTemplate.instructions = clone_ast_array(n.AsmTemplate.instructions, f)
		n.AsmTemplate.anonymous_entity = nil
	case Ast_AsmRegister:
	case Ast_AsmSpec:
		n.AsmSpec.name = clone_ast(n.AsmSpec.name, f)
		n.AsmSpec.tied_name = clone_ast(n.AsmSpec.tied_name, f)
		n.AsmSpec.type = clone_ast(n.AsmSpec.type, f)
		n.AsmSpec.value = clone_ast(n.AsmSpec.value, f)
		n.AsmSpec.directives = clone_ast_array(n.AsmSpec.directives, f)
	case Ast_AsmClobber:
		n.AsmClobber.value = clone_ast(n.AsmClobber.value, f)
	case Ast_AsmLabelDecl:
		n.AsmLabelDecl.name = clone_ast(n.AsmLabelDecl.name, f)
	case Ast_AsmInstruction:
		n.AsmInstruction.name = clone_ast(n.AsmInstruction.name, f)
		n.AsmInstruction.operands = clone_ast_array(n.AsmInstruction.operands, f)
		n.AsmInstruction.facts = nil
	case Ast_AsmMemoryTerm:
		n.AsmMemoryTerm.operand = clone_ast(n.AsmMemoryTerm.operand)
		n.AsmMemoryTerm.scale = clone_ast(n.AsmMemoryTerm.scale)
	case Ast_AsmMemoryOperand:
		n.AsmMemoryOperand.segment_override = clone_ast(
			n.AsmMemoryOperand.segment_override,
			f,
		)
		n.AsmMemoryOperand.terms = clone_ast_array(n.AsmMemoryOperand.terms, f)
		n.AsmMemoryOperand.classify = {} // NOTE(bill): It needs to be re-classified after a clone
		n.AsmMemoryOperand.type = clone_ast(n.AsmMemoryOperand.type, f)
	case Ast_AsmRegisterGroup:
		n.AsmRegisterGroup.registers = clone_ast_array(
			n.AsmRegisterGroup.registers,
			f,
		)
		n.AsmRegisterGroup.type = clone_ast(n.AsmRegisterGroup.type, f)
	case Ast_AsmDirective:
		n.AsmDirective.operands = clone_ast_array(n.AsmDirective.operands, f)
	}
	return n
}

error_ast :: proc(node: ^Ast, fmt: cstring, args: ..any) {
	token: Token
	end_pos: TokenPos
	if node != nil {
		token = ast_token(node)
		end_pos = ast_end_pos(node)
	}

	error_va(token.pos, end_pos, fmt, args)
	if node != nil && node.file_id != 0 {
		f := Ast_thread_safe_file(node)
		f.error_count += 1
	}
}
error_range :: proc(start, end: TokenPos, fmt: cstring, args: ..any) {
	assert(start.file_id == end.file_id)
	assert(start.line == end.line)
	assert(start.column <= end.column)
	assert(start.offset <= end.offset)

	error_va(start, end, fmt, args)
	if start.file_id != 0 {
		f := thread_safe_get_ast_file_from_id(start.file_id)
		f.error_count += 1
	}
}
syntax_error_with_verbose_ast :: proc(node: ^Ast, fmt: cstring, args: ..any) {
	token: Token
	end_pos: TokenPos
	if node != nil {
		token = ast_token(node)
		end_pos = ast_end_pos(node)
	}

	syntax_error_with_verbose_va(token.pos, end_pos, fmt, args)
	if node != nil && node.file_id != 0 {
		f := Ast_thread_safe_file(node)
		f.error_count += 1
	}
}
error_no_newline :: proc(node: ^Ast, fmt: cstring, args: ..any) {
	token: Token
	if node != nil {
		token = ast_token(node)
	}
	error_no_newline_va(token.pos, fmt, args)
	if node != nil && node.file_id != 0 {
		f := Ast_thread_safe_file(node)
		f.error_count += 1
	}
}
warning_ast :: proc(node: ^Ast, fmt: cstring, args: ..any) {
	token: Token
	end_pos: TokenPos
	if node != nil {
		token = ast_token(node)
		end_pos = ast_end_pos(node)
	}
	warning_va(token.pos, end_pos, fmt, args)
}
syntax_error_ast :: proc(node: ^Ast, fmt: cstring, args: ..any) {
	token: Token
	end_pos: TokenPos
	if node != nil {
		token = ast_token(node)
		end_pos = ast_end_pos(node)
	}
	syntax_error_va(token.pos, end_pos, fmt, args)
	if node != nil && node.file_id != 0 {
		f := Ast_thread_safe_file(node)
		f.error_count += 1
	}
}

ast_node_expect :: proc(node: ^Ast, kind: AstKind) -> bool {
	if node.kind != kind {
		syntax_error(
			node,
			"Expected %s, got %s",
			ast_strings[kind],
			ast_strings[node.kind],
		)
		return false
	}
	return true
}
ast_node_expect2 :: proc(node: ^Ast, kind0, kind1: AstKind) -> bool {
	if node.kind != kind0 && node.kind != kind1 {
		syntax_error(
			node,
			"Expected %s or %s, got %s",
			ast_strings[kind0],
			ast_strings[kind1],
			ast_strings[node.kind],
		)
		return false
	}
	return true
}
ast_bad_expr :: proc(f: ^AstFile, begin, end: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_BadExpr)
	result.BadExpr.begin = begin
	result.BadExpr.end = end
	return result
}
ast_tag_expr :: proc(f: ^AstFile, token, name: Token, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_TagExpr)
	result.TagExpr.token = token
	result.TagExpr.name = name
	result.TagExpr.expr = expr
	return result
}
ast_unary_expr :: proc(f: ^AstFile, op: Token, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_UnaryExpr)

	if expr != nil {
		#partial switch expr.kind {
		case Ast_OrReturnExpr:
			syntax_error_with_verbose_ast(
				expr,
				"'or_return' within an unary expression not wrapped in parentheses (...)",
			)
		case Ast_OrBranchExpr:
			syntax_error_with_verbose_ast(
				expr,
				"'%s' within an unary expression not wrapped in parentheses (...)",
				expr.OrBranchExpr.token.string,
			)
		}
	}

	result.UnaryExpr.op = op
	result.UnaryExpr.expr = expr
	return result
}
ast_binary_expr :: proc(f: ^AstFile, op: Token, left, right: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_BinaryExpr)
	left, right := left, right

	if left == nil {
		syntax_error(op, "No lhs expression for binary expression '%s'", op.string)
		left = ast_bad_expr(f, op, op)
	}
	if right == nil {
		syntax_error(op, "No rhs expression for binary expression '%s'", op.string)
		right = ast_bad_expr(f, op, op)
	}

	if left != nil {
		#partial switch left.kind {
		case Ast_OrReturnExpr:
			syntax_error_with_verbose_ast(
				left,
				"'or_return' within a binary expression not wrapped in parentheses (...)",
			)
		case Ast_OrBranchExpr:
			syntax_error_with_verbose_ast(
				left,
				"'%s' within a binary expression not wrapped in parentheses (...)",
				left.OrBranchExpr.token.string,
			)
		}
	}
	if right != nil {
		#partial switch right.kind {
		case Ast_OrReturnExpr:
			syntax_error_with_verbose_ast(
				right,
				"'or_return' within a binary expression not wrapped in parentheses (...)",
			)
		case Ast_OrBranchExpr:
			syntax_error_with_verbose_ast(
				right,
				"'%s' within a binary expression not wrapped in parentheses (...)",
				right.OrBranchExpr.token.string,
			)
		}
	}

	result.BinaryExpr.op = op
	result.BinaryExpr.left = left
	result.BinaryExpr.right = right

	return result
}
ast_paren_expr :: proc(f: ^AstFile, expr: ^Ast, open, close: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_ParenExpr)
	result.ParenExpr.expr = expr
	result.ParenExpr.open = open
	result.ParenExpr.close = close
	return result
}
ast_call_expr :: proc(
	f: ^AstFile,
	proc_: ^Ast,
	args: [dynamic]^Ast,
	open, close, ellipsis: Token,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_CallExpr)
	result.CallExpr.proc_ = proc_
	result.CallExpr.args = args[:]
	result.CallExpr.open = open
	result.CallExpr.close = close
	result.CallExpr.ellipsis = ellipsis
	return result
}
ast_selector_expr :: proc(
	f: ^AstFile,
	token: Token,
	expr, selector: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_SelectorExpr)
	result.SelectorExpr.token = token
	result.SelectorExpr.expr = expr
	result.SelectorExpr.selector = selector
	return result
}
ast_implicit_selector_expr :: proc(
	f: ^AstFile,
	token: Token,
	selector: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ImplicitSelectorExpr)
	result.ImplicitSelectorExpr.token = token
	result.ImplicitSelectorExpr.selector = selector
	return result
}
ast_selector_call_expr :: proc(
	f: ^AstFile,
	token: Token,
	expr, call: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_SelectorCallExpr)
	result.SelectorCallExpr.token = token
	result.SelectorCallExpr.expr = expr
	result.SelectorCallExpr.call = call
	return result
}
ast_index_expr :: proc(
	f: ^AstFile,
	expr, index: ^Ast,
	open, close: Token,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_IndexExpr)
	result.IndexExpr.expr = expr
	result.IndexExpr.index = index
	result.IndexExpr.open = open
	result.IndexExpr.close = close
	return result
}
ast_slice_expr :: proc(
	f: ^AstFile,
	expr: ^Ast,
	open, close, interval: Token,
	low, high: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_SliceExpr)
	result.SliceExpr.expr = expr
	result.SliceExpr.open = open
	result.SliceExpr.close = close
	result.SliceExpr.interval = interval
	result.SliceExpr.low = low
	result.SliceExpr.high = high
	return result
}
ast_deref_expr :: proc(f: ^AstFile, expr: ^Ast, op: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_DerefExpr)
	result.DerefExpr.expr = expr
	result.DerefExpr.op = op
	return result
}
ast_matrix_index_expr :: proc(
	f: ^AstFile,
	expr: ^Ast,
	open, close, interval: Token,
	row, column: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_MatrixIndexExpr)
	result.MatrixIndexExpr.expr = expr
	result.MatrixIndexExpr.row_index = row
	result.MatrixIndexExpr.column_index = column
	result.MatrixIndexExpr.open = open
	result.MatrixIndexExpr.close = close
	return result
}
ast_ident :: proc(f: ^AstFile, token: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_Ident)
	result.Ident.token = token
	result.Ident.hash = string_hash(token.string)
	result.Ident.interned = string_interner_insert(
		token.string,
		result.Ident.hash,
	)
	return result
}
ast_implicit :: proc(f: ^AstFile, token: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_Implicit)
	result.Implicit = token
	return result
}
ast_uninit :: proc(f: ^AstFile, token: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_Uninit)
	result.Uninit = token
	return result
}
exact_value_from_token :: proc(f: ^AstFile, token: Token) -> ExactValue {
	s := token.string
	string_interner_insert(s)
	#partial switch token.kind {
	case Token_Rune:
		if unquote_string(ast_allocator(f), &s, 0) == 0 {
			syntax_error(token, "Invalid rune literal")
		}
	case Token_String:
		if len(s) >= 6 && (s[:3] == "\"\"\"" || s[:3] == "```") {
			terr, terr_off := unquote_string_triple(
				ast_allocator(f),
				&s,
				strings.index_byte(s, '\r') >= 0,
			)
			if terr != nil {
				prefix := token
				prefix.string = token.string[:clamp(terr_off, 0, len(token.string))]
				pos := token_pos_end(&prefix)
				syntax_error(pos, terr)
			}
		} else if unquote_string(
			   ast_allocator(f),
			   &s,
			   0,
			   len(s) > 0 && s[0] == '`',
		   ) ==
		   0 {
			syntax_error(token, "Invalid string literal")
		}
	}

	value := exact_value_from_basic_literal(token.kind, s)
	if value.kind == ExactValue_Invalid {
		#partial switch token.kind {
		case Token_Integer:
			syntax_error(token, "Invalid integer literal")
		case Token_Float:
			// NOTE(Jeroen): Could be an integer, see `exact_value_float_from_string`
			if strings.index_byte(s, '.') < 0 && strings.index_byte(s, '-') < 0 {
				syntax_error(token, "Invalid integer literal")
			} else {
				syntax_error(token, "Invalid float literal")
			}
		case:
			syntax_error(token, "Invalid token literal")
		}
	}
	return value

	unquote_string_triple :: proc(
		a: Allocator,
		s_: ^string,
		has_carriage_return: bool,
	) -> (
		err: cstring,
		err_offset: int,
	) {
		s := s_^
		n := len(s)
		if n < 6 {
			return "Invalid multi-line string literal", 0
		}

		quote := s[0]
		if quote != '"' && quote != '`' {
			return "Invalid multi-line string literal", 0
		}
		if s[:3] != s[n - 3:] || s[1] != quote || s[2] != quote {
			return "Invalid multi-line string literal", 0
		}

		raw := quote == '`'
		body := s[3:n - 3]

		// Single-line form: no indentation handling
		first_nl := strings.index_byte(body, '\n')
		if first_nl < 0 {
			if has_carriage_return {
				body = strip_carriage_return(a, body)
			}
			if raw {
				s_^ = body
				return nil, -1
			}
			if !unquote_string_triple_content(a, s_, body) {
				return "Invalid escape sequence in string literal", -1
			}
			return nil, -1
		}

		// Opening delimiter's line must be whitespace only.
		for i in 0 ..< first_nl {
			c := body[i]
			if c != ' ' && c != '\t' && c != '\r' {
				return "A multi-line string literal must begin on the line after the opening delimiter",
					3 + i
			}
		}

		// Closing delimiter's line: whitespace after the final newline is the indent prefix.
		last_nl := strings.last_index_byte(body, '\n')
		indent := body[last_nl + 1:]
		for i in 0 ..< len(indent) {
			c := indent[i]
			if c != ' ' && c != '\t' {
				return "The closing delimiter of a multi-line string literal must be on its own line",
					3 + last_nl + 1 + i
			}
		}

		content := body[first_nl + 1:max(first_nl + 1, last_nl)]
		content_base := 3 + first_nl + 1 // token offset of the content start

		dbuf := make([]u8, len(content) + 1, a)
		dlen := 0
		li := 0
		for {
			le := li
			for le < len(content) && content[le] != '\n' {
				le += 1
			}
			line_len := le - li
			if line_len > 0 && content[li + line_len - 1] == '\r' {
				line_len -= 1 // normalize CRLF
			}

			blank := true
			for k in 0 ..< line_len {
				c := content[li + k]
				if c != ' ' && c != '\t' {
					blank = false
					break
				}
			}
			if !blank {
				ws := 0
				for ws < line_len &&
				    (content[li + ws] == ' ' || content[li + ws] == '\t') {
					ws += 1
				}
				ws_end_off := content_base + li + ws

				for k in 0 ..< len(indent) {
					if k >= line_len || content[li + k] != indent[k] {
						lc: u8
						if k < line_len {
							lc = content[li + k]
						}
						delete(dbuf, a)

						if k < line_len && (lc == ' ' || lc == '\t') {
							return "The indentation of this line does not match the closing delimiter of the multi-line string literal",
								ws_end_off
						}
						return "This line is indented less than the closing delimiter of the multi-line string literal",
							ws_end_off
					}
				}
				dlen += copy(dbuf[dlen:], content[li + len(indent):li + line_len])
			}
			if le >= len(content) {
				break
			}
			dbuf[dlen] = '\n'
			dlen += 1
			li = le + 1
		}

		di := string(dbuf[:dlen])
		if raw {
			s_^ = di
			return nil, -1
		}
		if !unquote_string_triple_content(a, s_, di) {
			return "Invalid escape sequence in string literal", -1
		}
		return nil, -1
	}

	unquote_string_triple_content :: proc(
		a: Allocator,
		s_: ^string,
		s: string,
	) -> bool {
		if strings.index_byte(s, '\\') < 0 {
			s_^ = s
			return true
		}

		s := s
		buf := make([]u8, 3 * len(s) / 2 + 1, a)
		offset := 0
		for len(s) > 0 {
			tail_string: string
			r: rune
			multiple_bytes := false
			// NOTE: quote==0 makes unquote_char treat `"` as an ordinary byte
			// (it only rejects a bare quote when quote is '"' or '\''), while
			// `\\` escapes — including `\"` — are still handled.
			if !unquote_char(s, 0, &r, &multiple_bytes, &tail_string) {
				delete(buf, a)
				return false
			}
			s = tail_string
			if r < 0x80 || !multiple_bytes {
				buf[offset] = u8(r)
				offset += 1
			} else {
				rune_temp, size := utf8.encode_rune(r)
				offset += copy(buf[offset:], rune_temp[:size])
			}
		}
		s_^ = string(buf[:offset])
		return true
	}
}
string_value_from_token :: proc(f: ^AstFile, token: Token) -> string {
	value := exact_value_from_token(f, token)
	str: string
	if value.kind == ExactValue_String {
		str = value.value_string
	}
	return str
}
ast_basic_lit :: proc(f: ^AstFile, basic_lit: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_BasicLit)
	result.BasicLit.token = basic_lit
	result.tav.mode = Addressing_Constant
	value := exact_value_from_token(f, basic_lit)
	AstTypeAndValue_set_value(&result.tav, &value)
	return result
}
ast_basic_directive :: proc(f: ^AstFile, token, name: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_BasicDirective)
	result.BasicDirective.token = token
	result.BasicDirective.name = name
	string_interner_insert(name.string)
	if f != nil && strings.has_prefix(name.string, "load") {
		sync.atomic_add(&f.seen_load_directive_count, 1)
	}
	return result
}
ast_ellipsis :: proc(f: ^AstFile, token: Token, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_Ellipsis)
	result.Ellipsis.token = token
	result.Ellipsis.expr = expr
	return result
}
ast_proc_group :: proc(
	f: ^AstFile,
	token, open, close: Token,
	args: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ProcGroup)
	result.ProcGroup.token = token
	result.ProcGroup.open = open
	result.ProcGroup.close = close
	result.ProcGroup.args = args[:]
	return result
}
ast_asm_group :: proc(
	f: ^AstFile,
	token, open, close: Token,
	args: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_AsmGroup)
	result.AsmGroup.token = token
	result.AsmGroup.open = open
	result.AsmGroup.close = close
	result.AsmGroup.args = args[:]
	return result
}
ast_proc_lit :: proc(
	f: ^AstFile,
	type, body: ^Ast,
	tags: u64,
	where_token: Token,
	where_clauses: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ProcLit)
	result.ProcLit.type = type
	result.ProcLit.body = body
	result.ProcLit.tags = tags
	result.ProcLit.where_token = where_token
	result.ProcLit.where_clauses = where_clauses[:]
	return result
}
ast_field_value :: proc(f: ^AstFile, field, value: ^Ast, eq: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_FieldValue)
	result.FieldValue.field = field
	result.FieldValue.value = value
	result.FieldValue.eq = eq
	return result
}
ast_enum_field_value :: proc(
	f: ^AstFile,
	name, value: ^Ast,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_EnumFieldValue)
	result.EnumFieldValue.name = name
	result.EnumFieldValue.value = value
	result.EnumFieldValue.docs = docs
	result.EnumFieldValue.comment = comment
	return result
}
ast_compound_lit :: proc(
	f: ^AstFile,
	type: ^Ast,
	elems: [dynamic]^Ast,
	open, close: Token,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_CompoundLit)
	result.CompoundLit.type = type
	result.CompoundLit.elems = elems[:]
	result.CompoundLit.open = open
	result.CompoundLit.close = close
	return result
}
ast_ternary_if_expr :: proc(f: ^AstFile, x, cond, y: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_TernaryIfExpr)
	result.TernaryIfExpr.x = x
	result.TernaryIfExpr.cond = cond
	result.TernaryIfExpr.y = y
	return result
}
ast_ternary_when_expr :: proc(f: ^AstFile, x, cond, y: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_TernaryWhenExpr)
	result.TernaryWhenExpr.x = x
	result.TernaryWhenExpr.cond = cond
	result.TernaryWhenExpr.y = y
	return result
}
ast_or_else_expr :: proc(f: ^AstFile, x: ^Ast, token: Token, y: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_OrElseExpr)
	result.OrElseExpr.x = x
	result.OrElseExpr.token = token
	result.OrElseExpr.y = y
	return result
}
ast_or_return_expr :: proc(f: ^AstFile, expr: ^Ast, token: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_OrReturnExpr)
	result.OrReturnExpr.expr = expr
	result.OrReturnExpr.token = token
	return result
}
ast_or_branch_expr :: proc(
	f: ^AstFile,
	expr: ^Ast,
	token: Token,
	label: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_OrBranchExpr)
	result.OrBranchExpr.expr = expr
	result.OrBranchExpr.token = token
	result.OrBranchExpr.label = label
	return result
}
ast_type_assertion :: proc(
	f: ^AstFile,
	expr: ^Ast,
	dot: Token,
	type: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_TypeAssertion)
	result.TypeAssertion.expr = expr
	result.TypeAssertion.dot = dot
	result.TypeAssertion.type = type
	return result
}
ast_type_cast :: proc(f: ^AstFile, token: Token, type, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_TypeCast)
	result.TypeCast.token = token
	result.TypeCast.type = type
	result.TypeCast.expr = expr
	return result
}
ast_auto_cast :: proc(f: ^AstFile, token: Token, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_AutoCast)
	result.AutoCast.token = token
	result.AutoCast.expr = expr
	return result
}
ast_bad_stmt :: proc(f: ^AstFile, begin, end: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_BadStmt)
	result.BadStmt.begin = begin
	result.BadStmt.end = end
	return result
}
ast_empty_stmt :: proc(f: ^AstFile, token: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_EmptyStmt)
	result.EmptyStmt.token = token
	return result
}
ast_expr_stmt :: proc(f: ^AstFile, expr: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_ExprStmt)
	result.ExprStmt.expr = expr
	return result
}
ast_assign_stmt :: proc(
	f: ^AstFile,
	op: Token,
	lhs, rhs: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_AssignStmt)
	result.AssignStmt.op = op
	result.AssignStmt.lhs = lhs[:]
	result.AssignStmt.rhs = rhs[:]
	return result
}
ast_block_stmt :: proc(
	f: ^AstFile,
	stmts: [dynamic]^Ast,
	open, close: Token,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_BlockStmt)
	result.BlockStmt.stmts = stmts[:]
	result.BlockStmt.open = open
	result.BlockStmt.close = close
	return result
}
ast_if_stmt :: proc(
	f: ^AstFile,
	token: Token,
	init, cond, body, else_stmt: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_IfStmt)
	result.IfStmt.token = token
	result.IfStmt.init = init
	result.IfStmt.cond = cond
	result.IfStmt.body = body
	result.IfStmt.else_stmt = else_stmt
	return result
}
ast_when_stmt :: proc(
	f: ^AstFile,
	token: Token,
	cond, body, else_stmt: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_WhenStmt)
	result.WhenStmt.token = token
	result.WhenStmt.cond = cond
	result.WhenStmt.body = body
	result.WhenStmt.else_stmt = else_stmt
	return result
}
ast_return_stmt :: proc(
	f: ^AstFile,
	token: Token,
	results: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ReturnStmt)
	result.ReturnStmt.token = token
	result.ReturnStmt.results = results[:]
	return result
}
ast_for_stmt :: proc(
	f: ^AstFile,
	token: Token,
	init, cond, post, body: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ForStmt)
	result.ForStmt.token = token
	result.ForStmt.init = init
	result.ForStmt.cond = cond
	result.ForStmt.post = post
	result.ForStmt.body = body
	return result
}
ast_range_stmt :: proc(
	f: ^AstFile,
	token: Token,
	init: ^Ast,
	vals: []^Ast,
	in_token: Token,
	expr, body: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_RangeStmt)
	result.RangeStmt.token = token
	result.RangeStmt.init = init
	result.RangeStmt.vals = vals
	result.RangeStmt.in_token = in_token
	result.RangeStmt.expr = expr
	result.RangeStmt.body = body
	return result
}
ast_unroll_range_stmt :: proc(
	f: ^AstFile,
	unroll_token: Token,
	init: ^Ast,
	args: []^Ast,
	for_token: Token,
	val0, val1: ^Ast,
	in_token: Token,
	expr, body: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_UnrollRangeStmt)
	result.UnrollRangeStmt.unroll_token = unroll_token
	result.UnrollRangeStmt.init = init
	result.UnrollRangeStmt.args = args
	result.UnrollRangeStmt.for_token = for_token
	result.UnrollRangeStmt.val0 = val0
	result.UnrollRangeStmt.val1 = val1
	result.UnrollRangeStmt.in_token = in_token
	result.UnrollRangeStmt.expr = expr
	result.UnrollRangeStmt.body = body
	return result
}
ast_switch_stmt :: proc(
	f: ^AstFile,
	token: Token,
	init, tag, body: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_SwitchStmt)
	result.SwitchStmt.token = token
	result.SwitchStmt.init = init
	result.SwitchStmt.tag = tag
	result.SwitchStmt.body = body
	result.SwitchStmt.partial = false
	return result
}
ast_type_switch_stmt :: proc(
	f: ^AstFile,
	token: Token,
	tag, body: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_TypeSwitchStmt)
	result.TypeSwitchStmt.token = token
	result.TypeSwitchStmt.tag = tag
	result.TypeSwitchStmt.body = body
	result.TypeSwitchStmt.partial = false
	return result
}
ast_case_clause :: proc(
	f: ^AstFile,
	token: Token,
	list, stmts: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_CaseClause)
	result.CaseClause.token = token
	result.CaseClause.list = list[:]
	result.CaseClause.stmts = stmts[:]
	return result
}
ast_defer_stmt :: proc(f: ^AstFile, token: Token, stmt: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_DeferStmt)
	result.DeferStmt.token = token
	result.DeferStmt.stmt = stmt
	return result
}
ast_branch_stmt :: proc(f: ^AstFile, token: Token, label: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_BranchStmt)
	result.BranchStmt.token = token
	result.BranchStmt.label = label
	return result
}
ast_using_stmt :: proc(
	f: ^AstFile,
	token: Token,
	list: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_UsingStmt)
	result.UsingStmt.token = token
	result.UsingStmt.list = list[:]
	return result
}
ast_bad_decl :: proc(f: ^AstFile, begin, end: Token) -> ^Ast {
	result := alloc_ast_node(f, Ast_BadDecl)
	result.BadDecl.begin = begin
	result.BadDecl.end = end
	return result
}
ast_field :: proc(
	f: ^AstFile,
	names: [dynamic]^Ast,
	type, default_value: ^Ast,
	flags: u32,
	tag: Token,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_Field)
	result.Field.names = names[:]
	result.Field.type = type
	result.Field.default_value = default_value
	result.Field.flags = flags
	result.Field.tag = tag
	result.Field.docs = docs
	result.Field.comment = comment
	return result
}
ast_bit_field_field :: proc(
	f: ^AstFile,
	name, type, bit_size: ^Ast,
	tag: Token,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_BitFieldField)
	result.BitFieldField.name = name
	result.BitFieldField.type = type
	result.BitFieldField.bit_size = bit_size
	result.BitFieldField.tag = tag
	result.BitFieldField.docs = docs
	result.BitFieldField.comment = comment
	return result
}
ast_field_list :: proc(
	f: ^AstFile,
	token: Token,
	list: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_FieldList)
	result.FieldList.token = token
	result.FieldList.list = list[:]
	return result
}
ast_typeid_type :: proc(
	f: ^AstFile,
	token: Token,
	specialization: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_TypeidType)
	result.TypeidType.token = token
	result.TypeidType.specialization = specialization
	return result
}
ast_helper_type :: proc(f: ^AstFile, token: Token, type: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_HelperType)
	result.HelperType.token = token
	result.HelperType.type = type
	return result
}
ast_distinct_type :: proc(f: ^AstFile, token: Token, type: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_DistinctType)
	result.DistinctType.token = token
	result.DistinctType.type = type
	return result
}
ast_poly_type :: proc(
	f: ^AstFile,
	token: Token,
	type, specialization: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_PolyType)
	result.PolyType.token = token
	result.PolyType.type = type
	result.PolyType.specialization = specialization
	return result
}
ast_proc_type :: proc(
	f: ^AstFile,
	token: Token,
	params, results: ^Ast,
	tags: u64,
	calling_convention: ProcCallingConvention,
	generic, diverging: bool,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ProcType)
	result.ProcType.token = token
	result.ProcType.params = params
	result.ProcType.results = results
	result.ProcType.tags = tags
	result.ProcType.calling_convention = calling_convention
	result.ProcType.generic = generic
	result.ProcType.diverging = diverging
	return result
}
ast_relative_type :: proc(f: ^AstFile, tag, type: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_RelativeType)
	result.RelativeType.tag = tag
	result.RelativeType.type = type
	return result
}
ast_pointer_type :: proc(f: ^AstFile, token: Token, type: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_PointerType)
	result.PointerType.token = token
	result.PointerType.type = type
	return result
}
ast_multi_pointer_type :: proc(f: ^AstFile, token: Token, type: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_MultiPointerType)
	result.MultiPointerType.token = token
	result.MultiPointerType.type = type
	return result
}
ast_array_type :: proc(f: ^AstFile, token: Token, count, elem: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_ArrayType)
	result.ArrayType.token = token
	result.ArrayType.count = count
	result.ArrayType.elem = elem
	return result
}
ast_dynamic_array_type :: proc(f: ^AstFile, token: Token, elem: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_DynamicArrayType)
	result.DynamicArrayType.token = token
	result.DynamicArrayType.elem = elem
	return result
}
ast_fixed_capacity_dynamic_array_type :: proc(
	f: ^AstFile,
	token: Token,
	capacity, elem: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_FixedCapacityDynamicArrayType)
	result.FixedCapacityDynamicArrayType.token = token
	result.FixedCapacityDynamicArrayType.capacity = capacity
	result.FixedCapacityDynamicArrayType.elem = elem
	return result
}
ast_struct_type :: proc(
	f: ^AstFile,
	token: Token,
	fields: []^Ast,
	field_count: int,
	polymorphic_params: ^Ast,
	is_packed, is_raw_union, is_all_or_none, is_simple: bool,
	align, min_field_align, max_field_align: ^Ast,
	where_token: Token,
	where_clauses: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_StructType)
	result.StructType.token = token
	result.StructType.fields = fields
	result.StructType.field_count = field_count
	result.StructType.polymorphic_params = polymorphic_params
	result.StructType.is_packed = is_packed
	result.StructType.is_raw_union = is_raw_union
	result.StructType.is_all_or_none = is_all_or_none
	result.StructType.is_simple = is_simple
	result.StructType.align = align
	result.StructType.min_field_align = min_field_align
	result.StructType.max_field_align = max_field_align
	result.StructType.where_token = where_token
	result.StructType.where_clauses = where_clauses[:]
	return result
}
ast_union_type :: proc(
	f: ^AstFile,
	token: Token,
	variants: [dynamic]^Ast,
	polymorphic_params, align: ^Ast,
	kind: UnionTypeKind,
	where_token: Token,
	where_clauses: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_UnionType)
	result.UnionType.token = token
	result.UnionType.variants = variants[:]
	result.UnionType.polymorphic_params = polymorphic_params
	result.UnionType.align = align
	result.UnionType.kind = kind
	result.UnionType.where_token = where_token
	result.UnionType.where_clauses = where_clauses[:]
	return result
}
ast_enum_type :: proc(
	f: ^AstFile,
	token: Token,
	base_type: ^Ast,
	fields: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_EnumType)
	result.EnumType.token = token
	result.EnumType.base_type = base_type
	result.EnumType.fields = fields[:]
	return result
}
ast_bit_set_type :: proc(
	f: ^AstFile,
	token: Token,
	elem, underlying: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_BitSetType)
	result.BitSetType.token = token
	result.BitSetType.elem = elem
	result.BitSetType.underlying = underlying
	return result
}
ast_bit_field_type :: proc(
	f: ^AstFile,
	token: Token,
	backing_type: ^Ast,
	open: Token,
	fields: [dynamic]^Ast,
	close: Token,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_BitFieldType)
	result.BitFieldType.token = token
	result.BitFieldType.backing_type = backing_type
	result.BitFieldType.open = open
	result.BitFieldType.fields = fields[:]
	result.BitFieldType.close = close
	return result
}
ast_map_type :: proc(f: ^AstFile, token: Token, key, value: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_MapType)
	result.MapType.token = token
	result.MapType.key = key
	result.MapType.value = value
	return result
}
ast_matrix_type :: proc(
	f: ^AstFile,
	token: Token,
	row_count, column_count, elem: ^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_MatrixType)
	result.MatrixType.token = token
	result.MatrixType.row_count = row_count
	result.MatrixType.column_count = column_count
	result.MatrixType.elem = elem
	return result
}
ast_foreign_block_decl :: proc(
	f: ^AstFile,
	token: Token,
	foreign_library, body: ^Ast,
	docs: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ForeignBlockDecl)
	result.ForeignBlockDecl.token = token
	result.ForeignBlockDecl.foreign_library = foreign_library
	result.ForeignBlockDecl.body = body
	result.ForeignBlockDecl.docs = docs

	result.ForeignBlockDecl.attributes.allocator = ast_allocator(f)
	return result
}
ast_label_decl :: proc(f: ^AstFile, token: Token, name: ^Ast) -> ^Ast {
	result := alloc_ast_node(f, Ast_Label)
	result.Label.token = token
	result.Label.name = name
	return result
}
ast_value_decl :: proc(
	f: ^AstFile,
	names: [dynamic]^Ast,
	type: ^Ast,
	values: [dynamic]^Ast,
	is_mutable: bool,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ValueDecl)
	result.ValueDecl.names = names[:]
	result.ValueDecl.type = type
	result.ValueDecl.values = values[:]
	result.ValueDecl.is_mutable = is_mutable
	result.ValueDecl.docs = docs
	result.ValueDecl.comment = comment

	result.ValueDecl.attributes.allocator = ast_allocator(f)
	return result
}
ast_package_decl :: proc(
	f: ^AstFile,
	token, name: Token,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_PackageDecl)
	result.PackageDecl.token = token
	result.PackageDecl.name = name
	result.PackageDecl.docs = docs
	result.PackageDecl.comment = comment
	return result
}
ast_import_decl :: proc(
	f: ^AstFile,
	token, relpath, import_name: Token,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ImportDecl)
	result.ImportDecl.token = token
	result.ImportDecl.relpath = relpath
	result.ImportDecl.import_name = import_name
	result.ImportDecl.docs = docs
	result.ImportDecl.comment = comment
	result.ImportDecl.attributes.allocator = ast_allocator(f)
	return result
}
ast_foreign_import_decl :: proc(
	f: ^AstFile,
	token: Token,
	filepaths: [dynamic]^Ast,
	library_name: Token,
	multiple_filepaths: bool,
	docs, comment: ^CommentGroup,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_ForeignImportDecl)
	result.ForeignImportDecl.token = token
	result.ForeignImportDecl.filepaths = filepaths[:]
	result.ForeignImportDecl.library_name = library_name
	result.ForeignImportDecl.docs = docs
	result.ForeignImportDecl.comment = comment
	result.ForeignImportDecl.multiple_filepaths = multiple_filepaths
	result.ForeignImportDecl.attributes.allocator = ast_allocator(f)

	return result
}
ast_attribute :: proc(
	f: ^AstFile,
	token, open, close: Token,
	elems: [dynamic]^Ast,
) -> ^Ast {
	result := alloc_ast_node(f, Ast_Attribute)
	result.Attribute.token = token
	result.Attribute.open = open
	result.Attribute.elems = elems[:]
	result.Attribute.close = close
	return result
}

is_blank_ident_ast :: proc(node: ^Ast) -> bool {
	if node.kind == Ast_Ident {
		i := &node.Ident
		return is_blank_ident(i.token.string)
	}
	return false
}
is_blank_ident_token :: proc(token: Token) -> bool {
	if token.kind == Token_Ident {
		return is_blank_ident(token.string)
	}
	return false
}
is_blank_ident_string :: proc(name: string) -> bool {
	if len(name) == 1 {
		return name[0] == '_'
	}
	return false
}
is_blank_ident :: proc {
	is_blank_ident_ast,
	is_blank_ident_token,
	is_blank_ident_string,
}
unparen_expr :: proc(expr: ^Ast) -> ^Ast {
	node := expr
	for {
		if node == nil {
			return nil
		}
		if node.kind != Ast_ParenExpr {
			return node
		}
		node = node.ParenExpr.expr
	}
}
unselector_expr :: proc(expr: ^Ast) -> ^Ast {
	node := unparen_expr(expr)
	if node == nil {
		return nil
	}
	for node.kind == Ast_SelectorExpr {
		node = node.SelectorExpr.selector
	}
	return node
}
strip_or_return_expr :: proc(expr: ^Ast) -> ^Ast {
	node := expr
	for {
		if node == nil {
			return node
		}
		if node.kind == Ast_OrReturnExpr {
			node = node.OrReturnExpr.expr
		} else if node.kind == Ast_OrBranchExpr {
			node = node.OrBranchExpr.expr
		} else if node.kind == Ast_ParenExpr {
			node = node.ParenExpr.expr
		} else {
			return node
		}
	}
}
is_ast_range :: proc(expr: ^Ast) -> bool {
	if expr == nil {
		return false
	}
	if expr.kind != Ast_BinaryExpr {
		return false
	}
	#partial switch expr.BinaryExpr.op.kind {
	case Token_Ellipsis, Token_RangeFull, Token_RangeHalf:
		return true
	}
	return false
}
string_to_calling_convention :: proc(str: string) -> ProcCallingConvention {
	switch str {
	case "odin":
		return ProcCC_Odin
	case "contextless":
		return ProcCC_Contextless
	case "cdecl", "c":
		return ProcCC_CDecl
	case "stdcall", "std":
		return ProcCC_StdCall
	case "fastcall", "fast":
		return ProcCC_FastCall
	case "none":
		return ProcCC_None
	case "naked":
		return ProcCC_Naked

	case "win64":
		return ProcCC_Win64
	case "sysv":
		return ProcCC_SysV

	case "preserve/none":
		return ProcCC_PreserveNone
	case "preserve/most":
		return ProcCC_PreserveMost
	case "preserve/all":
		return ProcCC_PreserveAll

	case "vectorcall":
		return ProcCC_VectorCall

	case "system":
		if build_context.metrics.os == TargetOs_windows {
			return ProcCC_StdCall
		}
		return ProcCC_CDecl
	}
	return ProcCC_Invalid
}
is_ast_generic :: proc(expr: ^Ast) -> bool {
	a := expr
	is_generic := false
	if a != nil {
		#partial switch a.kind {
		case Ast_TypeidType:
			is_generic = a.TypeidType.specialization != nil
		case Ast_PolyType:
			is_generic = true
		case Ast_ProcType:
			is_generic = a.ProcType.generic
		case Ast_PointerType:
			is_generic = is_ast_generic(a.PointerType.type)
		case Ast_MultiPointerType:
			is_generic = is_ast_generic(a.MultiPointerType.type)
		case Ast_ArrayType:
			is_generic =
				is_ast_generic(a.ArrayType.elem) || is_ast_generic(a.ArrayType.count)
		case Ast_DynamicArrayType:
			is_generic = is_ast_generic(a.DynamicArrayType.elem)
		case Ast_FixedCapacityDynamicArrayType:
			is_generic =
				is_ast_generic(a.FixedCapacityDynamicArrayType.elem) ||
				is_ast_generic(a.FixedCapacityDynamicArrayType.capacity)
		case Ast_BitSetType:
			is_generic = is_ast_generic(a.BitSetType.elem)
		case Ast_MapType:
			is_generic =
				is_ast_generic(a.MapType.key) || is_ast_generic(a.MapType.value)
		case Ast_MatrixType:
			is_generic =
				is_ast_generic(a.MatrixType.row_count) ||
				is_ast_generic(a.MatrixType.column_count) ||
				is_ast_generic(a.MatrixType.elem)
		}
	}
	return is_generic
}

init_ast_file :: proc(f: ^AstFile, fullpath: string) -> ParseFileError {
	assert(f != nil)
	f.fullpath = fullpath
	f.filename = path_last_element_spelled(f.fullpath)
	// NOTE(bill): It's file, therefore unlike `directory_from_path`, this needs no file system query
	f.directory = f.fullpath[:max(len(f.fullpath) - len(f.filename) - 1, 0)]
	set_file_path_string(f.id, f.fullpath)
	thread_safe_set_ast_file_from_id(f.id, f)
	if !strings.has_suffix(f.fullpath, ".odin") {
		return ParseFile_WrongExtension
	}

	f.tokenizer = {
		curr_file_id = f.id,
		fullpath     = f.fullpath,
	}
	source, err := parser_read_source(
		f.fullpath,
		ast_allocator(f),
		i64(max(i32)),
	)
	#partial switch err {
	case LoadedFile_None, LoadedFile_Empty:
	case LoadedFile_NotExists:
		return ParseFile_NotFound
	case LoadedFile_Permission:
		return ParseFile_Permission
	case LoadedFile_FileTooLarge:
		return ParseFile_FileTooLarge
	case LoadedFile_Outside:
		return ParseFile_Outside
	case:
		return ParseFile_InvalidFile
	}

	a := ast_allocator(f)
	f.lookahead = make([dynamic]Token, 0, 4, a)
	f.token_edits.allocator = a
	f.comments.allocator = a
	f.imports.allocator = a

	if err == LoadedFile_Empty {
		token := Token {
			kind = Token_EOF,
			pos = {file_id = f.id, line = 1, column = 1},
		}
		f.token_count = 1
		f.first_token = token
		f.prev_token = token
		f.curr_token = token
		return ParseFile_None
	}

	f.tokenizer.loaded_file = {
		data = raw_data(source),
		size = i32(len(source)),
	}
	f.tokenizer.start = raw_data(source)
	f.tokenizer.end = mem.ptr_offset(f.tokenizer.start, len(source))
	f.tokenizer.line_count = 1
	f.curr_token_index = 0
	f.curr_proc = nil
	return ParseFile_None
}
destroy_ast_file :: proc(f: ^AstFile) {
	assert(f != nil)
	delete(f.lookahead)
	delete(f.token_edits)
	delete(f.comments)
	delete(f.imports)
}
package_identity_key :: proc(a: mem.Allocator, path: string) -> string {
	h := CONFINE_NO_HANDLE
	is_dir: bool
	if confine_open(path, CONFINE_ANY, &h, &is_dir) == Confine_Ok {
		defer confine_close(h)
		if dev, ino, ok := confine_identity(h); ok {
			id := [3]u64{dev, ino, 0}
			b := make([]u8, 1 + size_of(id), a)
			b[0] = 'i'
			copy(b[1:], mem.any_to_bytes(id))
			return string(b)
		}
	}
	return strings.concatenate({"s", path}, a)
}
find_package_by_identity :: proc(path: string) -> ^AstPackage {
	if identity_parser == nil {
		return nil
	}
	key := package_identity_key(heap_allocator(), path)
	defer delete(key, heap_allocator())
	pkg: ^AstPackage
	{
		mutex_lock(&identity_parser.imported_files_mutex)
		defer mutex_unlock(&identity_parser.imported_files_mutex)
		if found := string_map_get(&identity_parser.imported_files, key);
		   found != nil {
			pkg = found^
		}
	}
	return pkg
}
init_parser :: proc(p: ^Parser) -> bool {
	assert(p != nil)
	string_map_init(&p.imported_files)
	p.packages.allocator = permanent_allocator()
	identity_parser = p
	return true
}
destroy_parser :: proc(p: ^Parser) {
	assert(p != nil)
	for pkg in p.packages {
		for file in pkg.files {
			destroy_ast_file(file)
		}
		delete(pkg.files)
		delete(pkg.foreign_files)
	}
	delete(p.packages)
	string_map_destroy(&p.imported_files)
	if identity_parser == p {
		identity_parser = nil
	}
}
parser_add_package :: proc(p: ^Parser, pkg: ^AstPackage) {
	mutex_lock(&p.packages_mutex)
	defer mutex_unlock(&p.packages_mutex)
	pkg.id = len(p.packages) + 1
	append(&p.packages, pkg)
}
parser_package_file_done :: proc(p: ^Parser, pkg: ^AstPackage) {
	if sync.atomic_sub(&pkg.files_to_parse, 1) == 1 &&
	   p.package_parsed_proc != nil {
		thread_pool_add_task(p.package_parsed_proc, pkg)
	}
}
parser_worker_proc :: proc(data: rawptr) -> i32 {
	wd := (^ParserWorkerData)(data)
	err := process_imported_file(wd.parser, wd.imported_file)
	parser_package_file_done(wd.parser, wd.imported_file.pkg)
	return i32(err)
}
parser_add_file_to_process :: proc(
	p: ^Parser,
	pkg: ^AstPackage,
	fi: FileInfo,
	pos: TokenPos,
) {
	// parser.cpp:6656-6664
	f := ImportedFile{pkg, fi, pos, sync.atomic_add(&p.file_to_process_count, 1)}
	f.pos.file_id = i32(f.index + 1)
	f.fi.name = strings.clone(fi.name, permanent_allocator())
	f.fi.fullpath = strings.clone(fi.fullpath, permanent_allocator())

	wd := permanent_alloc_item(ParserWorkerData)
	wd.parser = p
	wd.imported_file = f
	sync.atomic_add(&pkg.files_to_parse, 1)
	thread_pool_add_task(
		proc(data: rawptr) -> int {return int(parser_worker_proc(data))},
		wd,
	)
}
foreign_file_worker_proc :: proc(data: rawptr) -> i32 {
	wd := (^ForeignFileWorkerData)(data)
	imp := &wd.imported_file
	pkg := imp.pkg

	foreign_file := AstForeignFile {
		kind = wd.foreign_kind,
	}
	fullpath := imp.fi.fullpath
	source, err := parser_read_source(
		fullpath,
		permanent_allocator(),
		i64(max(int)) - 1,
	)
	if err == LoadedFile_Outside {
		syntax_error(
			imp.pos,
			"Failed to read file: %s; it resolves outside the project root and every collection",
			fullpath,
		)
	}
	foreign_file.source = string(source)

	#partial switch wd.foreign_kind {
	case AstForeignFile_S:
	// TODO(bill): Actually do something with it
	}
	{
		mutex_lock(&pkg.foreign_files_mutex)
		defer mutex_unlock(&pkg.foreign_files_mutex)
		append(&pkg.foreign_files, foreign_file)
	}
	return 0
}
parser_add_foreign_file_to_process :: proc(
	p: ^Parser,
	pkg: ^AstPackage,
	kind: AstForeignFileKind,
	fi: FileInfo,
	pos: TokenPos,
) {
	// TODO(bill): Use a better allocator
	// parser.cpp:6695-6704
	f := ImportedFile{pkg, fi, pos, sync.atomic_add(&p.file_to_process_count, 1)}
	f.pos.file_id = i32(f.index + 1)
	f.fi.name = strings.clone(fi.name, permanent_allocator())
	f.fi.fullpath = strings.clone(fi.fullpath, permanent_allocator())

	wd := permanent_alloc_item(ForeignFileWorkerData)
	wd.parser = p
	wd.imported_file = f
	wd.foreign_kind = kind
	thread_pool_add_task(
		proc(data: rawptr) -> int {return int(foreign_file_worker_proc(data))},
		wd,
	)
}
// NOTE(bill): Returns true if it's added
try_add_import_path :: proc(
	p: ^Parser,
	path, rel_path: string,
	pos: TokenPos,
	kind: PackageKind = Package_Normal,
	package_path: ^string = nil,
) -> ^AstPackage {
	FILE_EXT :: ".odin"

	path := strings.clone(path, permanent_allocator())
	if package_path != nil {
		package_path^ = path
	}

	key := package_identity_key(permanent_allocator(), path)
	pkg: ^AstPackage
	{
		mutex_lock(&p.imported_files_mutex)
		defer mutex_unlock(&p.imported_files_mutex)
		if found := string_map_get(&p.imported_files, key); found != nil {
			if package_path != nil {
				package_path^ = found^.fullpath
			}
			return nil
		}
		pkg = permanent_alloc_item(AstPackage)
		pkg.fullpath = path
		string_map_set(&p.imported_files, key, pkg)
	}

	pkg.kind = kind
	pkg.files.allocator = permanent_allocator()
	pkg.foreign_files.allocator = permanent_allocator()
	sync.atomic_store(&pkg.files_to_parse, 1)

	// NOTE(bill): Single file initial package
	if kind == Package_Init {
		h := CONFINE_NO_HANDLE
		is_dir: bool
		confine_open(path, CONFINE_ANY, &h, &is_dir)
		if !is_dir && strings.has_suffix(path, FILE_EXT) {
			fi := FileInfo {
				name     = path_last_element_spelled(path),
				fullpath = path,
			}
			if h != CONFINE_NO_HANDLE {
				fi.size = confine_size(h)
			}
			confine_close(h)

			reserve(&pkg.files, 1)
			pkg.is_single_file = true
			parser_add_package(p, pkg)
			parser_add_file_to_process(p, pkg, fi, pos)
			parser_package_file_done(p, pkg)
			return pkg
		}
		confine_close(h)
	}

	list: [dynamic]FileInfo
	rd_err := confine_read_directory(path, &list)
	defer confine_free_directory(&list)

	if len(list) == 1 {
		assert(path != list[0].fullpath)
	}

	switch rd_err {
	case ReadDirectory_None:
	case ReadDirectory_InvalidPath:
		syntax_error(pos, "Invalid path: %s", rel_path)
		return nil
	case ReadDirectory_NotExists:
		syntax_error(pos, "Path does not exist: %s", rel_path)
		return nil
	case ReadDirectory_Permission, ReadDirectory_Unknown:
		syntax_error(pos, "Unknown error whilst reading path %s", rel_path)
		return nil
	case ReadDirectory_NotDir:
		syntax_error(
			pos,
			"Expected a directory for a package, got a file: %s",
			rel_path,
		)
		return nil
	case ReadDirectory_Empty:
		syntax_error(pos, "Empty directory: %s", rel_path)
		return nil
	case ReadDirectory_Outside:
		syntax_error(
			pos,
			"Path resolves outside the project root and every collection: %s",
			rel_path,
		)
		return nil
	case ReadDirectory_COUNT:
		unreachable()
	}

	if strings.has_suffix(path, FILE_EXT) {
		error(
			pos,
			"'import' declarations cannot import directories with a .odin extension/suffix",
		)
		return nil
	}

	files_with_ext := 0
	files_to_reserve := 1 // always reserve 1
	for fi in list {
		name := fi.name
		ext := path_extension(name)
		if ext == FILE_EXT && !fi.is_dir {
			files_with_ext += 1
		}
		if ext == FILE_EXT && !is_excluded_target_filename(name) {
			files_to_reserve += 1
		}
	}
	if files_with_ext == 0 || files_to_reserve == 1 {
		begin_error_block()
		defer end_error_block()
		if files_with_ext != 0 {
			syntax_error(
				pos,
				"Directory contains no .odin files for the specified platform: %s",
				rel_path,
			)
		} else {
			syntax_error(
				pos,
				"Empty directory that contains no .odin files: %s",
				rel_path,
			)
		}
		return nil
	}

	reserve(&pkg.files, files_to_reserve)
	for fi in list {
		name := fi.name
		ext := path_extension(name)
		if ext == FILE_EXT && !fi.is_dir {
			if is_excluded_target_filename(name) {
				continue
			}
			parser_add_file_to_process(p, pkg, fi, pos)
		} else if ext == ".S" || ext == ".s" {
			if is_excluded_target_filename(name) {
				continue
			}
			parser_add_foreign_file_to_process(p, pkg, AstForeignFile_S, fi, pos)
		}
	}

	parser_add_package(p, pkg)
	parser_package_file_done(p, pkg)
	return pkg
}
is_import_path_valid :: proc(path: string) -> bool {
	if len(path) == 0 {
		return false
	}
	for curr := 0; curr < len(path); {
		r, width := rune(path[curr]), 1
		if r >= 0x80 {
			r, width = utf8.decode_rune_in_string(path[curr:])
			if r == utf8.RUNE_ERROR && width == 1 {
				return false
			} else if r == utf8.RUNE_BOM && curr > 0 {
				return false
			}
		}
		for illegal in illegal_import_runes {
			if r == illegal {
				return false
			}
		}
		curr += width
	}
	return true
}
is_import_path_absolute :: proc(path: string) -> bool {
	if len(path) > 0 && path[0] == '/' {
		return true
	}
	if len(path) > 2 &&
	   ('A' <= path[0] && path[0] <= 'Z' || 'a' <= path[0] && path[0] <= 'z') &&
	   path[1] == ':' &&
	   (path[2] == '/' || path[2] == '\\') {
		return true
	}
	return false
}
is_build_flag_path_valid :: proc(path: string) -> bool {
	if len(path) == 0 {
		return false
	}
	when ODIN_OS == .Windows {
		start := 0
		if strings.has_prefix(path, "\\\\?\\") ||
		   strings.has_prefix(path, "//?/") {
			start = 4
		}
		drive_colon := -1
		if len(path) >= start + 2 && path[start + 1] == ':' {
			c := path[start]
			if 'A' <= c && c <= 'Z' || 'a' <= c && c <= 'z' {
				drive_colon = start + 1
			}
		}
		for i in start ..< len(path) {
			c := path[i]
			if c < 32 ||
			   c == '<' ||
			   c == '>' ||
			   c == '"' ||
			   c == '|' ||
			   c == '?' ||
			   c == '*' {
				return false
			}
			if c == ':' && i != drive_colon {
				return false
			}
		}
		for curr := 0; curr < len(path); {
			r, width := utf8.decode_rune_in_string(path[curr:])
			if r == utf8.RUNE_ERROR && width == 1 || 0xd800 <= r && r <= 0xdfff {
				return false
			}
			curr += width
		}
	} else {
		for i in 0 ..< len(path) {
			if path[i] == 0 {
				return false
			}
		}
	}
	return true
}
is_package_name_reserved :: proc(name: string) -> bool {
	if name == "builtin" {
		return true
	} else if name == "intrinsics" {
		return true
	}
	return false
}
path_in_sandbox :: proc(fullpath: string, scope: int) -> bool {
	if !confine_active() {
		return true
	}
	is_dir: bool
	return confine_probe(fullpath, scope, &is_dir) != Confine_Outside
}
path_init_sandbox :: proc(init_fullpath: string) -> bool {
	if len(build_context.sandbox_roots) == 0 {
		return true
	}
	when !CONFINE {
		error(TokenPos{}, "-sandbox-root is not supported on this target\n")
		return false
	}
	for root in build_context.sandbox_roots {
		if !confine_add_root(root, true) {
			error(TokenPos{}, "-sandbox-root must be a directory, got '%s'\n", root)
			return false
		}
	}
	for lc in library_collections {
		confine_add_root(lc.path, false)
	}

	init_dir := init_fullpath
	is_dir: bool
	confine_probe(init_dir, CONFINE_SANDBOX, &is_dir)
	if !is_dir {
		// An outside directory must not be accepted just because its parent is inside.
		if confine_probe(init_dir, CONFINE_ANY, &is_dir) != Confine_Ok || !is_dir {
			if strings.has_suffix(init_dir, ".odin") {
				init_dir = init_dir[:max(1, strings.last_index_byte(init_dir, '/'))]
			}
		}
	}
	if !path_in_sandbox(init_dir, CONFINE_SANDBOX) {
		error(
			TokenPos{},
			"The main package %s is outside every -sandbox-root\n",
			init_dir,
		)
		return false
	}
	for extra in build_context.extra_packages {
		full := path_spelled_existing(heap_allocator(), extra, nil)
		inside := path_in_sandbox(full, CONFINE_SANDBOX)
		if !inside {
			error(
				TokenPos{},
				"The package %s is outside every -sandbox-root\n",
				full,
			)
		}
		delete(full, heap_allocator())
		if !inside {
			return false
		}
	}
	return true
}
determine_path_from_string :: proc(
	in_checker: bool,
	node: ^Ast,
	base_dir, original_string: string,
	path: ^string,
	use_check_errors: bool = false,
) -> bool {
	assert(path != nil)
	do_error := syntax_error_ast
	do_warning := syntax_warning
	if use_check_errors {
		do_error = error_ast
		do_warning = warning_Token
	}

	collection_name: string
	is_import_decl_path :=
		node.kind == Ast_ImportDecl || node.kind == Ast_ForeignImportDecl
	colon_pos := strings.index_byte(original_string, ':')
	for i in 0 ..< len(original_string) {
		if original_string[i] == 0 {
			do_error(node, "Invalid path: it contains a NUL byte")
			return false
		}
	}

	spelled := original_string
	when ODIN_OS == .Windows {
		if in_checker {
			spelled = strings.replace_all(
				original_string,
				"\\",
				"/",
				permanent_allocator(),
			)
		}
	}

	is_absolute :=
		is_import_path_absolute(spelled) ||
		(len(spelled) > 0 && spelled[0] == '\\')
	if is_absolute {
		if is_import_decl_path {
			do_error(node, "Invalid import path: '%s'", original_string)
			return false
		}
		skip := 0
		if len(spelled) > 1 && spelled[1] == ':' {
			skip = 2
		}
		rest := spelled[skip:]
		if len(rest) < 2 || !is_import_path_valid(rest) {
			do_error(node, "Invalid path: '%s'", original_string)
			return false
		}
		fullpath := path_spelled_existing(permanent_allocator(), spelled, nil)
		if !path_in_sandbox(fullpath, confine_scope_of(base_dir)) {
			do_error(
				node,
				"Path '%s' is outside every -sandbox-root",
				original_string,
			)
			return false
		}
		path^ = fullpath
		return true
	}

	from_dir := base_dir
	base_dir := base_dir
	file_str: string
	if colon_pos == 0 {
		do_error(node, "Expected a collection name")
		return false
	}

	if len(spelled) > 0 && colon_pos > 0 {
		collection_name = spelled[:colon_pos]
		file_str = spelled[colon_pos + 1:]
	} else {
		file_str = spelled
	}

	if is_import_path_absolute(file_str) {
		do_error(node, "Invalid import path: '%s'", file_str)
		return false
	}

	if !is_import_path_valid(file_str) {
		do_error(node, "Invalid import path: '%s'", file_str)
		return false
	}

	if len(collection_name) > 0 {
		// NOTE(bill): `base:runtime` == `core:runtime`
		if collection_name == "core" {
			replace_with_base :=
				strings.has_prefix(file_str, "runtime") ||
				strings.has_prefix(file_str, "intrinsics") ||
				strings.has_prefix(file_str, "builtin")
			if replace_with_base {
				collection_name = "base"
			}
			if replace_with_base {
				if ast_file_vet_deprecated(Ast_thread_safe_file(node)) {
					do_error(
						node,
						"import \"core:%s\" has been deprecated in favour of \"base:%s\"",
						file_str,
						file_str,
					)
				} else {
					do_warning(
						ast_token(node),
						"import \"core:%s\" has been deprecated in favour of \"base:%s\"",
						file_str,
						file_str,
					)
				}
			}
		}

		if collection_name == "system" {
			if node.kind != Ast_ForeignImportDecl {
				do_error(
					node,
					"The library collection 'system' is restrict for 'foreign import'",
				)
				return false
			}
			if confine_active() {
				is_name := !strings.has_prefix(file_str, "..")
				for i in 0 ..< len(file_str) {
					if file_str[i] == '/' || file_str[i] == '\\' {
						is_name = false
					}
				}
				if !is_name {
					do_error(
						node,
						"With -sandbox-root, a 'system:' library must be a name, not a path: '%s'",
						file_str,
					)
					return false
				}
			}
			path^ = file_str
			return true
		} else if !find_library_collection_path(collection_name, &base_dir) {
			// NOTE(bill): It's a naughty name
			do_error(node, "Unknown library collection: '%s'", collection_name)
			return false
		}
	}

	if is_package_name_reserved(file_str) {
		path^ = file_str
		if collection_name == "core" || collection_name == "base" {
			return true
		} else {
			do_error(
				node,
				"The package '%s' must be imported with the 'base' library collection: 'base:%s'",
				file_str,
				file_str,
			)
			return false
		}
	}

	if node.kind == Ast_ForeignImportDecl {
		node.ForeignImportDecl.collection_name = collection_name
	}

	fullpath := get_fullpath_relative(
		permanent_allocator(),
		base_dir,
		file_str,
		nil,
	)
	if len(collection_name) > 0 {
		if !path_in_sandbox(fullpath, confine_collection_scope(base_dir)) {
			do_error(
				node,
				"Path '%s' leaves the '%s' collection and every -sandbox-root",
				original_string,
				collection_name,
			)
			return false
		}
	} else if !path_in_sandbox(fullpath, confine_scope_of(from_dir)) {
		do_error(node, "Path '%s' is outside every -sandbox-root", original_string)
		return false
	}
	path^ = fullpath
	return true
}
parse_setup_import_decl :: proc(
	p: ^Parser,
	f: ^AstFile,
	base_dir: string,
	decl: ^^Ast,
) {
	node := decl^
	assert(node.kind == Ast_ImportDecl)
	id := &node.ImportDecl

	original_string := string_value_from_token(f, id.relpath)
	if is_import_path_absolute(original_string) {
		syntax_error_ast(node, "Invalid import path: '%s'", original_string)
		decl^ = ast_bad_decl(f, id.relpath, id.relpath)
		return
	}

	import_path: string
	ok := determine_path_from_string(
		false,
		node,
		base_dir,
		original_string,
		&import_path,
	)
	if !ok {
		decl^ = ast_bad_decl(f, id.relpath, id.relpath)
		return
	}

	id.fullpath = import_path
	id.spelled_path = import_path
	if is_package_name_reserved(import_path) {
		return
	}
	package_path: string
	try_add_import_path(
		p,
		import_path,
		original_string,
		ast_token(node).pos,
		Package_Normal,
		&package_path,
	)
	id.fullpath = package_path
}
parse_setup_file_when_stmt :: proc(
	p: ^Parser,
	f: ^AstFile,
	base_dir: string,
	ws: ^AstWhenStmt,
) {
	if ws.body != nil {
		stmts := ws.body.BlockStmt.stmts
		parse_setup_file_decls(p, f, base_dir, &stmts)
	}

	if ws.else_stmt != nil {
		#partial switch ws.else_stmt.kind {
		case Ast_BlockStmt:
			stmts := ws.else_stmt.BlockStmt.stmts
			parse_setup_file_decls(p, f, base_dir, &stmts)
		case Ast_WhenStmt:
			parse_setup_file_when_stmt(p, f, base_dir, &ws.else_stmt.WhenStmt)
		}
	}
}
parse_setup_file_decls :: proc(
	p: ^Parser,
	f: ^AstFile,
	base_dir: string,
	decls: ^[]^Ast,
) {
	for node, i in decls^ {
		if !is_ast_decl(node) &&
		   node.kind != Ast_WhenStmt &&
		   node.kind != Ast_BadStmt &&
		   node.kind != Ast_EmptyStmt {
			// NOTE(bill): Sanity check

			if node.kind == Ast_ExprStmt {
				expr := node.ExprStmt.expr
				if expr.kind == Ast_CallExpr &&
				   expr.CallExpr.proc_.kind == Ast_BasicDirective {
					f.directive_count += 1
					continue
				}
			}

			syntax_error_ast(
				node,
				"Only declarations are allowed at file scope, got %s",
				ast_strings[node.kind],
			)
		} else if node.kind == Ast_ImportDecl {
			if len(node.ImportDecl.fullpath) == 0 {
				parse_setup_import_decl(p, f, base_dir, &decls^[i])
			}
		} else if node.kind == Ast_ForeignImportDecl {
			fl := &node.ForeignImportDecl

			if len(fl.filepaths) == 0 {
				syntax_error_ast(decls^[i], "No foreign paths found")
				// There is no path token to use for the bad declaration.
				decls^[i] = ast_bad_decl(f, ast_token(node), ast_end_token(node))
				continue
			} else if !fl.multiple_filepaths && len(fl.filepaths) == 1 {
				fp := fl.filepaths[0]
				assert(fp.kind == Ast_BasicLit)
				fp_token := fp.BasicLit.token
				file_str := string_value_from_token(f, fp_token)
				if is_import_path_absolute(file_str) {
					syntax_error_ast(node, "Invalid import path: '%s'", file_str)
					decls^[i] = ast_bad_decl(f, fp_token, fp_token)
					continue
				}

				fullpath := file_str
				if !is_arch_wasm() || strings.has_suffix(fullpath, ".o") {
					foreign_path: string
					ok := determine_path_from_string(
						false,
						node,
						base_dir,
						file_str,
						&foreign_path,
					)
					if !ok {
						decls^[i] = ast_bad_decl(f, fp_token, fp_token)
						continue
					}
					fullpath = foreign_path
				}
				fl.fullpaths = make([]string, 1, permanent_allocator())
				fl.fullpaths[0] = fullpath
			}
		} else if node.kind == Ast_WhenStmt {
			parse_setup_file_when_stmt(p, f, base_dir, &node.WhenStmt)
		}
	}
}
build_tag_get_token :: proc(s: string, out: ^string) -> string {
	s := checker_trim_whitespace(s)
	n := 0
	for n < len(s) {
		r, width := utf8.decode_rune_in_string(s[n:])
		if n == 0 && r == '!' {

		} else if !rune_is_letter(r) && !rune_is_digit(r) && r != ':' {
			k := max(n, width, 1)
			out^ = s[k:]
			return s[:k]
		}
		n += width
	}
	out^ = out^[:0]
	return s
}
// returns true on failure
build_require_space_after :: proc(s, prefix: string) -> bool {
	assert(strings.has_prefix(s, prefix))

	if len(s) == len(prefix) {
		return false
	}
	stripped := checker_trim_whitespace(s[len(prefix):])

	if s[len(prefix)] != ' ' && len(stripped) != 0 {
		return true
	}
	return false
}
parse_build_tag :: proc(token_for_pos: Token, s: string) -> bool {
	prefix :: "build"
	assert(strings.has_prefix(s, prefix))
	if build_require_space_after(s, prefix) {
		syntax_error(token_for_pos, "Expected a space after #+%s", prefix)
		return true
	}
	s := checker_trim_whitespace(s[len(prefix):])

	if len(s) == 0 {
		return true
	}

	any_correct := false
	for len(s) > 0 {
		this_kind_correct := true

		this_kind_os_seen := false
		this_kind_arch_seen := false
		num_tokens := 0

		for len(s) > 0 {
			p := checker_trim_whitespace(build_tag_get_token(s, &s))
			if len(p) == 0 {break}
			if p == "," {break}

			is_notted := false
			if p[0] == '!' {
				is_notted = true
				p = p[1:]
				if len(p) == 0 {
					syntax_error(token_for_pos, "Expected a build platform after '!'")
					break
				}
			}

			if len(p) == 0 {
				continue
			}
			if p == "ignore" {
				this_kind_correct = false
				continue
			}

			if p == "bedrock" {
				this_kind_correct = build_context.bedrock == !is_notted
				continue
			}

			subtarget := Subtarget_Invalid
			subtarget_str: string

			os := get_target_os_from_string(p, &subtarget, &subtarget_str)
			arch := get_target_arch_from_string(p)
			num_tokens += 1

			// Catches 'windows linux', which is an impossible combination.
			// Also catches usage of more than two things within a comma separated group.
			if num_tokens > 2 ||
			   (this_kind_os_seen && os != TargetOs_Invalid) ||
			   (this_kind_arch_seen && arch != TargetArch_Invalid) {
				syntax_error(
					token_for_pos,
					"Invalid build tag: Missing ',' before '%s'. Format: '#+build linux, windows amd64, darwin'",
					p,
				)
				break
			}

			is_ios_subtarget := false
			if subtarget == Subtarget_Invalid {
				// Special case for pseudo subtarget
				if !str_eq_ignore_case(subtarget_str, "ios") {
					syntax_error(token_for_pos, "Invalid subtarget '%s'.", subtarget_str)
					break
				}

				is_ios_subtarget = true
			}

			if os != TargetOs_Invalid {
				this_kind_os_seen = true

				// NOTE: Only testing for 'default' and not 'generic' because the 'generic' nomenclature implies any subtarget.
				is_explicit_default_subtarget := str_eq_ignore_case(
					subtarget_str,
					"default",
				)
				same_subtarget :=
					(subtarget == Subtarget_Default && !is_explicit_default_subtarget) ||
					(subtarget == selected_subtarget)

				// Special case for iPhone or iPhoneSimulator
				if is_ios_subtarget &&
				   (selected_subtarget == Subtarget_iPhone ||
						   selected_subtarget == Subtarget_iPhoneSimulator) {
					same_subtarget = true
				}

				assert(arch == TargetArch_Invalid)
				if is_notted {
					this_kind_correct =
						this_kind_correct &&
						(os != build_context.metrics.os || !same_subtarget)
				} else {
					this_kind_correct =
						this_kind_correct &&
						(os == build_context.metrics.os && same_subtarget)
				}
			} else if arch != TargetArch_Invalid {
				this_kind_arch_seen = true

				if is_notted {
					this_kind_correct =
						this_kind_correct && (arch != build_context.metrics.arch)
				} else {
					this_kind_correct =
						this_kind_correct && (arch == build_context.metrics.arch)
				}
			}
			if os == TargetOs_Invalid && arch == TargetArch_Invalid {
				syntax_error(token_for_pos, "Invalid build tag platform: %s", p)
				break
			}
		}

		any_correct = any_correct || this_kind_correct
	}

	return any_correct

	str_eq_ignore_case :: proc(a, b: string) -> bool {
		if len(a) != len(b) {
			return false
		}
		for i in 0 ..< len(a) {
			x, y := a[i], b[i]
			if 'A' <= x && x <= 'Z' {x += 'a' - 'A'}
			if 'A' <= y && y <= 'Z' {y += 'a' - 'A'}
			if x != y {return false}
		}
		return true
	}
}
vet_tag_get_token :: proc(
	s: string,
	out: ^string,
	allow_colon: bool,
) -> string {
	s := checker_trim_whitespace(s)
	n := 0
	for n < len(s) {
		r, width := utf8.decode_rune_in_string(s[n:])
		if n == 0 && r == '!' {

		} else if !rune_is_letter(r) &&
		   !rune_is_digit(r) &&
		   r != '-' &&
		   !(allow_colon && r == ':') {
			k := max(n, width, 1)
			out^ = s[k:]
			return s[:k]
		}
		n += width
	}
	out^ = out^[:0]
	return s
}
parse_vet_tag :: proc(
	token_for_pos: Token,
	s: string,
	base_vet_flags: u64,
) -> u64 {
	prefix :: "vet"
	assert(strings.has_prefix(s, prefix))
	if build_require_space_after(s, prefix) {
		syntax_error(token_for_pos, "Expected a space after #+%s", prefix)
		return 1
	}
	s := checker_trim_whitespace(s[len(prefix):])

	vet_flags := base_vet_flags

	if len(s) == 0 {
		vet_flags |= VetFlag_All
	}

	for len(s) > 0 {
		token := vet_tag_get_token(
			s,
			&s,
			/*allow_colon*/
			false,
		)
		p := checker_trim_whitespace(token)
		if len(p) == 0 {
			break
		}

		is_notted := false
		if p[0] == '!' {
			is_notted = true
			p = p[1:]
			if len(p) == 0 {
				syntax_error(token_for_pos, "Expected a vet flag name after '!'")
				return vet_flags
			}
		}

		flag := get_vet_flag_from_name(p)
		if flag != VetFlag_NONE {
			if is_notted {
				vet_flags = vet_flags &~ flag
			} else {
				vet_flags |= flag
			}
		} else {
			begin_error_block()
			defer end_error_block()
			syntax_error(token_for_pos, "Invalid vet flag name: %s", p)
			error_line("\tExpected one of the following\n")
			error_line("\tunused\n")
			error_line("\tunused-variables\n")
			error_line("\tunused-imports\n")
			error_line("\tunused-procedures\n")
			error_line("\tshadowing\n")
			error_line("\tusing-stmt\n")
			error_line("\tusing-param\n")
			error_line("\tstyle\n")
			error_line("\textra\n")
			error_line("\tsemicolon\n")
			error_line("\tdeprecated\n")
			error_line("\tcast\n")
			error_line("\ttabs\n")
			error_line("\texplicit-allocators\n")
			error_line("\twhen-shadowing\n")
			error_line("\tnil-deref\n")
			error_line("\tuninitialized\n")
			error_line("\tatomic-access\n")
			return vet_flags
		}
	}

	return vet_flags
}
parse_analysis_tag :: proc(
	token_for_pos: Token,
	s: string,
	base_analysis_flags: u64,
) -> u64 {
	prefix :: "analysis"
	assert(strings.has_prefix(s, prefix))
	if build_require_space_after(s, prefix) {
		syntax_error(token_for_pos, "Expected a space after #+%s", prefix)
		return base_analysis_flags
	}
	s := checker_trim_whitespace(s[len(prefix):])

	analysis_flags := base_analysis_flags

	if len(s) == 0 {
		analysis_flags |= AnalysisFlag_All
	}

	for len(s) > 0 {
		token := vet_tag_get_token(
			s,
			&s,
			/*allow_colon*/
			false,
		)
		p := checker_trim_whitespace(token)
		if len(p) == 0 {
			break
		}

		is_notted := false
		if p[0] == '!' {
			is_notted = true
			p = p[1:]
			if len(p) == 0 {
				syntax_error(token_for_pos, "Expected an analysis name after '!'")
				return analysis_flags
			}
		}

		flag := get_analysis_flag_from_name(p)
		if flag == AnalysisFlag_NONE {
			begin_error_block()
			defer end_error_block()
			syntax_error(token_for_pos, "Invalid analysis name: %s", p)
			error_line("\tExpected one of the following\n")
			error_line("\tescape\n")
			error_line("\tatomic\n")
			return analysis_flags
		}
		if is_notted {
			analysis_flags &~= flag
		} else {
			analysis_flags |= flag
		}
	}

	return analysis_flags
}
parse_feature_tag :: proc(token_for_pos: Token, s: string) -> u64 {
	prefix :: "feature"
	assert(strings.has_prefix(s, prefix))
	if build_require_space_after(s, prefix) {
		syntax_error(token_for_pos, "Expected a space after #+%s", prefix)
		return 1
	}
	s := checker_trim_whitespace(s[len(prefix):])

	if len(s) == 0 {
		return OptInFeatureFlag_NONE
	}

	feature_flags: u64
	feature_not_flags: u64

	for len(s) > 0 {
		token := vet_tag_get_token(
			s,
			&s,
			/*allow_colon*/
			true,
		)
		p := checker_trim_whitespace(token)
		if len(p) == 0 {
			break
		}

		is_notted := false
		if p[0] == '!' {
			is_notted = true
			p = p[1:]
			if len(p) == 0 {
				syntax_error(token_for_pos, "Expected a feature flag name after '!'")
				return OptInFeatureFlag_NONE
			}
		}

		flag := get_feature_flag_from_name(p)
		if flag != OptInFeatureFlag_NONE {
			if is_notted {
				feature_not_flags |= flag
			} else {
				feature_flags |= flag
			}
			if is_notted {
				switch flag {
				case OptInFeatureFlag_IntegerDivisionByZero_Trap,
				     OptInFeatureFlag_IntegerDivisionByZero_Zero,
				     OptInFeatureFlag_IntegerDivisionByZero_AllBits:
					syntax_error(
						token_for_pos,
						"Feature flag does not support notting with '!' - '%s'",
						p,
					)
				}
			}
		} else {
			begin_error_block()
			defer end_error_block()
			syntax_error(token_for_pos, "Invalid feature flag name: %s", p)
			error_line("\tExpected one of the following\n")
			error_line("\tdynamic-literals\n")
			error_line("\tglobal-context\n")
			error_line("\tusing-stmt\n")
			error_line("\tinteger-division-by-zero:trap\n")
			error_line("\tinteger-division-by-zero:zero\n")
			error_line("\tinteger-division-by-zero:self\n")
			error_line("\tinteger-division-by-zero:all-bits\n")
			return OptInFeatureFlag_NONE
		}
	}

	res: u64 = OptInFeatureFlag_NONE

	if feature_flags == 0 && feature_not_flags == 0 {
		res = OptInFeatureFlag_NONE
	} else if feature_flags == 0 && feature_not_flags != 0 {
		res = OptInFeatureFlag_NONE &~ feature_not_flags
	} else if feature_flags != 0 && feature_not_flags == 0 {
		res = feature_flags
	} else {
		assert(feature_flags != 0 && feature_not_flags != 0)
		res = feature_flags &~ feature_not_flags
	}

	idbz_count := bits.count_ones(
		res & OptInFeatureFlag_IntegerDivisionByZero_ALL,
	)
	if idbz_count > 1 {
		syntax_error(
			token_for_pos,
			"Only one integer-division-by-zero feature flag can be enabled",
		)
	}

	return res
}
dir_from_path :: proc(path: string) -> string {
	base_dir := path
	for i := len(path) - 1; i >= 0; i -= 1 {
		if base_dir[i] == '\\' || base_dir[i] == '/' {
			break
		}
		base_dir = base_dir[:i]
	}
	return base_dir
}
calc_decl_count :: proc(decl: ^Ast) -> int {
	count := 0
	#partial switch decl.kind {
	case Ast_BlockStmt:
		for stmt in decl.BlockStmt.stmts {
			count += calc_decl_count(stmt)
		}
	case Ast_WhenStmt:
		inner_count := calc_decl_count(decl.WhenStmt.body)
		if decl.WhenStmt.else_stmt != nil {
			else_count := calc_decl_count(decl.WhenStmt.else_stmt)
			inner_count = max(inner_count, else_count)
		}
		count += inner_count
	case Ast_ValueDecl:
		count = len(decl.ValueDecl.names)
	case Ast_ForeignBlockDecl:
		count = calc_decl_count(decl.ForeignBlockDecl.body)
	case Ast_ImportDecl, Ast_ForeignImportDecl:
		count = 1
	}
	return count
}
parse_build_project_directory_tag :: proc(
	token_for_pos: Token,
	s: string,
) -> bool {
	prefix :: "build-project-name"
	assert(strings.has_prefix(s, prefix))
	s := checker_trim_whitespace(s[len(prefix):])
	if len(s) == 0 {
		return true
	}

	any_correct := false
	for len(s) > 0 {
		this_kind_correct := true

		for len(s) > 0 {
			p := checker_trim_whitespace(build_tag_get_token(s, &s))
			if len(p) == 0 {break}
			if p == "," {break}

			is_notted := false
			if p[0] == '!' {
				is_notted = true
				p = p[1:]
				if len(p) == 0 {
					syntax_error(
						token_for_pos,
						"Expected a build-project-name after '!'",
					)
					break
				}
			}

			if len(p) == 0 {
				continue
			}

			if is_notted {
				this_kind_correct =
					this_kind_correct && (p != build_context.ODIN_BUILD_PROJECT_NAME)
			} else {
				this_kind_correct =
					this_kind_correct && (p == build_context.ODIN_BUILD_PROJECT_NAME)
			}
		}

		any_correct = any_correct || this_kind_correct
	}

	return any_correct
}
parse_file_tag :: proc(lc: string, tok: Token, f: ^AstFile) -> bool {
	if strings.has_prefix(lc, "build-project-name") {
		if !parse_build_project_directory_tag(tok, lc) {
			return false
		}
	} else if strings.has_prefix(lc, "build") {
		if !parse_build_tag(tok, lc) {
			return false
		}
	} else if strings.has_prefix(lc, "vet") {
		f.vet_flags = parse_vet_tag(tok, lc, ast_file_vet_flags(f))
		f.vet_flags_set = true
	} else if strings.has_prefix(lc, "analysis") {
		f.analysis_flags = parse_analysis_tag(tok, lc, ast_file_analysis_flags(f))
		f.analysis_flags_set = true
		sync.atomic_or_explicit(
			&global_tagged_analysis_flags,
			f.analysis_flags,
			.Relaxed,
		)
	} else if strings.has_prefix(lc, "test") {
		if (build_context.command_kind & Command_test) == 0 {
			return false
		}
	} else if strings.has_prefix(lc, "ignore") {
		return false
	} else if strings.has_prefix(lc, "private") {
		f.flags |= AstFile_IsPrivatePkg
		command := checker_trim_whitespace(strings.trim_prefix(lc, "private "))
		if lc == "private" {
			f.flags |= AstFile_IsPrivatePkg
		} else if command == "package" {
			f.flags |= AstFile_IsPrivatePkg
		} else if command == "file" {
			f.flags |= AstFile_IsPrivateFile
		}
	} else if strings.has_prefix(lc, "feature") {
		f.feature_flags |= parse_feature_tag(tok, lc)
		f.feature_flags_set = true
	} else if lc == "lazy" {
		if build_context.ignore_lazy {
			// Ignore
		} else if f.pkg.kind == Package_Init &&
		   build_context.command_kind == Command_doc {
			// Ignore
		} else {
			f.flags |= AstFile_IsLazy
		}
	} else if lc == "no-instrumentation" {
		f.flags |= AstFile_NoInstrumentation
	} else {
		syntax_error(tok, "Unknown tag '%s'", lc)
	}

	return true
}
parse_file :: proc(p: ^Parser, f: ^AstFile) -> bool {
	if f.first_token.kind == Token_EOF {
		f.tokenizer.line_count = max(f.tokenizer.line_count, 1)
		return f.invalid_token_pos.line == 0
	}

	context.allocator = permanent_allocator()
	context.user_ptr = f
	loaded := f.tokenizer.loaded_file
	src := string(([^]u8)(loaded.data)[:int(loaded.size)])

	// core:odin/parser reads the whole file even if a leading tag excludes it.
	lexer := odin_tokenizer.Tokenizer {
		flags = {.Insert_Semicolon},
	}
	odin_tokenizer.init(&lexer, src, f.fullpath, report_error)
	tok := scan(&lexer, f)
	f.first_token = {
		string = tok.text,
		pos    = package_source_pos(f, tok.pos),
	}
	#partial switch tok.kind {
	case .EOF:
		f.first_token.kind = Token_EOF
		f.curr_token = f.first_token
		f.prev_token = f.first_token
		f.tokenizer.line_count = i32(max(lexer.line_count, 1))
		return f.error_count == 0
	case .Package:
		f.first_token.kind = Token_package
	case .Comment:
		f.first_token.kind = Token_Comment
	case .File_Tag:
		f.first_token.kind = Token_FileTag
	}

	tags := make([dynamic]Token, heap_allocator())
	defer delete(tags)
	first_invalid_token: Maybe(odin_tokenizer.Token)
	for tok.kind != .Package && tok.kind != .EOF && tok.kind != .Invalid {
		#partial switch tok.kind {
		case .Comment:
		case .File_Tag:
			append(
				&tags,
				Token {
					kind = Token_FileTag,
					string = tok.text,
					pos = package_source_pos(f, tok.pos),
				},
			)
		case:
			if first_invalid_token == nil {
				first_invalid_token = tok
			}
		}
		tok = scan(&lexer, f)
	}
	if tok.kind == .Invalid {
		return false
	}
	if tok.kind != .Package {
		begin_error_block()
		defer end_error_block()
		t := first_invalid_token.? or_else tok
		syntax_error(
			Token{string = t.text, pos = package_source_pos(f, t.pos)},
			"Expected a package declaration at the beginning of the file",
		)
		// IMPORTANT NOTE(bill): this is technically a race condition with the suggestion, but it's ony a suggession
		// so in practice is should be "fine"
		if f.pkg != nil && f.pkg.name != "" {
			error_line(
				"\tSuggestion: Add 'package %s' to the top of the file\n",
				f.pkg.name,
			)
		}
		return false
	}
	if t, ok := first_invalid_token.?; ok {
		syntax_error(
			package_source_pos(f, t.pos),
			"Expected only comments or lines starting with '#+' before the package declaration",
		)
		return false
	}

	package_name := scan(&lexer, f)
	if package_name.kind == .Invalid {
		return false
	}
	name_pos := package_source_pos(f, package_name.pos)
	if package_name.kind == .Ident {
		if package_name.text == "_" {
			syntax_error(name_pos, "Invalid package name '_'")
			f.error_count += 1
		} else if (f.pkg.kind != Package_Runtime &&
			   package_name.text == "runtime") ||
		   is_package_name_reserved(package_name.text) {
			syntax_error(
				name_pos,
				"Use of reserved package name '%s'",
				package_name.text,
			)
			f.error_count += 1
		}
	} else {
		report_error(
			package_name.pos,
			"Expected '%s' after package, got '%s'",
			odin_tokenizer.to_string(odin_tokenizer.Token_Kind.Ident),
			odin_tokenizer.token_to_string(package_name),
		)
	}

	for tag in tags {
		assert(tag.kind == Token_FileTag)
		assert(strings.has_prefix(tag.string, "#+"))
		if !parse_file_tag(checker_trim_whitespace(tag.string[2:]), tag, f) {
			return false
		}
	}
	if f.error_count != 0 {
		return false
	}

	// The core parser does not expose a token count and can recover past invalid tokens.
	tok = package_name
	for tok.kind != .EOF {
		tok = scan(&lexer, f)
		if tok.kind == .Invalid {
			return false
		}
	}
	f.tokenizer.line_count = i32(lexer.line_count)
	if f.error_count != 0 {
		return false
	}

	core_parser := odin_parser.default_parser()
	core_parser.err = report_error
	core_parser.warn = report_warning
	source := odin_ast.File {
		id       = int(f.id),
		fullpath = f.fullpath,
		src      = src,
	}
	if !odin_parser.parse_file(&core_parser, &source) || f.error_count != 0 {
		return false
	}
	f.curr_token = {
		kind = Token_EOF,
		pos  = package_source_pos(f, tok.pos),
	}
	prev := core_parser.prev_tok
	f.prev_token = {
		string = prev.text,
		pos    = package_source_pos(f, prev.pos),
	}
	#partial switch prev.kind {
	case .Semicolon:
		f.prev_token.kind = Token_Semicolon
	case .Close_Brace:
		f.prev_token.kind = Token_CloseBrace
	case .EOF:
		f.prev_token.kind = Token_EOF
	}
	f.curr_token_index = f.token_count - 1

	errors_before_conversion := error_thread_count()
	if !convert_ast_file(f, &source) {
		if error_thread_count() == errors_before_conversion {
			syntax_error(name_pos, "Failed to convert parsed file: %s", f.fullpath)
		}
		return false
	}

	base_dir := dir_from_path(f.fullpath)
	for &stmt in f.decls {
		f.total_file_decl_count += calc_decl_count(stmt)
		#partial switch stmt.kind {
		case Ast_WhenStmt, Ast_ExprStmt, Ast_ImportDecl, Ast_ForeignBlockDecl:
			f.delayed_decl_count += 1
		}
		if stmt.kind == Ast_ImportDecl {
			parse_setup_import_decl(p, f, base_dir, &stmt)
		}
	}
	parse_setup_file_decls(p, f, base_dir, &f.decls)

	for &queue in f.delayed_decls_queues {
		queue = make([dynamic]^Ast, 0, f.delayed_decl_count, ast_allocator(f))
	}
	return f.error_count == 0

	report_error :: proc(pos: odin_tokenizer.Pos, msg: string, args: ..any) {
		f := (^AstFile)(context.user_ptr)
		f.error_count += 1
		syntax_error(package_source_pos(f, pos), "%s", fmt.tprintf(msg, ..args))
	}

	report_warning :: proc(pos: odin_tokenizer.Pos, msg: string, args: ..any) {
		f := (^AstFile)(context.user_ptr)
		syntax_warning(
			Token{pos = package_source_pos(f, pos)},
			"%s",
			fmt.tprintf(msg, ..args),
		)
	}

	scan :: proc(
		lexer: ^odin_tokenizer.Tokenizer,
		f: ^AstFile,
	) -> odin_tokenizer.Token {
		tok := odin_tokenizer.scan(lexer)
		f.token_count += 1
		if tok.kind == .Invalid {
			f.invalid_token_pos = package_source_pos(f, tok.pos)
			syntax_error(
				f.invalid_token_pos,
				"Failed to parse file: %s; invalid token found in file",
				f.fullpath,
			)
		}
		return tok
	}
}
process_imported_file :: proc(
	p: ^Parser,
	imported_file: ImportedFile,
) -> ParseFileError {
	pkg := imported_file.pkg
	fi := imported_file.fi
	pos := imported_file.pos

	file := permanent_alloc_item(AstFile)
	file.pkg = pkg
	file.id = i32(imported_file.index + 1)
	err := init_ast_file(file, fi.fullpath)

	if err != ParseFile_None {
		if err == ParseFile_EmptyFile {
			if fi.fullpath == p.init_fullpath {
				syntax_error(pos, "Initial file is empty - %s\n", p.init_fullpath)
				return err
			}
		} else {
			#partial switch err {
			case ParseFile_WrongExtension:
				syntax_error(
					pos,
					"Failed to parse file: %s; invalid file extension: File must have the extension '.odin'",
					fi.name,
				)
			case ParseFile_InvalidFile:
				syntax_error(
					pos,
					"Failed to parse file: %s; invalid file or cannot be found",
					fi.name,
				)
			case ParseFile_Permission:
				syntax_error(
					pos,
					"Failed to parse file: %s; file permissions problem",
					fi.name,
				)
			case ParseFile_NotFound:
				syntax_error(
					pos,
					"Failed to parse file: %s; file cannot be found ('%s')",
					fi.name,
					fi.fullpath,
				)
			case ParseFile_FileTooLarge:
				syntax_error(
					pos,
					"Failed to parse file: %s; file is too large, exceeds maximum file size of 2 GiB",
					fi.name,
				)
			case ParseFile_Outside:
				syntax_error(
					pos,
					"Failed to parse file: %s; it resolves outside the project root and every collection ('%s')",
					fi.name,
					fi.fullpath,
				)
			}
			return err
		}
	}

	if strings.has_prefix(file.filename, "_") {
		syntax_error(pos, "Files cannot start with '_', got '%s'", file.fullpath)
	}

	parsed := parse_file(p, file)
	if file.invalid_token_pos.line != 0 {
		return ParseFile_InvalidToken
	}

	if parsed {
		mutex_lock(&pkg.files_mutex)
		append(&pkg.files, file)
		mutex_unlock(&pkg.files_mutex)

		mutex_lock(&pkg.name_mutex)
		if pkg.name == "" {
			pkg.name = file.package_name
		} else if pkg.name != file.package_name {
			if file.first_token.kind != Token_EOF {
				tok := file.package_token
				tok.pos.file_id = file.id
				tok.pos.line = max(tok.pos.line, 1)
				tok.pos.column = max(tok.pos.column, 1)
				begin_error_block()
				syntax_error(
					tok,
					"Different package name, expected '%s', got '%s'",
					pkg.name,
					file.package_name,
				)
				error_line(
					"\tSuggestion: Is this a single-file package? If so, try compiling using the `-file` flag.\n",
				)
				end_error_block()
			}
		}
		mutex_unlock(&pkg.name_mutex)

		sync.atomic_add(&p.total_line_count, int(file.tokenizer.line_count))
		sync.atomic_add(&p.total_token_count, file.token_count)
	}

	return ParseFile_None
}
parse_packages :: proc(p: ^Parser, init_filename: string) -> ParseFileError {
	init_fullpath := path_spelled_existing(
		permanent_allocator(),
		init_filename,
		nil,
	)
	if !path_is_directory(init_fullpath) &&
	   !strings.has_suffix(init_fullpath, ".odin") {
		error(
			TokenPos{},
			"Expected either a directory or a .odin file, got '%s'\n",
			init_filename,
		)
		return ParseFile_WrongExtension
	}

	p.init_fullpath = init_fullpath
	if !path_init_sandbox(init_fullpath) {
		return ParseFile_GeneralError
	}

	extra_fullpaths: StringSet
	string_set_init(&extra_fullpaths)
	defer string_set_destroy(&extra_fullpaths)

	{ 	// Add these packages serially and then process them parallel
		init_pos: TokenPos
		{
			ok: bool
			s := get_fullpath_base_collection(permanent_allocator(), "runtime", &ok)
			if !ok {
				compiler_error(
					"Unable to find The 'base:runtime' package. Is the ODIN_ROOT set up correctly?",
				)
			}
			try_add_import_path(p, s, s, init_pos, Package_Runtime)
		}

		try_add_import_path(
			p,
			init_fullpath,
			init_fullpath,
			init_pos,
			Package_Init,
		)

		if build_context.command_kind == Command_test {
			ok: bool
			s := get_fullpath_core_collection(permanent_allocator(), "testing", &ok)
			if !ok {
				compiler_error(
					"Unable to find The 'core:testing' package. Is the ODIN_ROOT set up correctly?",
				)
			}
			try_add_import_path(p, s, s, init_pos, Package_Normal)
		}

		for path in build_context.extra_packages {
			fullpath := path_spelled_existing(permanent_allocator(), path, nil)
			if !path_is_directory(fullpath) && !strings.has_suffix(fullpath, ".odin") {
				error(
					TokenPos{},
					"Expected either a directory or a .odin file, got '%s'\n",
					fullpath,
				)
				thread_pool_wait()
				return ParseFile_WrongExtension
			}
			string_set_add(
				&extra_fullpaths,
				package_identity_key(permanent_allocator(), fullpath),
			)
			try_add_import_path(p, fullpath, fullpath, init_pos, Package_Normal)
		}
	}

	thread_pool_wait()

	// NOTE(bill): It only matters than error has occured, not which error
	if any_errors() {
		return ParseFile_GeneralError
	}

	for pkg in p.packages {
		key := package_identity_key(heap_allocator(), pkg.fullpath)
		pkg.is_extra = string_set_exists(&extra_fullpaths, key)
		delete(key, heap_allocator())
		for file in pkg.files {
			sync.atomic_add(&p.total_seen_load_directive_count, sync.atomic_load(&file.seen_load_directive_count))
		}
	}

	sync.atomic_store_explicit(&g_parsing_done, true, .Relaxed)
	return ParseFile_None
}
