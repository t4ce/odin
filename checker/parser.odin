package checker

AddressingMode :: enum u8 {
	Addressing_Invalid         = 0, // invalid addressing mode
	Addressing_NoValue         = 1, // no value (void in C)
	Addressing_Value           = 2, // computed value (rvalue)
	Addressing_Context         = 3, // context value
	Addressing_Variable        = 4, // addressable variable (lvalue)
	Addressing_Constant        = 5, // constant
	Addressing_Type            = 6, // type
	Addressing_Builtin         = 7, // built-in procedure
	Addressing_ProcGroup       = 8, // procedure group (overloaded procedure)
	Addressing_MapIndex        = 9, // map index expression -
	//         lhs: acts like a Variable
	//         rhs: acts like OptionalOk
	Addressing_OptionalOk      = 10, // rhs: acts like a value with an optional boolean part (for existence check)
	Addressing_OptionalOkPtr   = 11, // rhs: same as OptionalOk but the value is a pointer
	Addressing_SoaVariable     = 12, // Struct-Of-Arrays indexed variable
	Addressing_SwizzleValue    = 13, // Swizzle indexed value
	Addressing_SwizzleVariable = 14, // Swizzle indexed variable
}

Addressing_Invalid :: AddressingMode.Addressing_Invalid
Addressing_NoValue :: AddressingMode.Addressing_NoValue
Addressing_Value :: AddressingMode.Addressing_Value
Addressing_Context :: AddressingMode.Addressing_Context
Addressing_Variable :: AddressingMode.Addressing_Variable
Addressing_Constant :: AddressingMode.Addressing_Constant
Addressing_Type :: AddressingMode.Addressing_Type
Addressing_Builtin :: AddressingMode.Addressing_Builtin
Addressing_ProcGroup :: AddressingMode.Addressing_ProcGroup
Addressing_MapIndex :: AddressingMode.Addressing_MapIndex
Addressing_OptionalOk :: AddressingMode.Addressing_OptionalOk
Addressing_OptionalOkPtr :: AddressingMode.Addressing_OptionalOkPtr
Addressing_SoaVariable :: AddressingMode.Addressing_SoaVariable
Addressing_SwizzleValue :: AddressingMode.Addressing_SwizzleValue
Addressing_SwizzleVariable :: AddressingMode.Addressing_SwizzleVariable

TypeAndValue :: struct {
	type:   ^Type,
	mode:   AddressingMode,
	is_lhs: bool, // Debug info
	value:  ExactValue,
}

AstTypeAndValue :: struct {
	type:      ^Type,
	mode:      AddressingMode,
	is_lhs:    bool, // Debug info
	value_ptr: ^ExactValue, // nullptr if there is no value
}

ParseFileError :: enum i32 {
	ParseFile_None,
	ParseFile_WrongExtension,
	ParseFile_InvalidFile,
	ParseFile_EmptyFile,
	ParseFile_Permission,
	ParseFile_NotFound,
	ParseFile_InvalidToken,
	ParseFile_GeneralError,
	ParseFile_FileTooLarge,
	ParseFile_DirectoryAlreadyExists,
	ParseFile_Outside,
	ParseFile_Count,
}

ParseFile_None :: ParseFileError.ParseFile_None
ParseFile_WrongExtension :: ParseFileError.ParseFile_WrongExtension
ParseFile_InvalidFile :: ParseFileError.ParseFile_InvalidFile
ParseFile_EmptyFile :: ParseFileError.ParseFile_EmptyFile
ParseFile_Permission :: ParseFileError.ParseFile_Permission
ParseFile_NotFound :: ParseFileError.ParseFile_NotFound
ParseFile_InvalidToken :: ParseFileError.ParseFile_InvalidToken
ParseFile_GeneralError :: ParseFileError.ParseFile_GeneralError
ParseFile_FileTooLarge :: ParseFileError.ParseFile_FileTooLarge
ParseFile_DirectoryAlreadyExists ::
	ParseFileError.ParseFile_DirectoryAlreadyExists
ParseFile_Outside :: ParseFileError.ParseFile_Outside
ParseFile_Count :: ParseFileError.ParseFile_Count

CommentGroup :: struct {
	list: []Token, // Token_Comment
}

PackageKind :: enum i32 {
	Package_Normal,
	Package_Runtime,
	Package_Init,
	Package_Builtin,
}

Package_Normal :: PackageKind.Package_Normal
Package_Runtime :: PackageKind.Package_Runtime
Package_Init :: PackageKind.Package_Init
Package_Builtin :: PackageKind.Package_Builtin

ImportedFile :: struct {
	pkg:   ^AstPackage,
	fi:    FileInfo,
	pos:   TokenPos, // import
	index: int,
}

AstFileFlag :: u32

AstFile_IsPrivatePkg :: 1 << 0
AstFile_IsPrivateFile :: 1 << 1

AstFile_IsLazy :: 1 << 4

AstFile_NoInstrumentation :: 1 << 5

AstDelayQueueKind :: enum i32 {
	AstDelayQueue_Import,
	AstDelayQueue_Expr,
	AstDelayQueue_COUNT,
}

AstDelayQueue_Import :: AstDelayQueueKind.AstDelayQueue_Import
AstDelayQueue_Expr :: AstDelayQueueKind.AstDelayQueue_Expr
AstDelayQueue_COUNT :: AstDelayQueueKind.AstDelayQueue_COUNT

AstFile :: struct {
	id:                              i32,
	source_origin:                   u64,
	index_in_pkg:                    i32, // once the package's files are sorted by name, see `check_create_file_scopes`
	flags:                           u32,
	pkg:                             ^AstPackage,
	scope:                           ^Scope,
	pkg_decl:                        ^Ast,
	fullpath:                        string,
	filename:                        string,
	directory:                       string,
	debug_checksum:                  ^string, // the backend's MD5 of the source as hex, made when debug info first needs it
	tokenizer:                       Tokenizer,
	lookahead:                       [dynamic]Token, // read by peeking, before the parser reaches them
	lookahead_index:                 int,
	token_count:                     int,
	curr_token_index:                int,
	first_token:                     Token,
	curr_token:                      Token,
	prev_token:                      Token, // previous non-comment
	invalid_token_pos:               TokenPos,
	token_edits:                     [dynamic]Token, // for `-strip-semicolon`
	package_token:                   Token,
	package_name:                    string,
	vet_flags:                       u64,
	feature_flags:                   u64,
	analysis_flags:                  u64,
	vet_flags_set:                   bool,
	feature_flags_set:               bool,
	analysis_flags_set:              bool,

	// >= 0: In Expression
	// <  0: In Control Clause
	// NOTE(bill): Used to prevent type literals in control clauses
	expr_level:                      int,
	allow_newline:                   bool, // Only valid for expr_level == 0
	allow_range:                     bool, // NOTE(bill): Ranges are only allowed in certain cases
	allow_in_expr:                   bool, // NOTE(bill): in expression are only allowed in certain cases
	in_foreign_block:                bool,
	allow_type:                      bool,
	in_when_statement:               bool,
	nesting_depth:                   i32, // the AST level of the node being parsed
	nesting_peak:                    i32, // the deepest AST level reached so far
	total_file_decl_count:           int,
	delayed_decl_count:              int,
	decls:                           []^Ast,
	imports:                         [dynamic]^Ast, // 'import'
	directive_count:                 int,
	curr_proc:                       ^Ast,
	error_count:                     int,
	lead_comment:                    ^CommentGroup, // Comment (block) before the decl
	line_comment:                    ^CommentGroup, // Comment after the semicolon
	docs:                            ^CommentGroup, // current docs
	comments:                        [dynamic]^CommentGroup, // All the comments!

	// This is effectively a queue but does not require any multi-threading capabilities
	delayed_decls_queues:            [int(
		AstDelayQueueKind.AstDelayQueue_COUNT,
	)][dynamic]^Ast,
	seen_load_directive_count:       int,
	fix_count:                       int,
	fix_prev_pos:                    TokenPos,
	llvm_metadata:                   ^LLVMOpaqueMetadata,
	llvm_metadata_scope:             ^LLVMOpaqueMetadata,

	//// Profiling /////
	time_to_load:                    f64, // seconds
	time_to_parse:                   f64, // seconds, tokenizing included, setting up the decls excluded
	time_to_setup_decls:             f64, // seconds, mostly finding and adding the imported packages
	cpu_time_to_load:                u64,
	cpu_time_to_parse:               u64,
	cpu_time_to_setup_decls:         u64,

	//// Semantic Checking /////
	collected_entities:              [dynamic]^Entity,
	collected_entities_out_of_order: bool,
	type_alias_candidates:           [dynamic]^Entity, // see `correct_type_aliases_in_package`
}

AstForeignFileKind :: enum i32 {
	AstForeignFile_Invalid,
	AstForeignFile_S, // Source,
	AstForeignFile_COUNT,
}

AstForeignFile_Invalid :: AstForeignFileKind.AstForeignFile_Invalid
AstForeignFile_S :: AstForeignFileKind.AstForeignFile_S
AstForeignFile_COUNT :: AstForeignFileKind.AstForeignFile_COUNT

AstForeignFile :: struct {
	kind:   AstForeignFileKind,
	source: string,
}

AstPackageExportedEntity :: struct {
	identifier: ^Ast,
	entity:     ^Entity,
}

AstPackage :: struct {
	kind:                  PackageKind,
	id:                    int,
	source_id:             u64,
	name:                  string,
	fullpath:              string,
	files:                 [dynamic]^AstFile,
	foreign_files:         [dynamic]AstForeignFile,
	is_single_file:        bool,
	order:                 int,
	files_to_parse:        int, // and one more until they are all added, see `parser_package_file_done`
	files_mutex:           BlockingMutex,
	foreign_files_mutex:   BlockingMutex,
	name_mutex:            BlockingMutex,

	// NOTE(bill): This must be a MPMCQueue
	exported_entity_queue: MPMCQueue(AstPackageExportedEntity),

	// NOTE(bill): Created/set in checker
	scope:                 ^Scope,
	decl_info:             ^DeclInfo,
	is_extra:              bool,
}

Parser :: struct {
	init_fullpath:                   string,
	imported_files:                  StringMap(^AstPackage),
	imported_files_mutex:            BlockingMutex,
	packages:                        [dynamic]^AstPackage,
	packages_mutex:                  BlockingMutex,
	file_to_process_count:           int,
	total_token_count:               int,
	total_line_count:                int,
	total_seen_load_directive_count: int,
	package_parsed_proc:             WorkerTaskProc, // if set, a task for each package once its files are parsed
}

ParserWorkerData :: struct {
	parser:        ^Parser,
	imported_file: ImportedFile,
}

ForeignFileWorkerData :: struct {
	parser:        ^Parser,
	imported_file: ImportedFile,
	foreign_kind:  AstForeignFileKind,
}

ProcInlining :: enum u8 {
	ProcInlining_none      = 0,
	ProcInlining_inline    = 1,
	ProcInlining_no_inline = 2,
}

ProcInlining_none :: ProcInlining.ProcInlining_none
ProcInlining_inline :: ProcInlining.ProcInlining_inline
ProcInlining_no_inline :: ProcInlining.ProcInlining_no_inline

ProcTailing :: enum u8 {
	ProcTailing_none      = 0,
	ProcTailing_must_tail = 1,
}

ProcTailing_none :: ProcTailing.ProcTailing_none
ProcTailing_must_tail :: ProcTailing.ProcTailing_must_tail

ProcTag :: u32

ProcTag_bounds_check :: 1 << 0
ProcTag_no_bounds_check :: 1 << 1
ProcTag_type_assert :: 1 << 2
ProcTag_no_type_assert :: 1 << 3

ProcTag_require_results :: 1 << 4
ProcTag_optional_ok :: 1 << 5
ProcTag_optional_allocator_error :: 1 << 6

ProcCallingConvention :: enum i32 {
	ProcCC_Invalid = 0,
	ProcCC_Odin = 1,
	ProcCC_Contextless = 2,
	ProcCC_CDecl = 3,
	ProcCC_StdCall = 4,
	ProcCC_FastCall = 5,
	ProcCC_None = 6,
	ProcCC_Naked = 7,
	ProcCC_InlineAsm = 8,
	ProcCC_Win64 = 9,
	ProcCC_SysV = 10,
	ProcCC_PreserveNone = 11,
	ProcCC_PreserveMost = 12,
	ProcCC_PreserveAll = 13,
	ProcCC_VectorCall = 14,
	ProcCC_MAX,
	ProcCC_ForeignBlockDefault = -1,
}

ProcCC_Invalid :: ProcCallingConvention.ProcCC_Invalid
ProcCC_Odin :: ProcCallingConvention.ProcCC_Odin
ProcCC_Contextless :: ProcCallingConvention.ProcCC_Contextless
ProcCC_CDecl :: ProcCallingConvention.ProcCC_CDecl
ProcCC_StdCall :: ProcCallingConvention.ProcCC_StdCall
ProcCC_FastCall :: ProcCallingConvention.ProcCC_FastCall
ProcCC_None :: ProcCallingConvention.ProcCC_None
ProcCC_Naked :: ProcCallingConvention.ProcCC_Naked
ProcCC_InlineAsm :: ProcCallingConvention.ProcCC_InlineAsm
ProcCC_Win64 :: ProcCallingConvention.ProcCC_Win64
ProcCC_SysV :: ProcCallingConvention.ProcCC_SysV
ProcCC_PreserveNone :: ProcCallingConvention.ProcCC_PreserveNone
ProcCC_PreserveMost :: ProcCallingConvention.ProcCC_PreserveMost
ProcCC_PreserveAll :: ProcCallingConvention.ProcCC_PreserveAll
ProcCC_VectorCall :: ProcCallingConvention.ProcCC_VectorCall
ProcCC_MAX :: ProcCallingConvention.ProcCC_MAX
ProcCC_ForeignBlockDefault :: ProcCallingConvention.ProcCC_ForeignBlockDefault

StateFlag :: u8

StateFlag_bounds_check :: 1 << 0
StateFlag_no_bounds_check :: 1 << 1
StateFlag_type_assert :: 1 << 2
StateFlag_no_type_assert :: 1 << 3

StateFlag_bounds_check_proven :: 1 << 4 // the bounds check of this index or slice expression itself passes, see check_escape.cpp

StateFlag_SelectorCallExpr :: 1 << 5
StateFlag_DirectiveWasFalse :: 1 << 6

StateFlag_BeenHandled :: 1 << 7

ViralStateFlag :: u8

ViralStateFlag_ContainsDeferredProcedure :: 1 << 0
ViralStateFlag_ContainsOrBreak :: 1 << 1
ViralStateFlag_ContainsOrReturn :: 1 << 2

FieldFlag :: u32

FieldFlag_NONE :: 0
FieldFlag_ellipsis :: 1 << 0
FieldFlag_using :: 1 << 1
FieldFlag_no_alias :: 1 << 2
FieldFlag_c_vararg :: 1 << 3

FieldFlag_const :: 1 << 5
FieldFlag_any_int :: 1 << 6
FieldFlag_subtype :: 1 << 7
FieldFlag_by_ptr :: 1 << 8
FieldFlag_no_broadcast :: 1 << 9 // disallow array programming

FieldFlag_no_capture :: 1 << 11
FieldFlag_soa_split :: 1 << 12

// Internal use by the parser only
FieldFlag_Tags :: 1 << 15
FieldFlag_Results :: 1 << 16

FieldFlag_Unknown :: 1 << 30
FieldFlag_Invalid :: 1 << 31

// Parameter List Restrictions
FieldFlag_Signature ::
	FieldFlag_ellipsis |
	FieldFlag_using |
	FieldFlag_no_alias |
	FieldFlag_c_vararg |
	FieldFlag_const |
	FieldFlag_any_int |
	FieldFlag_by_ptr |
	FieldFlag_no_broadcast |
	FieldFlag_no_capture

FieldFlag_Struct ::
	FieldFlag_using | FieldFlag_subtype | FieldFlag_soa_split | FieldFlag_Tags

StmtAllowFlag :: u32

StmtAllowFlag_None :: 0
StmtAllowFlag_In :: 1 << 0
StmtAllowFlag_Label :: 1 << 1

UnionTypeKind :: enum u8 {
	UnionType_Normal = 0,
	UnionType_no_nil = 2,
	UnionType_shared_nil = 3,
	UnionType_COUNT,
}

UnionType_Normal :: UnionTypeKind.UnionType_Normal
UnionType_no_nil :: UnionTypeKind.UnionType_no_nil
UnionType_shared_nil :: UnionTypeKind.UnionType_shared_nil
UnionType_COUNT :: UnionTypeKind.UnionType_COUNT

AstSplitArgs :: struct {
	positional: []^Ast,
	named:      []^Ast,
}

// A base the body writes through (e.g. `out` of `out[i] = x`, or `p` of `p.x = y`), which the loop over the snapshot reads once
AstRangeSnapshotTarget :: struct {
	base: ^Ast,
	uses: []^Ast, // the occurrences of it the body writes through
}

// What the body of a range loop over an array with a header writes, when nothing else in it could change the header,
// see `escape_range_snapshots`
AstRangeSnapshot :: struct {
	writes_elems: bool, // through the loop's value
	columns:      []i32, // of an #soa array, those the body writes
	outer:        []^Entity, // the outer locals and globals
	targets:      []AstRangeSnapshotTarget,
}

AsmMemoryOperandKind :: enum u8 {
	AsmMemoryOperand_Default,
	AsmMemoryOperand_Pre,
	AsmMemoryOperand_Post,
	AsmMemoryOperand_COUNT,
}

AsmMemoryOperand_Default :: AsmMemoryOperandKind.AsmMemoryOperand_Default
AsmMemoryOperand_Pre :: AsmMemoryOperandKind.AsmMemoryOperand_Pre
AsmMemoryOperand_Post :: AsmMemoryOperandKind.AsmMemoryOperand_Post
AsmMemoryOperand_COUNT :: AsmMemoryOperandKind.AsmMemoryOperand_COUNT

AsmMemClassify :: struct {
	base:           ^Ast,
	index:          ^Ast,
	scale:          ^Ast,
	scale_op:       Token,
	label:          ^Ast, // IP-relative disp, if any
	disp_total:     i64,
	has_disp_const: bool,
	ok:             bool,
}

AstIdent :: struct {
	token:    Token,
	entity:   ^Entity,
	hash:     u32,
	interned: InternedString,
}

AstImplicit :: Token

AstUninit :: Token

AstBasicLit :: struct {
	token: Token,
}

AstBasicDirective :: struct {
	token: Token,
	name:  Token,
}

AstEllipsis :: struct {
	token: Token,
	expr:  ^Ast,
}

AstProcGroup :: struct {
	token: Token,
	open:  Token,
	close: Token,
	args:  []^Ast,
}

AstAsmGroup :: struct {
	token: Token,
	open:  Token,
	close: Token,
	args:  []^Ast,
}

AstProcLit :: struct {
	type:          ^Ast,
	body:          ^Ast,
	tags:          u64,
	inlining:      ProcInlining,
	tailing:       ProcTailing,
	where_token:   Token,
	where_clauses: []^Ast,
	decl:          ^DeclInfo,
}

AstCompoundLit :: struct {
	type:        ^Ast,
	elems:       []^Ast,
	open:        Token,
	close:       Token,
	max_count:   i64,
	tag:         ^Ast,
	soa_backing: ^Type, /*the #soa[N]T an #soa[]T literal is a slice of*/
}

AstAsmTemplate :: struct {
	token:            Token,
	signature:        ^Ast,
	specs:            []^Ast,
	clobbers:         []^Ast,
	instructions:     []^Ast,
	end:              Token,
	anonymous_entity: ^Entity,
}

AstAsmRegister :: struct {
	token: Token,
	name:  Token,
	flag:  Token,
}

AstAsmSpec :: struct {
	name:       ^Ast,
	tied_name:  ^Ast,
	type:       ^Ast,
	value:      ^Ast,
	directives: [dynamic]^Ast,
}

AstAsmClobber :: struct {
	token: Token,
	name:  Token,
	value: ^Ast,
}

AstAsmLabelDecl :: struct {
	token: Token,
	name:  ^Ast,
}

AstAsmInstruction :: struct {
	name:             ^Ast,
	operands:         []^Ast,
	mnemonic:         u16,
	suffix_flags:     u8,
	valid_form_index: i32,
	facts:            ^AsmInstructionFacts,
}

AstAsmMemoryTerm :: struct {
	op:       Token,
	operand:  ^Ast,
	scale_op: Token,
	scale:    ^Ast,
}

AstAsmMemoryOperand :: struct {
	kind:             AsmMemoryOperandKind,
	open:             Token,
	segment_override: ^Ast,
	terms:            []^Ast,
	classify:         AsmMemClassify,
	type:             ^Ast,
	close:            Token,
}

AstAsmRegisterGroup :: struct {
	open:        Token,
	registers:   [dynamic]^Ast,
	range_token: Token,
	close:       Token,
	type:        ^Ast,
}

AstAsmDirective :: struct {
	token:    Token,
	name:     Token,
	operands: []^Ast,
}

Ast_ExprBegin :: bool

AstBadExpr :: struct {
	begin: Token,
	end:   Token,
}

AstTagExpr :: struct {
	token: Token,
	name:  Token,
	expr:  ^Ast,
}

AstUnaryExpr :: struct {
	op:   Token,
	expr: ^Ast,
}

AstBinaryExpr :: struct {
	op:    Token,
	left:  ^Ast,
	right: ^Ast,
}

AstParenExpr :: struct {
	expr:  ^Ast,
	open:  Token,
	close: Token,
}

AstSelectorExpr :: struct {
	token:             Token,
	expr:              ^Ast,
	selector:          ^Ast,
	swizzle_count:     u8, /*maximum of 4 components, if set, count >= 2*/
	swizzle_indices:   u8, /*2 bits per component*/
	is_bit_field:      bool,
	is_soa_column:     bool,
	is_soa_split_view: bool,
}

AstImplicitSelectorExpr :: struct {
	token:    Token,
	selector: ^Ast,
}

AstSelectorCallExpr :: struct {
	token:         Token,
	expr:          ^Ast,
	call:          ^Ast,
	modified_call: bool,
}

AstIndexExpr :: struct {
	expr:  ^Ast,
	index: ^Ast,
	open:  Token,
	close: Token,
}

AstDerefExpr :: struct {
	expr: ^Ast,
	op:   Token,
}

AstSliceExpr :: struct {
	expr:     ^Ast,
	open:     Token,
	close:    Token,
	interval: Token,
	low:      ^Ast,
	high:     ^Ast,
}

AstCallExpr :: struct {
	proc_:               ^Ast,
	args:                []^Ast,
	open:                Token,
	close:               Token,
	ellipsis:            Token,
	inlining:            ProcInlining,
	tailing:             ProcTailing,
	optional_ok_one:     bool,
	was_selector:        bool,
	split_args:          ^AstSplitArgs,
	entity_procedure_of: ^Entity,
	objc_super_target:   ^Type, /* objc_super(): the object's type before it was converted to the superclass */
}

AstFieldValue :: struct {
	eq:    Token,
	field: ^Ast,
	value: ^Ast,
}

AstEnumFieldValue :: struct {
	name:    ^Ast,
	value:   ^Ast,
	docs:    ^CommentGroup,
	comment: ^CommentGroup,
}

AstTernaryIfExpr :: struct {
	x:    ^Ast,
	cond: ^Ast,
	y:    ^Ast,
}

AstTernaryWhenExpr :: struct {
	x:    ^Ast,
	cond: ^Ast,
	y:    ^Ast,
}

AstOrElseExpr :: struct {
	x:     ^Ast,
	token: Token,
	y:     ^Ast,
}

AstOrReturnExpr :: struct {
	expr:  ^Ast,
	token: Token,
}

AstOrBranchExpr :: struct {
	expr:  ^Ast,
	token: Token,
	label: ^Ast,
}

AstTypeAssertion :: struct {
	expr:        ^Ast,
	dot:         Token,
	type:        ^Ast,
	type_hint:   ^Type,
	ignores:     [2]bool,
	optional_ok: bool,
}

AstTypeCast :: struct {
	token: Token,
	type:  ^Ast,
	expr:  ^Ast,
}

AstAutoCast :: struct {
	token: Token,
	expr:  ^Ast,
}

AstMatrixIndexExpr :: struct {
	expr:         ^Ast,
	row_index:    ^Ast,
	column_index: ^Ast,
	open:         Token,
	close:        Token,
}

Ast_ExprEnd :: bool

Ast_StmtBegin :: bool

AstBadStmt :: struct {
	begin: Token,
	end:   Token,
}

AstEmptyStmt :: struct {
	token: Token,
}

AstExprStmt :: struct {
	expr: ^Ast,
}

AstAssignStmt :: struct {
	op:  Token,
	lhs: []^Ast,
	rhs: []^Ast,
}

Ast_ComplexStmtBegin :: bool

AstBlockStmt :: struct {
	scope: ^Scope,
	stmts: []^Ast,
	label: ^Ast,
	open:  Token,
	close: Token,
}

AstIfStmt :: struct {
	scope:     ^Scope,
	token:     Token,
	label:     ^Ast,
	init:      ^Ast,
	cond:      ^Ast,
	body:      ^Ast,
	else_stmt: ^Ast,
}

AstWhenStmt :: struct {
	token:              Token,
	cond:               ^Ast,
	body:               ^Ast,
	else_stmt:          ^Ast,
	is_cond_determined: bool,
	determined_cond:    bool,
}

AstReturnStmt :: struct {
	token:   Token,
	results: []^Ast,
}

AstForStmt :: struct {
	scope: ^Scope,
	token: Token,
	label: ^Ast,
	init:  ^Ast,
	cond:  ^Ast,
	post:  ^Ast,
	body:  ^Ast,
}

AstRangeStmt :: struct {
	scope:    ^Scope,
	token:    Token,
	label:    ^Ast,
	init:     ^Ast,
	vals:     []^Ast,
	in_token: Token,
	expr:     ^Ast,
	body:     ^Ast,
	reverse:  bool,
	snapshot: ^AstRangeSnapshot,
}

AstUnrollRangeStmt :: struct {
	scope:        ^Scope,
	unroll_token: Token,
	init:         ^Ast,
	args:         []^Ast,
	for_token:    Token,
	val0:         ^Ast,
	val1:         ^Ast,
	in_token:     Token,
	expr:         ^Ast,
	body:         ^Ast,
}

AstCaseClause :: struct {
	scope:           ^Scope,
	token:           Token,
	list:            []^Ast,
	stmts:           []^Ast,
	implicit_entity: ^Entity,
}

AstSwitchStmt :: struct {
	scope:   ^Scope,
	token:   Token,
	label:   ^Ast,
	init:    ^Ast,
	tag:     ^Ast,
	body:    ^Ast,
	partial: bool,
}

AstTypeSwitchStmt :: struct {
	scope:   ^Scope,
	token:   Token,
	label:   ^Ast,
	tag:     ^Ast,
	body:    ^Ast,
	partial: bool,
}

AstDeferStmt :: struct {
	token: Token,
	stmt:  ^Ast,
}

AstBranchStmt :: struct {
	token: Token,
	label: ^Ast,
}

AstUsingStmt :: struct {
	token: Token,
	list:  []^Ast,
}

Ast_ComplexStmtEnd :: bool

Ast_StmtEnd :: bool

Ast_DeclBegin :: bool

AstBadDecl :: struct {
	begin: Token,
	end:   Token,
}

AstForeignBlockDecl :: struct {
	token:           Token,
	foreign_library: ^Ast,
	body:            ^Ast,
	attributes:      [dynamic]^Ast,
	docs:            ^CommentGroup,
}

AstLabel :: struct {
	token: Token,
	name:  ^Ast,
}

AstValueDecl :: struct {
	names:      []^Ast,
	type:       ^Ast,
	values:     []^Ast,
	attributes: [dynamic]^Ast,
	docs:       ^CommentGroup,
	comment:    ^CommentGroup,
	is_using:   bool,
	is_mutable: bool,
}

AstPackageDecl :: struct {
	token:   Token,
	name:    Token,
	docs:    ^CommentGroup,
	comment: ^CommentGroup,
}

AstImportDecl :: struct {
	package_:     ^AstPackage,
	token:        Token,
	relpath:      Token,
	fullpath:     string,
	spelled_path: string,
	import_name:  Token,
	attributes:   [dynamic]^Ast,
	docs:         ^CommentGroup,
	comment:      ^CommentGroup,
}

AstForeignImportDecl :: struct {
	token:              Token,
	filepaths:          []^Ast,
	multiple_filepaths: bool,
	library_name:       Token,
	collection_name:    string,
	fullpaths:          []string,
	attributes:         [dynamic]^Ast,
	docs:               ^CommentGroup,
	comment:            ^CommentGroup,
}

Ast_DeclEnd :: bool

AstAttribute :: struct {
	token: Token,
	elems: []^Ast,
	open:  Token,
	close: Token,
}

AstField :: struct {
	names:         []^Ast,
	type:          ^Ast,
	default_value: ^Ast,
	tag:           Token,
	flags:         u32,
	docs:          ^CommentGroup,
	comment:       ^CommentGroup,
}

AstBitFieldField :: struct {
	name:     ^Ast,
	type:     ^Ast,
	bit_size: ^Ast,
	tag:      Token,
	docs:     ^CommentGroup,
	comment:  ^CommentGroup,
}

AstFieldList :: struct {
	token: Token,
	list:  []^Ast,
}

Ast_TypeBegin :: bool

AstTypeidType :: struct {
	token:          Token,
	specialization: ^Ast,
}

AstHelperType :: struct {
	token: Token,
	type:  ^Ast,
}

AstDistinctType :: struct {
	token: Token,
	type:  ^Ast,
}

AstPolyType :: struct {
	token:          Token,
	type:           ^Ast,
	specialization: ^Ast,
}

AstProcType :: struct {
	scope:              ^Scope,
	token:              Token,
	params:             ^Ast,
	results:            ^Ast,
	tags:               u64,
	calling_convention: ProcCallingConvention,
	generic:            bool,
	diverging:          bool,
}

AstPointerType :: struct {
	token: Token,
	type:  ^Ast,
	tag:   ^Ast,
}

AstRelativeType :: struct {
	tag:  ^Ast,
	type: ^Ast,
}

AstMultiPointerType :: struct {
	token: Token,
	type:  ^Ast,
}

AstArrayType :: struct {
	token: Token,
	count: ^Ast,
	elem:  ^Ast,
	tag:   ^Ast,
}

AstDynamicArrayType :: struct {
	token: Token,
	elem:  ^Ast,
	tag:   ^Ast,
}

AstFixedCapacityDynamicArrayType :: struct {
	token:    Token,
	capacity: ^Ast,
	elem:     ^Ast,
	tag:      ^Ast,
}

AstStructType :: struct {
	scope:              ^Scope,
	token:              Token,
	fields:             []^Ast,
	field_count:        int,
	polymorphic_params: ^Ast,
	align:              ^Ast,
	min_field_align:    ^Ast,
	max_field_align:    ^Ast,
	where_token:        Token,
	where_clauses:      []^Ast,
	is_packed:          bool,
	is_raw_union:       bool,
	is_no_copy:         bool,
	is_all_or_none:     bool,
	is_simple:          bool,
}

AstUnionType :: struct {
	scope:              ^Scope,
	token:              Token,
	variants:           []^Ast,
	polymorphic_params: ^Ast,
	align:              ^Ast,
	kind:               UnionTypeKind,
	where_token:        Token,
	where_clauses:      []^Ast,
}

AstEnumType :: struct {
	scope:     ^Scope,
	token:     Token,
	base_type: ^Ast,
	fields:    []^Ast, /* FieldValue */
	is_using:  bool,
}

AstBitSetType :: struct {
	token:      Token,
	elem:       ^Ast,
	underlying: ^Ast,
}

AstBitFieldType :: struct {
	scope:        ^Scope,
	token:        Token,
	backing_type: ^Ast,
	open:         Token,
	fields:       []^Ast, /* BitFieldField */
	close:        Token,
}

AstMapType :: struct {
	token: Token,
	count: ^Ast,
	key:   ^Ast,
	value: ^Ast,
}

AstMatrixType :: struct {
	token:        Token,
	row_count:    ^Ast,
	column_count: ^Ast,
	elem:         ^Ast,
	is_row_major: bool,
}

Ast_TypeEnd :: bool

AstCommonStuff :: struct {
	kind:              AstKind, // u16
	state_flags:       u8,
	viral_state_flags: u8,
	file_id:           i32,
	tav:               AstTypeAndValue,
}

Ast :: struct {
	kind:              AstKind, // u16
	state_flags:       u8,
	viral_state_flags: u8,
	file_id:           i32,
	tav:               AstTypeAndValue,

	// IMPORTANT NOTE(bill): This must be at the end since the AST is allocated to be size of the variant
	using _:           struct #raw_union {
		Ident:                         AstIdent,
		Implicit:                      AstImplicit,
		Uninit:                        AstUninit,
		BasicLit:                      AstBasicLit,
		BasicDirective:                AstBasicDirective,
		Ellipsis:                      AstEllipsis,
		ProcGroup:                     AstProcGroup,
		AsmGroup:                      AstAsmGroup,
		ProcLit:                       AstProcLit,
		CompoundLit:                   AstCompoundLit,
		AsmTemplate:                   AstAsmTemplate,
		AsmRegister:                   AstAsmRegister,
		AsmSpec:                       AstAsmSpec,
		AsmClobber:                    AstAsmClobber,
		AsmLabelDecl:                  AstAsmLabelDecl,
		AsmInstruction:                AstAsmInstruction,
		AsmMemoryTerm:                 AstAsmMemoryTerm,
		AsmMemoryOperand:              AstAsmMemoryOperand,
		AsmRegisterGroup:              AstAsmRegisterGroup,
		AsmDirective:                  AstAsmDirective,
		_ExprBegin:                    Ast_ExprBegin,
		BadExpr:                       AstBadExpr,
		TagExpr:                       AstTagExpr,
		UnaryExpr:                     AstUnaryExpr,
		BinaryExpr:                    AstBinaryExpr,
		ParenExpr:                     AstParenExpr,
		SelectorExpr:                  AstSelectorExpr,
		ImplicitSelectorExpr:          AstImplicitSelectorExpr,
		SelectorCallExpr:              AstSelectorCallExpr,
		IndexExpr:                     AstIndexExpr,
		DerefExpr:                     AstDerefExpr,
		SliceExpr:                     AstSliceExpr,
		CallExpr:                      AstCallExpr,
		FieldValue:                    AstFieldValue,
		EnumFieldValue:                AstEnumFieldValue,
		TernaryIfExpr:                 AstTernaryIfExpr,
		TernaryWhenExpr:               AstTernaryWhenExpr,
		OrElseExpr:                    AstOrElseExpr,
		OrReturnExpr:                  AstOrReturnExpr,
		OrBranchExpr:                  AstOrBranchExpr,
		TypeAssertion:                 AstTypeAssertion,
		TypeCast:                      AstTypeCast,
		AutoCast:                      AstAutoCast,
		MatrixIndexExpr:               AstMatrixIndexExpr,
		_ExprEnd:                      Ast_ExprEnd,
		_StmtBegin:                    Ast_StmtBegin,
		BadStmt:                       AstBadStmt,
		EmptyStmt:                     AstEmptyStmt,
		ExprStmt:                      AstExprStmt,
		AssignStmt:                    AstAssignStmt,
		_ComplexStmtBegin:             Ast_ComplexStmtBegin,
		BlockStmt:                     AstBlockStmt,
		IfStmt:                        AstIfStmt,
		WhenStmt:                      AstWhenStmt,
		ReturnStmt:                    AstReturnStmt,
		ForStmt:                       AstForStmt,
		RangeStmt:                     AstRangeStmt,
		UnrollRangeStmt:               AstUnrollRangeStmt,
		CaseClause:                    AstCaseClause,
		SwitchStmt:                    AstSwitchStmt,
		TypeSwitchStmt:                AstTypeSwitchStmt,
		DeferStmt:                     AstDeferStmt,
		BranchStmt:                    AstBranchStmt,
		UsingStmt:                     AstUsingStmt,
		_ComplexStmtEnd:               Ast_ComplexStmtEnd,
		_StmtEnd:                      Ast_StmtEnd,
		_DeclBegin:                    Ast_DeclBegin,
		BadDecl:                       AstBadDecl,
		ForeignBlockDecl:              AstForeignBlockDecl,
		Label:                         AstLabel,
		ValueDecl:                     AstValueDecl,
		PackageDecl:                   AstPackageDecl,
		ImportDecl:                    AstImportDecl,
		ForeignImportDecl:             AstForeignImportDecl,
		_DeclEnd:                      Ast_DeclEnd,
		Attribute:                     AstAttribute,
		Field:                         AstField,
		BitFieldField:                 AstBitFieldField,
		FieldList:                     AstFieldList,
		_TypeBegin:                    Ast_TypeBegin,
		TypeidType:                    AstTypeidType,
		HelperType:                    AstHelperType,
		DistinctType:                  AstDistinctType,
		PolyType:                      AstPolyType,
		ProcType:                      AstProcType,
		PointerType:                   AstPointerType,
		RelativeType:                  AstRelativeType,
		MultiPointerType:              AstMultiPointerType,
		ArrayType:                     AstArrayType,
		DynamicArrayType:              AstDynamicArrayType,
		FixedCapacityDynamicArrayType: AstFixedCapacityDynamicArrayType,
		StructType:                    AstStructType,
		UnionType:                     AstUnionType,
		EnumType:                      AstEnumType,
		BitSetType:                    AstBitSetType,
		BitFieldType:                  AstBitFieldType,
		MapType:                       AstMapType,
		MatrixType:                    AstMatrixType,
		_TypeEnd:                      Ast_TypeEnd,
	},
}

PARSER_MAX_FIX_COUNT :: 6
