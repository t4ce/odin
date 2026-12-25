package checker

// checker.hpp

// ExprInfo stores information used for "untyped" expressions
ExprInfo :: struct {
	mode:   AddressingMode,
	is_lhs: bool, // Debug info
	type:   ^Type,
	value:  ExactValue,
}

ExprKind :: enum i32 {
	Expr_Expr,
	Expr_Stmt,
}

Expr_Expr :: ExprKind.Expr_Expr
Expr_Stmt :: ExprKind.Expr_Stmt

// Statements and Declarations
StmtFlag :: u32

Stmt_BreakAllowed :: 1 << 0
Stmt_ContinueAllowed :: 1 << 1
Stmt_FallthroughAllowed :: 1 << 2

Stmt_TypeSwitch :: 1 << 4

Stmt_CheckScopeDecls :: 1 << 5

BuiltinProcPkg :: enum i32 {
	BuiltinProcPkg_builtin,
	BuiltinProcPkg_intrinsics,
	BuiltinProcPkg_COUNT,
}

BuiltinProcPkg_builtin :: BuiltinProcPkg.BuiltinProcPkg_builtin
BuiltinProcPkg_intrinsics :: BuiltinProcPkg.BuiltinProcPkg_intrinsics
BuiltinProcPkg_COUNT :: BuiltinProcPkg.BuiltinProcPkg_COUNT

BuiltinProc :: struct {
	name:           string,
	arg_count:      int,
	variadic:       bool,
	kind:           ExprKind,
	pkg:            BuiltinProcPkg,
	diverging:      bool,
	ignore_results: bool, // ignores require results handling
}

// Operand is used as an intermediate value whilst checking
// Operands store an addressing mode, the expression being evaluated,
// its type and node, and other specific information for certain
// addressing modes
// Its zero-value is a valid "invalid operand"
Operand :: struct {
	mode:                 AddressingMode,
	type:                 ^Type,
	value:                ExactValue,
	expr:                 ^Ast,
	builtin_id:           BuiltinProcId,
	proc_group:           ^Entity,
	deferred_untyped_arg: bool, // untyped arg (`{...}`, `.Member`) whose type is resolved from a poly param later
}

BlockLabel :: struct {
	name:  string,
	label: ^Ast, //  Ast_Label;
}

DeferredProcedureKind :: enum i32 {
	DeferredProcedure_none,
	DeferredProcedure_in,
	DeferredProcedure_out,
	DeferredProcedure_in_out,
	DeferredProcedure_in_by_ptr,
	DeferredProcedure_out_by_ptr,
	DeferredProcedure_in_out_by_ptr,
}

DeferredProcedure_none :: DeferredProcedureKind.DeferredProcedure_none
DeferredProcedure_in :: DeferredProcedureKind.DeferredProcedure_in
DeferredProcedure_out :: DeferredProcedureKind.DeferredProcedure_out
DeferredProcedure_in_out :: DeferredProcedureKind.DeferredProcedure_in_out
DeferredProcedure_in_by_ptr ::
	DeferredProcedureKind.DeferredProcedure_in_by_ptr
DeferredProcedure_out_by_ptr ::
	DeferredProcedureKind.DeferredProcedure_out_by_ptr
DeferredProcedure_in_out_by_ptr ::
	DeferredProcedureKind.DeferredProcedure_in_out_by_ptr

DeferredProcedure :: struct {
	kind:   DeferredProcedureKind,
	entity: ^Entity,
}

InstrumentationFlag :: enum i32 {
	Instrumentation_Enabled  = -1,
	Instrumentation_Default  = 0,
	Instrumentation_Disabled = +1,
}

Instrumentation_Enabled :: InstrumentationFlag.Instrumentation_Enabled
Instrumentation_Default :: InstrumentationFlag.Instrumentation_Default
Instrumentation_Disabled :: InstrumentationFlag.Instrumentation_Disabled

AttributeContext :: struct {
	link_name:                     string,
	link_prefix:                   string,
	link_suffix:                   string,
	link_section:                  string,
	linkage:                       string,
	init_expr_list_count:          int,
	align:                         i64,
	thread_local_model:            string,
	deprecated_message:            string,
	warning_message:               string,
	deferred_procedure:            DeferredProcedure,
	using _:                       bit_field u32 {
		is_export:             bool | 1,
		is_static:             bool | 1,
		require_results:       bool | 1,
		require_declaration:   bool | 1,
		has_disabled_proc:     bool | 1,
		disabled_proc:         bool | 1,
		test:                  bool | 1,
		init:                  bool | 1,
		fini:                  bool | 1,
		set_cold:              bool | 1,
		entry_point_only:      bool | 1,
		instrumentation_enter: bool | 1,
		instrumentation_exit:  bool | 1,
		no_sanitize_address:   bool | 1,
		no_sanitize_memory:    bool | 1,
		no_sanitize_thread:    bool | 1,
		rodata:                bool | 1,
		ignore_duplicates:     bool | 1,
	},
	optimization_mode:             u32, // ProcedureOptimizationMode
	foreign_import_priority_index: i64,
	extra_linker_flags:            string,
	no_instrumentation:            InstrumentationFlag,
	objc_class:                    string,
	objc_name:                     string,
	objc_selector:                 string,
	objc_type:                     ^Type,
	objc_superclass:               ^Type,
	objc_ivar:                     ^Type,
	objc_context_provider:         ^Entity,
	objc_is_class_method:          bool,
	objc_is_implementation:        bool, // This struct or proc provides a class/method implementation, not a binding to an existing type.
	objc_is_disabled_implement:    bool, // This means the method explicitly set @objc_implement to false so it won't be inferred from the class' attribute.
	require_target_feature:        string, // required by the target micro-architecture
	enable_target_feature:         string, // will be enabled for the procedure only
	fast_math_flags:               u64,
	futex:                         u8, // ProcedureFutex
	futex_parameter:               string,
	synchronizes:                  u8, // OdinAtomicMemoryOrder, .Relaxed when it synchronizes nothing
	synchronizes_shared:           bool, // only reads, as a shared lock does
	raddbg_type_view:              bool,
	raddbg_type_view_string:       string,
}

ProcCheckedState :: enum u8 {
	ProcCheckedState_Unchecked,
	ProcCheckedState_InProgress,
	ProcCheckedState_Checked,
	ProcCheckedState_COUNT,
}

ProcCheckedState_Unchecked :: ProcCheckedState.ProcCheckedState_Unchecked
ProcCheckedState_InProgress :: ProcCheckedState.ProcCheckedState_InProgress
ProcCheckedState_Checked :: ProcCheckedState.ProcCheckedState_Checked
ProcCheckedState_COUNT :: ProcCheckedState.ProcCheckedState_COUNT

VariadicReuseData :: struct {
	slice_type: ^Type, // ..elem_type
	max_count:  i64,
}

ProcDeclInfo :: struct {
	next_mutex:               BlockingMutex, // for `nested_to_check`
	nested_to_check:          [dynamic]^ProcInfo, // nested procedures to check once this body is checked
	asm_templates_to_check:   [dynamic]^Entity, // the asm templates whose bodies are checked once this body is checked, see `check_asm_template_body_later`
	gen_proc_type:            ^Type, // Precalculated
	para_poly_original:       ^Entity,
	enclosing_signature:      ^Type,
	gen_proc_info:            ^ProcInfo, // a specialization's body, queued for checking when it is first used
	proc_info:                ^ProcInfo, // its body, once checked
	proc_checked_mutex:       BlockingMutex,
	proc_checked_state:       ProcCheckedState,
	defer_use_checked:        bool,
	defer_used:               int,
	escape_index:             i32, // of its body, see `EscapeGraph`
	escapes_analysed:         bool,
	escape_flows:             []EscapeFlow, // see `escape_call`
	labels:                   [dynamic]BlockLabel,
	variadic_reuses:          [dynamic]VariadicReuseData,
	variadic_reuse_max_bytes: i64,
	variadic_reuse_max_align: i64,

	// NOTE(bill): this is to prevent a race condition since these procedure literals can be created anywhere at any time
	code_gen_module:          ^lbModule,
	local_proc_name:          ^string, // the backend's name for a procedure declared in a procedure body
}

// DeclInfo is used to store information of certain declarations to allow for "any order" usage
DeclInfo :: struct {
	parent:                  ^DeclInfo, // NOTE(bill): only used for procedure literals at the moment
	scope:                   ^Scope,
	entity:                  ^Entity,
	decl_node:               ^Ast,
	type_expr:               ^Ast,
	init_expr:               ^Ast,
	attributes:              [dynamic]^Ast,
	proc_lit:                ^Ast, // Ast_ProcLit
	proc_:                   ^ProcDeclInfo, // set with `proc_lit`, see `init_decl_info_proc`
	is_using:                bool,
	foreign_require_results: bool,
	where_clauses_evaluated: bool,
	scope_index:             i32,
	comment:                 ^CommentGroup,
	docs:                    ^CommentGroup,
	deps_mutex:              RwMutex,
	deps:                    PtrSet(^Entity),
	type_info_deps_mutex:    RwMutex,
	type_info_deps:          TypeSet,
}

// ProcInfo stores the information needed for checking a procedure
ProcInfo :: struct {
	file:                       ^AstFile,
	token:                      Token,
	decl:                       ^DeclInfo,
	type:                       ^Type, // Type_Procedure
	body:                       ^Ast, // Ast_BlockStmt
	tags:                       u64,
	generated_from_polymorphic: bool,
	poly_def_node:              ^Ast,
	poly_parent:                ^ProcInfo, // the instantiation whose body this was instantiated or declared in, see `error_out_instantiations`
}

CheckedCall :: struct {
	caller: ^DeclInfo,
	callee: ^Entity,
}

CheckedAtomic :: struct {
	call:  ^Ast,
	decl:  ^DeclInfo,
	id:    i32, // BuiltinProcId, of an atomic or volatile intrinsic
	futex: u8, // ProcedureFutex, or of a call to a procedure with `@(futex=...)`
}

CheckedAddress :: struct {
	node:     ^Ast, // `&x`, or what is sliced or iterated by reference
	location: ^Entity, // see `check_atomic_location`
}

LinkNameUseKind :: enum u8 {
	LinkNameUse_ForeignProcedure,
	LinkNameUse_Procedure, // exported or with a link name
	LinkNameUse_Variable, // foreign or exported
}

LinkNameUse_ForeignProcedure :: LinkNameUseKind.LinkNameUse_ForeignProcedure
LinkNameUse_Procedure :: LinkNameUseKind.LinkNameUse_Procedure
LinkNameUse_Variable :: LinkNameUseKind.LinkNameUse_Variable

LinkNameUse :: struct {
	name:   string,
	entity: ^Entity,
	decl:   ^DeclInfo,
	kind:   LinkNameUseKind,
}

DEFAULT_SCOPE_CAPACITY :: 32

ScopeMapSlot :: struct {
	hash:  u32,
	_pad:  u32,
	value: ^Entity,
}

SCOPE_MAP_MIN_CAP :: 4

// NOTE(bill): Most scopes declare nothing; the table is only allocated on the first insert
ScopeMap :: struct {
	keys:  [^]InternedString,
	slots: [^]ScopeMapSlot,
	count: u32,
	cap:   u32,
}

// IMPORTANT NOTE: an iteration snapshots the table pointer and capacity when it is constructed,
// so that inserting into the map while iterating it cannot invalidate the iteration.
// `scope_map_insert` may grow the map - rehashing into a newly allocated table - at any time, and
// `begin`/`end` are both created before the loop body runs: without the snapshot, `end` would
// keep the capacity that `begin` saw while `operator++`/`operator*` read the reallocated table,
// walking past the end of it. An iteration therefore walks the table it began on: a slot written
// in place (an insert that does not rehash) is seen when the walk reaches it, while the entries
// written into a table that a rehash replaced are not.
ScopeMapIterator :: struct {
	map_:  ^ScopeMap,
	slots: [^]ScopeMapSlot,
	cap:   u32,
	index: u32,
}

ScopeFlag :: u32

ScopeFlag_Pkg :: 1 << 1
ScopeFlag_Builtin :: 1 << 2
ScopeFlag_Global :: 1 << 3
ScopeFlag_File :: 1 << 4
ScopeFlag_Init :: 1 << 5
ScopeFlag_Proc :: 1 << 6
ScopeFlag_Type :: 1 << 7

ScopeFlag_HasBeenImported :: 1 << 10 // This is only applicable to file scopes
ScopeFlag_ReadOnly :: 1 << 11 // file, package and universe scopes once every global is declared: read without locking

ScopeFlag_ContextDefined :: 1 << 16

Scope :: struct {
	node:         ^Ast,
	parent:       ^Scope,
	next:         ^Scope,
	head_child:   ^Scope,
	index:        i32, // within a procedure
	mutex:        RwMutex,
	elements:     ScopeMap,
	placeholders: ^MultiMap(u64, ^GlobalDeclSource), // multi-map; names a global 'when' or 'foreign' block may declare, until all are resolved
	decl_info:    ^DeclInfo,
	flags:        u32,
	using _:      struct #raw_union {
		pkg:              ^AstPackage,
		file:             ^AstFile,
		procedure_entity: ^Entity,
	},
}

EntityGraphNode :: struct {
	entity:    ^Entity, // Procedure, Variable, Constant
	pred:      []^EntityGraphNode,
	succ:      EntityGraphNodeSet,
	index:     int, // Index in array/queue
	dep_count: int,
}

ImportGraphNode :: struct {
	pkg:       ^AstPackage,
	scope:     ^Scope,
	pred:      ImportGraphNodeSet,
	succ:      ImportGraphNodeSet,
	index:     int, // Index in array/queue
	dep_count: int,
}

EntityVisiblityKind :: enum i32 {
	EntityVisiblity_Public,
	EntityVisiblity_PrivateToPackage,
	EntityVisiblity_PrivateToFile,
}

EntityVisiblity_Public :: EntityVisiblityKind.EntityVisiblity_Public
EntityVisiblity_PrivateToPackage ::
	EntityVisiblityKind.EntityVisiblity_PrivateToPackage
EntityVisiblity_PrivateToFile ::
	EntityVisiblityKind.EntityVisiblity_PrivateToFile

ForeignContext :: struct {
	curr_library:    ^Ast,
	default_cc:      ProcCallingConvention,
	link_prefix:     string,
	link_suffix:     string,
	visibility_kind: EntityVisiblityKind,
	require_results: bool,
}

AtomOpMapEntry :: struct {
	kind: u32,
	node: ^Ast,
}

UntypedExprInfo :: struct {
	expr: ^Ast,
	info: ^ExprInfo,
}

ObjcMsgKind :: enum u32 {
	ObjcMsg_normal,
	ObjcMsg_fpret,
	ObjcMsg_fp2ret,
	ObjcMsg_stret,
}

ObjcMsg_normal :: ObjcMsgKind.ObjcMsg_normal
ObjcMsg_fpret :: ObjcMsgKind.ObjcMsg_fpret
ObjcMsg_fp2ret :: ObjcMsgKind.ObjcMsg_fp2ret
ObjcMsg_stret :: ObjcMsgKind.ObjcMsg_stret

ObjcMsgData :: struct {
	kind:      ObjcMsgKind,
	proc_type: ^Type,
}

ObjcMethodData :: struct {
	ac:          AttributeContext,
	proc_entity: ^Entity,
}

LoadFileTier :: enum i32 {
	LoadFileTier_Invalid,
	LoadFileTier_Exists,
	LoadFileTier_Contents,
}

LoadFileTier_Invalid :: LoadFileTier.LoadFileTier_Invalid
LoadFileTier_Exists :: LoadFileTier.LoadFileTier_Exists
LoadFileTier_Contents :: LoadFileTier.LoadFileTier_Contents

LoadFileCache :: struct {
	tier:       LoadFileTier,
	exists:     bool,
	mutex:      BlockingMutex, // for everything below
	path:       string,
	origin:     u64,
	relative:   string,
	file_error: gbFileError,
	is_dir:     bool,
	outside:    bool,
	data:       string,
	hashes:     StringMap(u64),
}

LoadDirectoryFile :: struct {
	file_name: string,
	data:      string,
}

LoadDirectoryCache :: struct {
	loaded:     bool,
	mutex:      BlockingMutex, // for everything below
	path:       string,
	origin:     u64,
	relative:   string,
	file_error: gbFileError,
	files:      [dynamic]^LoadFileCache,
}

PolyProcLookupOperand :: struct {
	type:       ^Type,
	value:      ExactValue, // only for a `$` parameter
	proc_group: ^Entity,
	builtin_id: BuiltinProcId,
	mode:       AddressingMode,
	has_expr:   bool,
}

PolyProcLookup :: struct {
	hash:           u64,
	dst:            ^Type,
	operands:       []PolyProcLookupOperand,
	result:         ^Entity, // nullptr if it failed as a procedure group candidate
	deps:           []^Entity,
	type_info_deps: []^Type,
}

GenProcsData :: struct {
	procs:   [dynamic]^Entity,
	hashes:  [dynamic]u64, // `proc_type_identity_hash` of each of `procs`
	lookups: [dynamic]PolyProcLookup,
	mutex:   RwMutex,
}

PolyProcDepCapture :: struct {
	parent:         ^PolyProcDepCapture,
	decl:           ^DeclInfo,
	deps:           [dynamic]^Entity,
	type_info_deps: [dynamic]^Type,
	unreplayable:   bool, // the check did more to `decl` than add dependencies
}

GenTypesData :: struct {
	types: [dynamic]^Entity,
	mutex: RecursiveMutex,
}

Defineable :: struct {
	name:              string,
	default_value:     ExactValue,
	pos:               TokenPos,
	docs:              ^CommentGroup,

	// These strings are only computed from previous fields when defineables are being shown or exported.
	default_value_str: string,
	pos_str:           string,
}

RaddbgTypeView :: struct {
	type: ^Type,
	view: string,
}

SemanticIdent :: struct {
	entity:     ^Entity,
	file_id:    i32,
	offset:     i32,
	definition: bool,
}

SemanticWhen :: struct {
	ws:    ^AstWhenStmt,
	taken: bool,
}

SemanticAttributes :: struct {
	entity:     ^Entity,
	attributes: ^[dynamic]^Ast,
}

// CheckerInfo stores all the symbol information for a type-checked program
CheckerInfo :: struct {
	checker:                                      ^Checker,
	files:                                        StringMap(^AstFile), // Key (full path)
	packages:                                     StringMap(^AstPackage), // Key (full path)
	variable_init_order:                          [dynamic]^DeclInfo,
	builtin_package:                              ^AstPackage,
	runtime_package:                              ^AstPackage,
	init_package:                                 ^AstPackage,
	init_scope:                                   ^Scope,
	entry_point:                                  ^Entity,
	minimum_dependency_type_info_mutex:           RwMutex,
	min_dep_type_info_index_map:                  PtrMap(
		u64,
		int,
	), /*type info hash*/ /*min dep index*/
	min_dep_type_info_queue:                      PerThreadArray(TypeInfoPair), // hashed and deduplicated after the minimum dependency set
	type_info_types_hash_map:                     [dynamic]TypeInfoPair, // 2 * type_info_types.count
	testing_procedures:                           [dynamic]^Entity,
	init_procedures:                              [dynamic]^Entity,
	fini_procedures:                              [dynamic]^Entity,
	definitions:                                  [dynamic]^Entity,
	entities:                                     [dynamic]^Entity,
	required_foreign_imports_through_force:       [dynamic]^Entity,
	defineables_mutex:                            BlockingMutex,
	defineables:                                  [dynamic]Defineable,

	// Below are accessed within procedures
	global_untyped_mutex:                         RwMutex,
	global_untyped:                               UntypedExprInfoMap, // NOTE(bill): This needs to be a map and not on the Ast
	// as it needs to be iterated across afterwards
	builtin_mutex:                                BlockingMutex,
	lazy_mutex:                                   RecursiveMutex, // for adding checked lazy entities to `entities`

	// BlockingMutex type_info_mutex; // NOT recursive
	// Array<TypeInfoPair> type_info_types;
	// PtrMap<Type *, isize> type_info_map;
	// TypeSet type_info_set;
	foreign_mutex:                                BlockingMutex, // NOT recursive
	link_names:                                   [dynamic]LinkNameUse, // checked for clashes once everything is checked, see `check_link_name_uses`
	entry_point_mutex:                            BlockingMutex,
	definition_queue:                             PerThreadArray(^Entity),
	entity_queue:                                 PerThreadArray(^Entity),

	// `-export-semantics` related stuff
	semantic_ident_queue:                         PerThreadArray(SemanticIdent),
	semantic_when_queue:                          PerThreadArray(SemanticWhen),
	semantic_attributes_queue:                    PerThreadArray(
		SemanticAttributes,
	),
	entities_by_file:                             bool, // until gathered, see `check_add_entities_from_files`
	entities_without_file:                        u64, // for their `order_in_src`
	required_global_variable_queue:               MPSCQueue(^Entity),
	required_foreign_imports_through_force_queue: MPSCQueue(^Entity),
	foreign_imports_to_check_fullpaths:           MPSCQueue(^Entity),
	foreign_decls_to_check:                       MPSCQueue(^Entity),
	raddbg_type_views_queue:                      MPSCQueue(RaddbgTypeView),
	raddbg_type_views:                            [dynamic]RaddbgTypeView,
	intrinsics_entry_point_usage:                 MPSCQueue(^Ast),
	objc_objc_msgSend_mutex:                      BlockingMutex,
	objc_msgSend_types:                           PtrMap(^Ast, ObjcMsgData),
	objc_class_name_mutex:                        BlockingMutex,
	obcj_class_name_set:                          StringSet,
	objc_class_implementations:                   MPSCQueue(^Entity),
	objc_method_mutex:                            BlockingMutex,
	objc_method_implementations:                  PtrMap(
		^Type,
		[dynamic]ObjcMethodData,
	),
	load_file_mutex:                              BlockingMutex,
	load_file_cache:                              StringMap(^LoadFileCache),
	all_procedures_queue:                         MPSCQueue(^ProcInfo),
	all_procedures:                               [dynamic]^ProcInfo,
	checked_bodies_queue:                         PerThreadArray(^ProcInfo), // for `check_escapes`
	checked_calls_queue:                          PerThreadArray(CheckedCall), // for `check_escapes`
	checked_atomics_queue:                        PerThreadArray(CheckedAtomic), // for `check_atomics`
	checked_addresses_queue:                      PerThreadArray(
		CheckedAddress,
	), // for `check_atomics`, what has its address taken, by `&` or otherwise
	instrumentation_mutex:                        BlockingMutex,
	instrumentation_enter_entity:                 ^Entity,
	instrumentation_exit_entity:                  ^Entity,
	load_directory_mutex:                         BlockingMutex,
	load_directory_cache:                         StringMap(^LoadDirectoryCache),
	load_directory_map:                           PtrMap(
		^Ast,
		^LoadDirectoryCache,
	), // Key: Ast_CallExpr *
}

CheckerContext :: struct {
	// Order matters here
	mutex:                             BlockingMutex,
	checker:                           ^Checker,
	info:                              ^CheckerInfo,
	pkg:                               ^AstPackage,
	file:                              ^AstFile,
	scope:                             ^Scope,
	decl:                              ^DeclInfo,

	// Order doesn't matter after this
	state_flags:                       u32,
	in_defer:                          bool,
	type_hint:                         ^Type,
	type_hint_expr:                    ^Ast,
	proc_name:                         string,
	curr_proc_decl:                    ^DeclInfo,
	curr_proc_sig:                     ^Type,
	curr_proc_calling_convention:      ProcCallingConvention,
	in_proc_sig:                       bool,
	foreign_context:                   ForeignContext,
	asm_templates_to_check:            ^[dynamic]^Entity, // of the procedure body being checked, see `check_asm_template_body_later`
	type_path:                         ^CheckerTypePath,
	type_level:                        int,
	untyped:                           ^UntypedExprInfoMap,
	inline_for_depth:                  i64,
	stmt_flags:                        u32,
	in_enum_type:                      bool,
	in_proc_group:                     bool,
	in_proc_group_decl:                bool,
	in_procedure_of:                   bool,
	allow_polymorphic_types:           bool,
	disallow_polymorphic_return_types: bool, // NOTE(zen3ger): no poly type decl in return types
	no_polymorphic_errors:             bool,
	hide_polymorphic_errors:           bool,
	in_polymorphic_specialization:     bool,
	allow_arrow_right_selector_expr:   bool,
	allow_c_vararg_param:              bool,
	allow_in_progress_type_operand:    bool, // a bare type name may still be being checked (polymorphic record arguments)
	bit_field_bit_size:                u8,
	polymorphic_scope:                 ^Scope,
	trial_entities:                    ^[dynamic]^Entity, // global declarations are collected here only, for a global 'when' trial
	assignment_lhs_hint:               ^Ast,
	asm_template_hint:                 ^Ast,
	call_proc_hint:                    ^Ast, // the callee of the call being checked
	poly_dep_capture:                  ^PolyProcDepCapture,
}

Checker :: struct {
	parser:                                    ^Parser,
	info:                                      CheckerInfo,
	builtin_ctx:                               CheckerContext,
	procs_with_deferred_to_check:              MPSCQueue(^Entity),
	procs_with_objc_context_provider_to_check: MPSCQueue(^Entity),
	procs_to_check_mutex:                      BlockingMutex,
	procs_to_check:                            [dynamic]^ProcInfo,
	asm_templates_to_check_mutex:              BlockingMutex,
	asm_templates_to_check:                    [dynamic]^Entity, // those not within a procedure body, see `check_asm_template_body_later`
	global_untyped_queue:                      PerThreadArray(UntypedExprInfo),
	soa_types_to_complete:                     MPSCQueue(^Type),
}

// Per-thread state of checking the global entities, see `check_global_group`
GlobalGroupContext :: struct {
	group:       ^GlobalGroup,
	entity:      ^Entity,
	soa_types:   ^[dynamic]^Type,
	child_ticks: u64, // see `global_entity_timing_begin`
}

GlobalWhenTrialEntityScope :: struct {
	trial:      ^GlobalWhenTrial,
	mute_depth: i32,
}

// -internal-global-entity-graph
GlobalEntityTimingFrame :: struct {
	start:             u64,
	saved_child_ticks: u64,
	active:            bool,
}

DeclAttributeProc :: proc(
	c: ^CheckerContext,
	elem: ^Ast,
	name: string,
	value: ^Ast,
	ac: ^AttributeContext,
) -> bool

EntityGraphNodeSet :: PtrSet(^EntityGraphNode)
ImportGraphNodeSet :: PtrSet(^ImportGraphNode)
CheckerTypePath :: [dynamic]^Entity
CheckerPolyPath :: [dynamic]^Type
UntypedExprInfoMap :: PtrMap(^Ast, ^ExprInfo)
MAX_INLINE_FOR_DEPTH :: 1024
