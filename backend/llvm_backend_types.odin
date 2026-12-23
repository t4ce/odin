package backend

import ck "../checker"
import "../vendored/odin-son/bac"
import "base:runtime"
import "core:sync"

lbAddrKind :: enum i32 {
	lbAddr_Default,
	lbAddr_Map,
	lbAddr_Context,
	lbAddr_SoaVariable,
	lbAddr_Swizzle,
	lbAddr_SwizzleLarge,
	lbAddr_SwizzleSoa,
	lbAddr_BitField,
}

lbAddr_Default :: lbAddrKind.lbAddr_Default
lbAddr_Map :: lbAddrKind.lbAddr_Map
lbAddr_Context :: lbAddrKind.lbAddr_Context
lbAddr_SoaVariable :: lbAddrKind.lbAddr_SoaVariable
lbAddr_Swizzle :: lbAddrKind.lbAddr_Swizzle
lbAddr_SwizzleLarge :: lbAddrKind.lbAddr_SwizzleLarge
lbAddr_SwizzleSoa :: lbAddrKind.lbAddr_SwizzleSoa
lbAddr_BitField :: lbAddrKind.lbAddr_BitField

lbAddrMetadata :: struct {
	kind:    lbAddrKind,
	using _: struct #raw_union {
		map_:          struct {
			key:    lbValue,
			type:   ^Type,
			result: ^Type,
		},
		ctx:           struct {
			sel: ck.Selection,
		},
		soa:           struct {
			index:      lbValue,
			index_expr: ^ck.Ast,
			column:     i32, // the first column of a `#soa_split` field's value, e.g. `s[i].pos`
			elem:       ^Type, // the type of that value, or nullptr for the whole element
		},
		index_set:     struct {
			index: lbValue,
			node:  ^ck.Ast,
		},
		swizzle:       struct {
			type:    ^Type,
			count:   u8, // 2, 3, or 4 components
			indices: [4]u8,
		},
		swizzle_large: struct {
			type:    ^Type,
			indices: []i32,
		},
		swizzle_soa:   struct {
			index:      lbValue,
			index_expr: ^ck.Ast,
			type:       ^Type,
			indices:    []i32, // soa element array is max len 4, but swizzle may repeat components
		},
		bitfield:      struct {
			type:       ^Type,
			bit_offset: i64,
			bit_size:   i64,
		},
	},
}

// Node IDs belong to a procedure. Module-wide references instead name the
// ELF table entry from which each procedure can materialize its own address.
lbSymbol :: struct {
	kind:         Elf_Data_Reloc_Kind,
	id:           u32,
	type:         ^Type, // Pointee type for data, procedure type for text.
	// Data only; mirrors Elf_Data.thread_local so lowering needs no lock.
	thread_local: bool,
}

lbTypeInfoMembers :: struct {
	types:                   lbSymbol,
	names:                   lbSymbol,
	offsets:                 lbSymbol,
	field_flags:             lbSymbol,
	tags:                    lbSymbol,
	types_index:             int,
	names_index:             int,
	offsets_index:           int,
	field_flags_index:       int,
	tags_index:              int,
	empty_field_flags_count: int,
	empty_tags_count:        int,
	enum_indices:            lbSymbol,
	enum_indices_count:      int,
}

lbModule :: struct {
	checker:                               ^ck.Checker,
	gen:                                   ^lbGenerator,
	info:                                  ^ck.CheckerInfo,
	module_name:                           string,
	allocator:                             runtime.Allocator,
	unsupported_diagnostics:               [dynamic]lbUnsupportedDiagnostic,
	unsupported_seen:                      map[lbUnsupportedDiagnostic]struct{},
	unsupported_mutex:                     sync.Mutex,

	// Upstream values_mutex protects the entity and name maps.
	values_mutex:                          sync.RW_Mutex,
	// Single-module parallel lowering also needs atomic symbol creation and ELF access.
	symbols_mutex:                         sync.Recursive_Mutex,
	generated_procedures_mutex:            sync.Mutex,
	prelude_done:                          bool,

	// This is Set if this module defines type info entries
	type_info_members:                     ^lbTypeInfoMembers,
	values:                                ck.PtrMap(^ck.Entity, lbSymbol),
	members:                               ck.StringMap(lbSymbol),
	procedures:                            ck.StringMap(^lbProcedure),
	const_strings:                         ck.StringMap(lbSymbol),
	// Use UTF-16 bytes as keys so distinct buffers with the same contents share a symbol.
	const_string16s:                       ck.StringMap(lbSymbol),
	function_type_map:                     ck.PtrMap(u64, ^lbFunctionType),
	gen_procs:                             ck.StringMap(^lbProcedure), // key is the canonicalized name
	procedures_to_generate:                [dynamic]^lbProcedure,
	global_procedures_to_create:           [dynamic]^ck.Entity,
	global_variables:                      [dynamic]^lbGlobalVariable,
	generated_procedures:                  [dynamic]^lbProcedure,
	map_cell_info_map:                     ck.PtrMap(u64, lbSymbol), // address of runtime.Map_Cell_Info
	soa_field_sizes_map:                   ck.PtrMap(u64, lbSymbol), // address of the table from intrinsics.type_soa_field_sizes
	map_info_map:                          ck.PtrMap(u64, lbSymbol), // address of runtime.Map_Info
	exact_value_compound_literal_addr_map: ck.PtrMap(^ck.Ast, lbSymbol), // Key: Ast_CompoundLit
	// Caller locations by what determines their name and image, and the
	// location globals by name; both are guarded by symbols_mutex.
	location_globals:                      map[lbLocationKey]lbSymbol,
	location_names:                        map[string][dynamic]u32,
	elf_procs:                             [dynamic]Elf_Proc,
	inline_procs:                          [dynamic]lbInlineProc,
	abi_opt_flags:                         bac.Opt_Flags,
	abi_regalloc_mode:                     bac.Regalloc_Mode,
	backend_pool:                          ^lbBackendPool,
	dev_only_lowered:                      int,
	elf_data:                              [dynamic]Elf_Data,
}

lbGenerator :: struct {
	unsupported_error:      bool,
	odin_swiftself:         bool,
	info:                   ^ck.CheckerInfo,
	default_module:         lbModule,
	startup_runtime:        ^lbProcedure,
	cleanup_runtime:        ^lbProcedure,
	global_init_procedures: [dynamic]^lbProcedure,
	foreign_libraries:      [dynamic]^ck.Entity,
	foreign_libraries_set:  ck.PtrSet(^ck.Entity),
	foreign_mutex:          sync.Mutex,
}

lbBlockMetadata :: struct {
	scope:       ^ck.Scope,
	scope_index: int,
}

lbBranchBlocks :: struct {
	label:     ^ck.Ast,
	break_:    ^lbBlock,
	continue_: ^lbBlock,
}

lbContextData :: struct {
	ctx:         lbAddr,
	scope_index: int,
	uses:        int,
}

lbDeferExitKind :: enum i32 {
	lbDeferExit_Default,
	lbDeferExit_Return,
	lbDeferExit_Branch,
}

lbDeferExit_Default :: lbDeferExitKind.lbDeferExit_Default
lbDeferExit_Return :: lbDeferExitKind.lbDeferExit_Return
lbDeferExit_Branch :: lbDeferExitKind.lbDeferExit_Branch

lbDeferKind :: enum i32 {
	lbDefer_Node,
	lbDefer_Proc,
}

lbDefer_Node :: lbDeferKind.lbDefer_Node
lbDefer_Proc :: lbDeferKind.lbDefer_Proc

lbDefer :: struct {
	kind:                lbDeferKind,
	scope_index:         int,
	context_stack_count: int,
	block:               ^lbBlock,
	pos:                 ck.TokenPos,
	using _:             struct #raw_union {
		stmt:  ^ck.Ast,
		proc_: struct {
			deferred:       lbValue,
			result_as_args: [dynamic]lbValue,
		},
	},
}

lbMultiAssignCopySlot :: struct {
	type:   ^Type,
	ptr:    lbAddr,
	in_use: bool,
}

lbTargetList :: struct {
	prev:         ^lbTargetList,
	is_block:     bool,
	break_:       ^lbBlock,
	continue_:    ^lbBlock,
	fallthrough_: ^lbBlock,
}

lbTupleFix :: struct {
	values: []lbValue,
}

lbVariadicReuseSlices :: struct {
	slice_type: ^Type,
	slice_addr: lbAddr,
}

lbGlobalVariable :: struct {
	var:            lbSymbol,
	decl:           ^ck.DeclInfo,
	is_initialized: bool,
}

lbProcedureMetadata :: struct {
	call_count:                       i32,
	call_stack:                       [dynamic]i32,
	state_flags:                      u16,
	parent:                           ^lbProcedure,
	children:                         [dynamic]^lbProcedure,
	entity:                           ^ck.Entity,
	module:                           ^lbModule,
	name:                             string,
	type:                             ^Type,
	type_expr:                        ^ck.Ast,
	body:                             ^ck.Ast,
	tags:                             u64,
	is_foreign:                       bool,
	is_export:                        bool,
	is_entry_point:                   bool,
	is_startup:                       bool,
	abi_function_type:                ^lbFunctionType,
	value:                            lbSymbol,
	is_done:                          bool,
	worklist_queued:                  bool, // Protected by symbols_mutex during discovery.
	return_ptr:                       lbAddr,
	sret_rvo_entity:                  ^ck.Entity, // Local aliases of `return_ptr`
	defer_stmts:                      [dynamic]lbDefer,
	blocks:                           [dynamic]^lbBlock,
	branch_blocks:                    [dynamic]lbBranchBlocks,
	curr_scope:                       ^ck.Scope,
	scope_index:                      i32,
	target_list:                      ^lbTargetList,
	values:                           ck.PtrMap(^ck.Entity, lbValue),
	soa_values:                       ck.PtrMap(^ck.Entity, lbAddr),
	direct_parameters:                ck.PtrMap(^ck.Entity, lbValue),
	in_multi_assignment:              bool,
	multi_assign_copy_slots:          [dynamic]lbMultiAssignCopySlot,
	raw_input_parameters:             [dynamic]lbValue,
	global_generated_index:           u32,
	uses_branch_location:             bool,
	branch_location_pos:              ck.TokenPos,
	curr_token_pos:                   ck.TokenPos,
	variadic_reuses:                  [dynamic]lbVariadicReuseSlices,
	variadic_reuse_base_array_ptr:    lbAddr,
	temp_callee_return_struct_memory: lbAddr,
	curr_stmt:                        ^ck.Ast,
	curr_expr:                        ^ck.Ast,
	scope_stack:                      [dynamic]^ck.Scope,
	context_stack:                    [dynamic]lbContextData,
	selector_values:                  ck.PtrMap(^ck.Ast, lbValue),
	selector_addr:                    ck.PtrMap(^ck.Ast, lbAddr),
	tuple_fix_map:                    ck.PtrMap(bac.Node_ID, lbTupleFix),
	range_snapshot_bases:             ck.PtrMap(^ck.Ast, lbAddr), // the copies of bases the body of a loop over a snapshot writes through
	generate_body:                    proc(m: ^lbModule, p: ^lbProcedure),
	global_variables:                 [dynamic]^lbGlobalVariable,
	internal_gen_type:                ^Type, // map_set, map_get, etc.
}

ABI_PKG_NAME_SEPARATOR :: "."

lbConstContext :: struct {
	allow_local:  bool,
	is_rodata:    bool,
	link_section: string,
}

LB_CONST_CONTEXT_DEFAULT :: lbConstContext {
	allow_local = true,
}
LB_CONST_CONTEXT_DEFAULT_ALLOW_LOCAL :: lbConstContext {
	allow_local = true,
}
LB_CONST_CONTEXT_DEFAULT_NO_LOCAL :: lbConstContext{}

LB_STARTUP_RUNTIME_PROC_NAME :: "__$startup_runtime"
LB_CLEANUP_RUNTIME_PROC_NAME :: "__$cleanup_runtime"
LB_TYPE_INFO_DATA_NAME :: "__$type_info_data"
LB_TYPE_INFO_TYPES_NAME :: "__$type_info_types_data"
LB_TYPE_INFO_NAMES_NAME :: "__$type_info_names_data"
LB_TYPE_INFO_OFFSETS_NAME :: "__$type_info_offsets_data"
LB_TYPE_INFO_FIELD_FLAGS_NAME :: "__$type_info_field_flags_data"
LB_TYPE_INFO_TAGS_NAME :: "__$type_info_tags_data"
LB_TYPE_INFO_ENUM_INDICES_NAME :: "__$type_info_enum_indices"
