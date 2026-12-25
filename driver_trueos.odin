#+build freestanding
package odinc2

import "base:runtime"
import "core:mem"
import "core:strings"
import "host"
import "platform"

// These arenas are eager allocations inside the 512 MiB Blueprint guest heap.
// The checker needs more than 64 MiB of temporary storage even for the small
// formatter package; exhausting it makes `make([dynamic] T, ...)` return an
// empty container and turns the next index into a misleading bounds trap.
PERMANENT_ARENA_MIB :: #config(TRUEOS_COMPILER_PERMANENT_MIB, 192)
TEMPORARY_ARENA_MIB :: #config(TRUEOS_COMPILER_TEMPORARY_MIB, 128)
SCRATCH_ARENA_MIB   :: #config(TRUEOS_COMPILER_SCRATCH_MIB, 16)

driver_write_artifact :: proc(path: string, data: []u8) -> bool {
	if target, target_err := platform.metadata(path, runtime.heap_allocator()); target_err == .None {
		for source in input_identities {
			if source.identity == {u64(target.root_id), target.file_id} {
				host.eprintf("Output path %s would overwrite the input %s.\n", path, source.path)
				return false
			}
		}
	}
	return platform.write_file_atomic(path, data, runtime.heap_allocator()) == .None
}

driver_path_exists :: proc(path: string) -> bool {
	_, err := api_stat(nil, path)
	return err == .None
}

driver_is_directory :: proc(path: string) -> bool {
	st, err := api_stat(nil, path)
	return err == .None && st.is_dir
}

@(private = "file")
Input_Identity :: struct {
	identity: Driver_File_Identity,
	path: string,
}

@(private = "file")
input_identities: [dynamic]Input_Identity

driver_begin_compile :: proc() {
	for entry in input_identities do delete(entry.path, runtime.heap_allocator())
	clear(&input_identities)
	for path in source_state.pkg_paths do delete(path, runtime.heap_allocator())
	clear(&source_state.pkg_paths)
	for path in source_state.origin_dirs do delete(path, runtime.heap_allocator())
	clear(&source_state.origin_dirs)
	for path in source_state.sandbox_roots do delete(path, runtime.heap_allocator())
	clear(&source_state.sandbox_roots)
	if source_state.entry_locator != "" do delete(source_state.entry_locator, runtime.heap_allocator())
	source_state.entry_locator = ""
	source_state.single_file = false
	if source_state.pkg_by_identity != nil do clear(&source_state.pkg_by_identity)
	for _, path in source_state.collections do delete(path, runtime.heap_allocator())
	if source_state.collections != nil do clear(&source_state.collections)
}

@(private = "file")
remember_input_identity :: proc(path: string, identity: Driver_File_Identity) {
	for entry in input_identities do if entry.identity == identity do return
	append(&input_identities, Input_Identity{identity, strings.clone(path, runtime.heap_allocator())})
}

driver_configure_integration :: proc() {
	heap := runtime.heap_allocator()
	lookup :: proc(name: string, heap: runtime.Allocator) -> (string, bool) {
		return platform.getenv(name, heap)
	}
	root, _ := lookup("ODIN_ROOT", heap)
	if root == "" {
		root, _ = find_trueos_sdk_root(heap)
	}
	source_state_set_root(root)
	style, _ := lookup("ODIN_ERROR_POS_STYLE", heap)
	ndk, _ := lookup("ODIN_ANDROID_NDK", heap)
	toolchain, _ := lookup("ODIN_ANDROID_NDK_TOOLCHAIN", heap)
	sdk, _ := lookup("ODIN_ANDROID_SDK", heap)
	_, profile_frontend := lookup("ODINC2_FRONTEND_STATS", heap)
	_, profile_backend := lookup("ODINC2_BACKEND_STATS", heap)
	_, trace_backend := lookup("ODINC2_BACKEND_TIMELINE", heap)
	_, profile_inline := lookup("ODINC2_INLINE_STATS", heap)
	host.integration = {
		error_pos_style = style,
		android_ndk = ndk,
		android_ndk_toolchain = toolchain,
		android_sdk = sdk,
		profile_frontend = profile_frontend,
		profile_backend = profile_backend,
		trace_backend = trace_backend,
		profile_backend_inline = profile_inline,
	}
}

@(export, link_name="trueos_main")
trueos_main :: proc "c" (argc: uintptr, argv: [^]cstring) -> i32 {
	context = runtime.default_context()
	context.allocator = runtime.heap_allocator()
	context.temp_allocator = context.allocator
	runtime._startup_runtime()
	host.api = &the_api
	host.source = the_source
	allocator := runtime.heap_allocator()
	argc_after_program := int(argc) - 1 if argc > 0 else 0
	if argc_after_program == 0 || (argc_after_program == 1 && string(argv[1]) == "--tui") {
		return i32(run_tui())
	}
	args := make([]string, argc_after_program, allocator)
	defer delete(args, allocator)
	for i in 0..<argc_after_program do args[i] = string(argv[i+1])
	return i32(run(args))
}

the_api := host.Api {
	allocator     = {runtime.heap_allocator_proc, nil},
	reserve       = api_reserve,
	commit        = api_commit,
	decommit      = api_decommit,
	release       = api_release,
	write         = api_write,
	cpu_count     = api_cpu_count,
	time_now      = api_time_now,
	tick_now      = api_tick_now,
	thread_start  = api_thread_start,
	thread_join   = api_thread_join,
}

the_source := host.Source_Provider {
	user_data = &source_state,
	resolve_package = source_resolve_package,
	stream_package = source_stream_package,
	load_asset = source_load_asset,
	stream_asset_dir = source_stream_asset_dir,
}

api_reserve :: proc(a: ^host.Api, requested: uint) -> ([]u8, runtime.Allocator_Error) {
	cap: uint
	switch {
	case requested >= uint(64<<30): cap = PERMANENT_ARENA_MIB * 1024 * 1024
	case requested >= uint(16<<30): cap = TEMPORARY_ARENA_MIB * 1024 * 1024
	case:                             cap = SCRATCH_ARENA_MIB * 1024 * 1024
	}
	cap = min(requested, cap)
	p := platform.sys_alloc(uintptr(cap), 4096)
	if p == nil do return nil, .Out_Of_Memory
	data := ([^]u8)(p)[:cap]
	mem.zero_slice(data)
	return data, nil
}

api_commit :: proc(a: ^host.Api, ptr: rawptr, size: uint) -> runtime.Allocator_Error { return nil }
api_decommit :: proc(a: ^host.Api, ptr: rawptr, size: uint) {}
api_release :: proc(a: ^host.Api, ptr: rawptr, size: uint) { platform.sys_free(ptr) }

api_write :: proc(a: ^host.Api, stream: host.Stream, data: []u8) {
	platform.write(1 if stream == .Stdout else 2, data)
}

find_trueos_sdk_root :: proc(allocator: runtime.Allocator) -> (string, bool) {
	root, ok := platform.current_dir(allocator)
	if !ok do return "", false
	entries, err := platform.list_dir(root, allocator, runtime.heap_allocator())
	if err != .None do return "", false
	for entry in entries {
		if entry.kind != .Directory do continue
		candidate := strings.concatenate({root, "/", entry.name}, allocator)
		_, base_err := platform.metadata(strings.concatenate({candidate, "/base"}, runtime.heap_allocator()), runtime.heap_allocator())
		_, core_err := platform.metadata(strings.concatenate({candidate, "/core"}, runtime.heap_allocator()), runtime.heap_allocator())
		if base_err == .None && core_err == .None {
			return candidate, true
		}
	}
	return "", false
}

api_cpu_count :: proc(a: ^host.Api) -> int { return 1 }
api_time_now :: proc(a: ^host.Api) -> i64 {
	n := platform.unix_nanos()
	return i64(n if n != 0 else platform.monotonic_nanos())
}
api_tick_now :: proc(a: ^host.Api) -> i64 { return i64(platform.monotonic_nanos()) }
api_thread_start :: proc(a: ^host.Api, entry: proc(data: rawptr), data: rawptr) -> (host.Thread, bool) { return 0, false }
api_thread_join :: proc(a: ^host.Api, t: host.Thread) {}
api_cwd :: proc(_: rawptr, allocator: runtime.Allocator) -> (string, bool) { return platform.current_dir(allocator) }

file_error :: proc(err: platform.Error) -> Driver_File_Error {
	#partial switch err {
	case .None:      return .None
	case .Not_Found: return .Not_Exists
	case .Permission: return .Permission
	case .Bad_UTF8, .Bad_Param: return .Invalid
	}
	return .Unknown
}

api_realpath :: proc(_: rawptr, path: string, allocator: runtime.Allocator) -> (string, bool) {
	_, err := platform.metadata(path, allocator)
	if err != .None do return "", false
	parts: [dynamic]string
	defer delete(parts)
	cursor := path
	for part in strings.split_iterator(&cursor, "/") {
		if part == "" || part == "." do continue
		if part == ".." {
			if len(parts) == 0 do return "", false
			resize(&parts, len(parts)-1)
		} else {
			append(&parts, part)
		}
	}
	rooted := strings.has_prefix(path, "/")
	if len(parts) == 0 do return "/" if rooted else ".", true
	result := strings.join(parts[:], "/", allocator)
	if rooted {
		rooted_result := strings.concatenate({"/", result}, allocator)
		delete(result, allocator)
		result = rooted_result
	}
	return result, true
}

api_stat :: proc(_: rawptr, path: string) -> (Driver_Stat, Driver_File_Error) {
	meta, err := platform.metadata(path, runtime.heap_allocator())
	if err != .None do return {}, file_error(err)
	return {
		size = i64(meta.size),
		is_dir = meta.kind == .Directory,
		identity = {domain = u64(meta.root_id), record = meta.file_id},
		has_identity = true,
	}, .None
}

api_read_file :: proc(_: rawptr, path: string, allocator: runtime.Allocator) -> ([]u8, Driver_File_Error) {
	data, err := platform.read_file(path, allocator)
	if err == .None {
		if meta, meta_err := platform.metadata(path, runtime.heap_allocator()); meta_err == .None {
			remember_input_identity(path, {u64(meta.root_id), meta.file_id})
		}
	}
	return data, file_error(err)
}

api_dir_read :: proc(_: rawptr, path: string, allocator: runtime.Allocator) -> ([]Driver_Dir_Entry, Driver_File_Error) {
	entries, err := platform.list_dir(path, allocator, runtime.heap_allocator())
	if err != .None do return nil, file_error(err)
	result := make([]Driver_Dir_Entry, len(entries), allocator)
	for entry, i in entries {
		result[i] = {
			name = entry.name,
			is_dir = entry.kind == .Directory,
		}
	}
	return result, .None
}


Source_FS_Key :: struct {
	domain, record: u64,
}

Driver_Source_State :: struct {
	collections:      map[string]string,
	sandbox_roots:    [dynamic]string,
	entry_locator:    string,
	single_file:      bool,
	pkg_by_identity:  map[Source_FS_Key]host.Package_ID,
	pkg_paths:        [dynamic]string,
	origin_dirs:      [dynamic]string,
}

source_state: Driver_Source_State

@(private = "file")
memory_entry_bytes: []u8

@(private = "file")
memory_entry_display: string

driver_set_memory_entry :: proc(bytes: []u8, display_name: string) {
	memory_entry_bytes = bytes
	memory_entry_display = display_name
}

@(private = "file")
source_path_dir :: proc(path: string) -> string {
	i := strings.last_index_byte(path, '/')
	if i < 0 do return "."
	if i == 0 do return "/"
	return path[:i]
}

@(private = "file")
source_path_under :: proc(path, root: string) -> bool {
	root := strings.trim_right(root, "/")
	if path == root do return true
	if !strings.has_prefix(path, root) do return false
	return len(path) == len(root) || path[len(root)] == '/'
}

@(private = "file")
source_allowed :: proc(path: string) -> bool {
	if len(source_state.sandbox_roots) == 0 do return true
	for root in source_state.sandbox_roots do if source_path_under(path, root) do return true
	return false
}

@(private = "file")
source_error_from_file :: proc(err: Driver_File_Error) -> host.Source_Error {
	#partial switch err {
	case .None: return .None
	case .Not_Exists, .Not_Dir: return .Not_Found
	case .Permission: return .Permission
	case .Invalid: return .Invalid
	}
	return .Unknown
}

@(private = "file")
source_canonical :: proc(path: string, allocator: runtime.Allocator) -> (string, host.Source_Error) {
	normalized, ok := api_realpath(nil, path, allocator)
	if !ok do return "", .Not_Found
	if !source_allowed(normalized) {
		delete(normalized, allocator)
		return "", .Sandbox_Denied
	}
	if _, err := platform.metadata(normalized, runtime.heap_allocator()); err != .None {
		delete(normalized, allocator)
		return "", source_error_from_file(file_error(err))
	}
	return normalized, .None
}

source_state_set_root :: proc(root: string) {
	heap := runtime.heap_allocator()
	if source_state.collections == nil do source_state.collections = make(map[string]string, heap)
	for name in ([?]string{"base", "core", "vendor", "shared"}) {
		path := strings.concatenate({root, "/", name}, heap)
		_, err := platform.metadata(path, heap)
		if err == .None {
			source_state.collections[name] = path
		} else {
			delete(path, heap)
		}
	}
}

driver_configure_source :: proc(entry_locator: string, single_file: bool) {
	source_state.entry_locator = strings.clone(entry_locator, runtime.heap_allocator())
	source_state.single_file = single_file || entry_locator == "@memory"
}

@(private = "file")
source_resolve_candidate :: proc(importer: host.Package_ID, spec: string) -> string {
	heap := runtime.heap_allocator()
	if importer == 0 do return strings.clone(source_state.entry_locator, heap)
	if colon := strings.index_byte(spec, ':'); colon > 0 {
		name := spec[:colon]
		rest := spec[colon+1:]
		if name == "core" && (strings.has_prefix(rest, "runtime") || strings.has_prefix(rest, "intrinsics") || strings.has_prefix(rest, "builtin")) {
			name = "base"
		}
		if base, ok := source_state.collections[name]; ok {
			return strings.concatenate({base, "/", rest}, heap)
		}
		return ""
	}
	base := source_state.pkg_paths[int(importer)-1]
	return strings.concatenate({base, "/", spec}, heap)
}

source_resolve_package :: proc(user_data: rawptr, importer: host.Package_ID, spec: string, allocator: runtime.Allocator) -> (host.Package_ID, string, host.Source_Error) {
	if importer == 0 && source_state.entry_locator == "@memory" {
		if len(source_state.pkg_paths) == 0 {
			append(&source_state.pkg_paths, strings.clone(memory_entry_display, runtime.heap_allocator()))
			append(&source_state.origin_dirs, "")
			return 1, strings.clone(memory_entry_display, allocator), .None
		}
	}
	tmp := source_resolve_candidate(importer, spec)
	if tmp == "" do return 0, "", .Not_Found
	defer delete(tmp, runtime.heap_allocator())
	canonical, err := source_canonical(tmp, runtime.heap_allocator())
	if err != .None do return 0, "", err
	defer delete(canonical, runtime.heap_allocator())
	meta, meta_err := platform.metadata(canonical, runtime.heap_allocator())
	if meta_err != .None do return 0, "", source_error_from_file(file_error(meta_err))
	is_file := importer == 0 && source_state.single_file
	if meta.kind != .Directory && !is_file do return 0, "", .Not_Package
	key := Source_FS_Key{u64(meta.root_id), meta.file_id}
	if id, ok := source_state.pkg_by_identity[key]; ok {
		return id, strings.clone(canonical, allocator), .None
	}
	id := host.Package_ID(len(source_state.pkg_paths) + 1)
	source_state.pkg_by_identity[key] = id
	append(&source_state.pkg_paths, strings.clone(canonical, runtime.heap_allocator()))
	return id, strings.clone(canonical, allocator), .None
}

@(private = "file")
source_last_basename :: proc(path: string) -> string {
	trimmed := strings.trim_right(path, "/")
	if i := strings.last_index_byte(trimmed, '/'); i >= 0 do return trimmed[i+1:]
	return trimmed
}

@(private = "file")
source_emit_file :: proc(path, name: string, allocator: runtime.Allocator, sink: host.Package_File_Sink, sink_data: rawptr) -> host.Source_Error {
	bytes, err := platform.read_file(path, allocator)
	if err != .None do return source_error_from_file(file_error(err))
	if meta, meta_err := platform.metadata(path, runtime.heap_allocator()); meta_err == .None {
		remember_input_identity(path, {u64(meta.root_id), meta.file_id})
	}
	origin := host.Origin_ID(len(source_state.origin_dirs) + 1)
	append(&source_state.origin_dirs, strings.clone(source_path_dir(path), runtime.heap_allocator()))
	file := host.Source_File{origin = origin, name = name, display_name = strings.clone(path, allocator), bytes = bytes}
	if !sink(sink_data, file) do return .Invalid
	return .None
}

source_stream_package :: proc(user_data: rawptr, pkg: host.Package_ID, allocator: runtime.Allocator, sink: host.Package_File_Sink, sink_data: rawptr) -> host.Source_Error {
	if pkg == 1 && source_state.entry_locator == "@memory" && len(memory_entry_bytes) > 0 {
		name := source_last_basename(memory_entry_display)
		file := host.Source_File{
			origin = 1,
			name = name,
			display_name = memory_entry_display,
			bytes = memory_entry_bytes,
		}
		if !sink(sink_data, file) do return .Invalid
		return .None
	}
	i := int(pkg) - 1
	if i < 0 || i >= len(source_state.pkg_paths) do return .Not_Found
	path := source_state.pkg_paths[i]
	meta, err := platform.metadata(path, runtime.heap_allocator())
	if err != .None do return source_error_from_file(file_error(err))
	if meta.kind != .Directory {
		name := source_last_basename(path)
		if !strings.has_suffix(name, ".odin") do return .Not_Package
		return source_emit_file(path, name, allocator, sink, sink_data)
	}
	entries, list_err := platform.list_dir(path, runtime.heap_allocator(), runtime.heap_allocator())
	if list_err != .None do return source_error_from_file(file_error(list_err))
	for entry in entries {
		if entry.kind != .File || !strings.has_suffix(entry.name, ".odin") do continue
		file_path := strings.concatenate({path, "/", entry.name}, runtime.heap_allocator())
		err := source_emit_file(file_path, entry.name, allocator, sink, sink_data)
		delete(file_path, runtime.heap_allocator())
		if err != .None do return err
	}
	return .None
}

@(private = "file")
source_asset_path :: proc(origin: host.Origin_ID, relative_name: string) -> (string, host.Source_Error) {
	i := int(origin) - 1
	if i < 0 || i >= len(source_state.origin_dirs) do return "", .Not_Found
	joined := strings.concatenate({source_state.origin_dirs[i], "/", relative_name}, runtime.heap_allocator())
	result, err := source_canonical(joined, runtime.heap_allocator())
	delete(joined, runtime.heap_allocator())
	return result, err
}

source_load_asset :: proc(user_data: rawptr, origin: host.Origin_ID, relative_name: string, allocator: runtime.Allocator) -> ([]u8, host.Source_Error) {
	path, err := source_asset_path(origin, relative_name)
	if err != .None do return nil, err
	defer delete(path, runtime.heap_allocator())
	bytes, read_err := platform.read_file(path, allocator)
	if read_err != .None do return nil, source_error_from_file(file_error(read_err))
	return bytes, .None
}

source_stream_asset_dir :: proc(user_data: rawptr, origin: host.Origin_ID, relative_name: string, allocator: runtime.Allocator, sink: host.Asset_File_Sink, sink_data: rawptr) -> host.Source_Error {
	path, err := source_asset_path(origin, relative_name)
	if err != .None do return err
	defer delete(path, runtime.heap_allocator())
	entries, list_err := platform.list_dir(path, runtime.heap_allocator(), runtime.heap_allocator())
	if list_err != .None do return source_error_from_file(file_error(list_err))
	for entry in entries {
		if entry.kind != .File do continue
		file_path := strings.concatenate({path, "/", entry.name}, runtime.heap_allocator())
		bytes, read_err := platform.read_file(file_path, allocator)
		delete(file_path, runtime.heap_allocator())
		if read_err != .None do return source_error_from_file(file_error(read_err))
		if !sink(sink_data, host.Asset_File{name = entry.name, bytes = bytes}) do return .Invalid
	}
	return .None
}
