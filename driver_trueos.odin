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

@(private = "file")
Input_Identity :: struct {
	identity: host.File_Identity,
	path: string,
}

@(private = "file")
input_identities: [dynamic]Input_Identity

driver_begin_compile :: proc() {
	for entry in input_identities do delete(entry.path, runtime.heap_allocator())
	clear(&input_identities)
}

@(private = "file")
remember_input_identity :: proc(path: string, identity: host.File_Identity) {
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
	style, _ := lookup("ODIN_ERROR_POS_STYLE", heap)
	ndk, _ := lookup("ODIN_ANDROID_NDK", heap)
	toolchain, _ := lookup("ODIN_ANDROID_NDK_TOOLCHAIN", heap)
	sdk, _ := lookup("ODIN_ANDROID_SDK", heap)
	_, profile_frontend := lookup("ODINC2_FRONTEND_STATS", heap)
	_, profile_backend := lookup("ODINC2_BACKEND_STATS", heap)
	_, trace_backend := lookup("ODINC2_BACKEND_TIMELINE", heap)
	_, profile_inline := lookup("ODINC2_INLINE_STATS", heap)
	collections := make([dynamic]host.Library_Collection, 0, 4, heap)
	for name in ([?]string{"base", "core", "vendor", "shared"}) {
		path := strings.concatenate({root, "/", name}, heap)
		_, metadata_err := platform.metadata(path, heap)
		if metadata_err == .None {
			append(&collections, host.Library_Collection{name, path})
		}
	}
	host.integration = {
		odin_root = root,
		error_pos_style = style,
		android_ndk = ndk,
		android_ndk_toolchain = toolchain,
		android_sdk = sdk,
		profile_frontend = profile_frontend,
		profile_backend = profile_backend,
		trace_backend = trace_backend,
		profile_backend_inline = profile_inline,
		library_collections = collections,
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
	user_data = nil,
	cwd       = api_cwd,
	realpath  = api_realpath,
	stat      = api_stat,
	read_file = api_read_file,
	dir_read  = api_dir_read,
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

file_error :: proc(err: platform.Error) -> host.File_Error {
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

api_stat :: proc(_: rawptr, path: string) -> (host.Stat, host.File_Error) {
	meta, err := platform.metadata(path, runtime.heap_allocator())
	if err != .None do return {}, file_error(err)
	return {
		size = i64(meta.size),
		is_dir = meta.kind == .Directory,
		identity = {domain = u64(meta.root_id), record = meta.file_id},
		has_identity = true,
	}, .None
}

api_read_file :: proc(_: rawptr, path: string, allocator: runtime.Allocator) -> ([]u8, host.File_Error) {
	data, err := platform.read_file(path, allocator)
	if err == .None {
		if meta, meta_err := platform.metadata(path, runtime.heap_allocator()); meta_err == .None {
			remember_input_identity(path, {u64(meta.root_id), meta.file_id})
		}
	}
	return data, file_error(err)
}

api_dir_read :: proc(_: rawptr, path: string, allocator: runtime.Allocator) -> ([]host.Dir_Entry, host.File_Error) {
	entries, err := platform.list_dir(path, allocator, runtime.heap_allocator())
	if err != .None do return nil, file_error(err)
	result := make([]host.Dir_Entry, len(entries), allocator)
	for entry, i in entries {
		result[i] = {
			name = entry.name,
			is_dir = entry.kind == .Directory,
		}
	}
	return result, .None
}

