#+build freestanding
package odinc2

import "base:runtime"
import "core:mem"
import "core:strings"
import "host"
import "platform"

PERMANENT_ARENA_MIB :: #config(TRUEOS_COMPILER_PERMANENT_MIB, 1024)
TEMPORARY_ARENA_MIB :: #config(TRUEOS_COMPILER_TEMPORARY_MIB, 1024)
SCRATCH_ARENA_MIB   :: #config(TRUEOS_COMPILER_SCRATCH_MIB, 256)

@(export, link_name="trueos_main")
trueos_main :: proc "c" (argc: uintptr, argv: [^]cstring) -> i32 {
	context = runtime.default_context()
	context.allocator = runtime.heap_allocator()
	context.temp_allocator = context.allocator
	runtime._startup_runtime()
	host.api = &the_api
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
	is_terminal   = api_is_terminal,
	exit          = api_exit,
	getenv        = api_getenv,
	cpu_count     = api_cpu_count,
	time_now      = api_time_now,
	tick_now      = api_tick_now,
	thread_start  = api_thread_start,
	thread_join   = api_thread_join,
	cwd           = api_cwd,
	realpath      = api_realpath,
	stat          = api_stat,
	read_file     = api_read_file,
	dir_read      = api_dir_read,
	write_file    = api_write_file,
}

api_reserve :: proc(a: ^host.Api, requested: uint) -> ([]u8, runtime.Allocator_Error) {
	cap: uint
	switch {
	case requested >= uint(64<<30): cap = PERMANENT_ARENA_MIB * 1024 * 1024
	case requested >= uint(16<<30): cap = TEMPORARY_ARENA_MIB * 1024 * 1024
	case:                             cap = SCRATCH_ARENA_MIB * 1024 * 1024
	}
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

api_is_terminal :: proc(a: ^host.Api, stream: host.Stream) -> bool { return false }

api_exit :: proc(a: ^host.Api, code: int) -> ! {
	platform.shutdown("odinc2 terminated")
	for {}
}

api_getenv :: proc(a: ^host.Api, name: string, allocator: runtime.Allocator) -> (string, bool) {
	value, ok := platform.getenv(name, allocator)
	if ok do return value, true
	// Embedded SDK assets materialize beneath the Blueprint's launch scope.
	if name == "ODIN_ROOT" do return platform.current_dir(allocator)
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
api_cwd :: proc(a: ^host.Api, allocator: runtime.Allocator) -> (string, bool) { return platform.current_dir(allocator) }

file_error :: proc(err: platform.Error) -> host.File_Error {
	#partial switch err {
	case .None:      return .None
	case .Not_Found: return .Not_Exists
	case .Permission: return .Permission
	case .Bad_UTF8, .Bad_Param: return .Invalid
	}
	return .Unknown
}

api_realpath :: proc(a: ^host.Api, path: string, allocator: runtime.Allocator) -> (string, bool) {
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

api_stat :: proc(a: ^host.Api, path: string) -> (host.Stat, host.File_Error) {
	meta, err := platform.metadata(path, runtime.heap_allocator())
	if err != .None do return {}, file_error(err)
	return {
		size = i64(meta.size),
		is_dir = meta.kind == .Directory,
		identity = {domain = u64(meta.root_id), record = meta.file_id},
		has_identity = true,
	}, .None
}

api_read_file :: proc(a: ^host.Api, path: string, allocator: runtime.Allocator) -> ([]u8, host.File_Error) {
	data, err := platform.read_file(path, allocator)
	return data, file_error(err)
}

api_dir_read :: proc(a: ^host.Api, path: string, allocator: runtime.Allocator) -> ([]host.Dir_Entry, host.File_Error) {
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

api_write_file :: proc(a: ^host.Api, path: string, data: []u8) -> host.File_Error {
	return file_error(platform.write_file_atomic(path, data, runtime.heap_allocator()))
}
