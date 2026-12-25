package host

import "base:runtime"

File_Error :: enum u8 {
	None,
	Not_Exists, // also a non-directory path component
	Not_Dir,
	Permission,
	Invalid,
	Unknown,
}

Stat :: struct {
	size:         i64,
	is_dir:       bool,
	identity:     File_Identity,
	has_identity: bool,
}

// Opaque content identity supplied by the integration. The compiler uses it
// only to detect duplicate inputs and accidental output overwrite.
File_Identity :: struct {
	domain: u64,
	record: u64,
}

Dir_Entry :: struct {
	name:   string,
	size:   i64,
	is_dir: bool,
}

// The source provider is the integration's byte transport. Locators are
// logical compiler names; only the provider knows whether they map to files,
// an archive, memory, or a remote service.
Source_Provider :: struct {
	user_data: rawptr,
	cwd:       proc(user_data: rawptr, allocator: runtime.Allocator) -> (path: string, ok: bool),
	realpath:  proc(user_data: rawptr, locator: string, allocator: runtime.Allocator) -> (resolved: string, ok: bool),
	stat:      proc(user_data: rawptr, locator: string) -> (Stat, File_Error),
	read_file: proc(user_data: rawptr, locator: string, allocator: runtime.Allocator) -> ([]u8, File_Error),
	dir_read:  proc(user_data: rawptr, locator: string, allocator: runtime.Allocator) -> ([]Dir_Entry, File_Error),
}

source: Source_Provider

source_cwd :: proc(allocator: runtime.Allocator) -> (string, bool) {
	if source.cwd == nil do return "", false
	return source.cwd(source.user_data, allocator)
}

source_realpath :: proc(locator: string, allocator: runtime.Allocator) -> (string, bool) {
	if source.realpath == nil do return "", false
	return source.realpath(source.user_data, locator, allocator)
}

source_stat :: proc(locator: string) -> (Stat, File_Error) {
	if source.stat == nil do return {}, .Not_Exists
	return source.stat(source.user_data, locator)
}

source_read_file :: proc(locator: string, allocator: runtime.Allocator) -> ([]u8, File_Error) {
	if source.read_file == nil do return nil, .Not_Exists
	return source.read_file(source.user_data, locator, allocator)
}

source_dir_read :: proc(locator: string, allocator: runtime.Allocator) -> ([]Dir_Entry, File_Error) {
	if source.dir_read == nil do return nil, .Not_Exists
	return source.dir_read(source.user_data, locator, allocator)
}
