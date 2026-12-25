package host

import "base:runtime"

// Opaque, canonical identities assigned by the integration layer.
// 0 is reserved as invalid / none.
Package_ID :: distinct u64
Origin_ID :: distinct u64

Source_Error :: enum u8 {
	None,
	Not_Found,
	Not_Package,
	Permission,
	Sandbox_Denied,
	Invalid,
	Unknown,
}

Source_File :: struct {
	origin:       Origin_ID,
	name:         string,
	display_name: string,
	bytes:        []u8,
}

Asset_File :: struct {
	name:  string,
	bytes: []u8,
}

Package_File_Sink :: #type proc(user_data: rawptr, file: Source_File) -> bool
Asset_File_Sink :: #type proc(user_data: rawptr, asset: Asset_File) -> bool

Source_Provider :: struct {
	user_data: rawptr,
	resolve_package: proc(
		user_data: rawptr,
		importer: Package_ID,
		import_spec: string,
		allocator: runtime.Allocator,
	) -> (id: Package_ID, display_dir: string, err: Source_Error),
	stream_package: proc(
		user_data: rawptr,
		pkg: Package_ID,
		allocator: runtime.Allocator,
		sink: Package_File_Sink,
		sink_data: rawptr,
	) -> Source_Error,
	load_asset: proc(
		user_data: rawptr,
		origin: Origin_ID,
		relative_name: string,
		allocator: runtime.Allocator,
	) -> (bytes: []u8, err: Source_Error),
	stream_asset_dir: proc(
		user_data: rawptr,
		origin: Origin_ID,
		relative_name: string,
		allocator: runtime.Allocator,
		sink: Asset_File_Sink,
		sink_data: rawptr,
	) -> Source_Error,
}

source: Source_Provider

source_resolve_package :: proc(importer: Package_ID, import_spec: string, allocator: runtime.Allocator) -> (Package_ID, string, Source_Error) {
	if source.resolve_package == nil do return 0, "", .Not_Found
	return source.resolve_package(source.user_data, importer, import_spec, allocator)
}

source_stream_package :: proc(pkg: Package_ID, allocator: runtime.Allocator, sink: Package_File_Sink, sink_data: rawptr) -> Source_Error {
	if source.stream_package == nil do return .Not_Found
	return source.stream_package(source.user_data, pkg, allocator, sink, sink_data)
}

source_load_asset :: proc(origin: Origin_ID, relative_name: string, allocator: runtime.Allocator) -> ([]u8, Source_Error) {
	if source.load_asset == nil do return nil, .Not_Found
	return source.load_asset(source.user_data, origin, relative_name, allocator)
}

source_stream_asset_dir :: proc(origin: Origin_ID, relative_name: string, allocator: runtime.Allocator, sink: Asset_File_Sink, sink_data: rawptr) -> Source_Error {
	if source.stream_asset_dir == nil do return .Not_Found
	return source.stream_asset_dir(source.user_data, origin, relative_name, allocator, sink, sink_data)
}
