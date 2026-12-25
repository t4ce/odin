package odinc2

import "base:runtime"
import "core:strings"
import "host"

// The CLI driver owns artifact naming and placement. Compiler core only emits
// typed byte streams through host.Artifact_Sink.
artifact_object_target: string
artifact_semantics_target: string

driver_emit_artifact :: proc(_: rawptr, kind: host.Artifact_Kind, bytes: []u8) -> bool {
	path := artifact_object_target
	if kind != .Object do path = artifact_semantics_target
	if path == "" do return false
	return driver_write_artifact(path, bytes)
}

run :: proc(args: []string) -> int {
	options, early_code, parsed := parse_compile_options(args)
	if !parsed do return early_code
	options.project_name = default_object_name(args)
	saved_context := context
	heap := runtime.heap_allocator()
	driver_begin_compile()
	driver_configure_integration()
	if !driver_apply_cli_options(&options) do return 1
	driver_configure_source(options.pkg, options.file)
	object_path, semantics_path := driver_artifact_paths(args, heap)
	artifact_object_target = object_path
	artifact_semantics_target = semantics_path
	defer {
		delete(object_path, heap)
		delete(semantics_path, heap)
		artifact_object_target = ""
		artifact_semantics_target = ""
	}
	host.artifacts = {nil, driver_emit_artifact}
	defer host.artifacts = {}
	status := compile(options)
	context = saved_context
	return status
}

@(private = "file")
flag_value :: proc(args: []string, name: string) -> (value: string, found: bool) {
	for arg, i in args {
		if strings.has_prefix(arg, name) {
			suffix := arg[len(name):]
			if len(suffix) > 0 && (suffix[0] == ':' || suffix[0] == '=') {
				return suffix[1:], true
			}
		}
		if arg == name && i + 1 < len(args) do return args[i + 1], true
	}
	return "", false
}

@(private = "file")
default_object_name :: proc(args: []string) -> string {
	if len(args) < 2 do return "output"
	entry := args[1]
	for arg in args[1:] {
		if !strings.has_prefix(arg, "-") {
			entry = arg
			break
		}
	}
	base := strings.trim_right(entry, "/")
	if i := strings.last_index_byte(base, '/'); i >= 0 do base = base[i + 1:]
	if strings.has_suffix(base, ".odin") do base = base[:len(base) - len(".odin")]
	if base == "" || base == "." || base == ".." do base = "output"
	return base
}

driver_artifact_paths :: proc(args: []string, allocator: runtime.Allocator) -> (object, semantics: string) {
	object_value, has_object := flag_value(args, "-out")
	if !has_object {
		base := default_object_name(args)
		object_value = strings.concatenate({base, ".o"}, allocator)
	} else {
		object_value = strings.clone(object_value, allocator)
		name := object_value
		if i := strings.last_index_byte(name, '/'); i >= 0 do name = name[i + 1:]
		if strings.index_byte(name, '.') < 0 {
			extended := strings.concatenate({object_value, ".o"}, allocator)
			delete(object_value, allocator)
			object_value = extended
		}
	}
	semantics_value, has_semantics := flag_value(args, "-export-semantics-file")
	if has_semantics do semantics = strings.clone(semantics_value, allocator)
	return object_value, semantics
}
