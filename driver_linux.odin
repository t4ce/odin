#+build !freestanding
package odinc2

import "base:runtime"
import "core:mem/virtual"
import "core:os"
import "core:strings"
import "core:sync"
import "core:sys/linux"
import "core:sys/posix"
import "core:thread"
import "core:time"
import "host"

main :: proc() {
	host.api = &the_api
	host.source = the_source
	os.exit(run(os.args[1:]))
}

driver_write_artifact :: proc(path: string, data: []u8) -> bool {
	if target, target_err := api_stat(nil, path); target_err == .None && target.has_identity {
		for source in input_identities {
			if source.identity == target.identity {
				host.eprintf("Output path %s would overwrite the input %s.\n", path, source.path)
				return false
			}
		}
	}
	return api_write_file(nil, path, data) == .None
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
		value, found := os.lookup_env(name, heap)
		return value, found
	}
	root, _ := lookup("ODIN_ROOT", heap)
	style, _ := lookup("ODIN_ERROR_POS_STYLE", heap)
	ndk, _ := lookup("ODIN_ANDROID_NDK", heap)
	toolchain, _ := lookup("ODIN_ANDROID_NDK_TOOLCHAIN", heap)
	sdk, _ := lookup("ODIN_ANDROID_SDK", heap)
	_, no_color := lookup("NO_COLOR", heap)
	_, forced := lookup("FORCE_COLOR", heap)
	term, _ := lookup("TERM", heap)
	odin_terminal, _ := lookup("ODIN_TERMINAL", heap)
	_, profile_frontend := lookup("ODINC2_FRONTEND_STATS", heap)
	_, profile_backend := lookup("ODINC2_BACKEND_STATS", heap)
	_, trace_backend := lookup("ODINC2_BACKEND_TIMELINE", heap)
	_, profile_inline := lookup("ODINC2_INLINE_STATS", heap)
	if root == "" {
		root = strings.clone(ODIN_ROOT, heap)
	}
	source_state_set_root(root)
	host.integration = {
		error_pos_style = style,
		android_ndk = ndk,
		android_ndk_toolchain = toolchain,
		android_sdk = sdk,
		ansi_colors = !no_color && (forced || (term != "dumb" && os.is_tty(os.stderr)) || strings.equal_fold(odin_terminal, "ansi")),
		profile_frontend = profile_frontend,
		profile_backend = profile_backend,
		trace_backend = trace_backend,
		profile_backend_inline = profile_inline,
	}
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

api_reserve :: proc(a: ^host.Api, size: uint) -> ([]u8, runtime.Allocator_Error) {
	return virtual.reserve(size)
}

api_commit :: proc(a: ^host.Api, ptr: rawptr, size: uint) -> runtime.Allocator_Error {
	return virtual.commit(ptr, size)
}

api_decommit :: proc(a: ^host.Api, ptr: rawptr, size: uint) {
	virtual.decommit(ptr, size)
}

api_release :: proc(a: ^host.Api, ptr: rawptr, size: uint) {
	virtual.release(ptr, size)
}

@(private = "file")
write_mutex: sync.Mutex

api_write :: proc(a: ^host.Api, stream: host.Stream, data: []u8) {
	f := os.stderr if stream == .Stderr else os.stdout
	sync.mutex_guard(&write_mutex)
	os.write(f, data)
}

api_cpu_count :: proc(a: ^host.Api) -> int {
	return int(posix.sysconf(posix.SC(posix._SC_NPROCESSORS_ONLN)))
}

api_time_now :: proc(a: ^host.Api) -> i64 {
	return time.to_unix_nanoseconds(time.now())
}

api_tick_now :: proc(a: ^host.Api) -> i64 {
	return i64(time.tick_diff({}, time.tick_now()))
}

api_thread_start :: proc(
	a: ^host.Api,
	entry: proc(data: rawptr),
	data: rawptr,
) -> (
	host.Thread,
	bool,
) {
	// The handle is freed by thread.destroy, so it comes from the heap.
	context.allocator = runtime.heap_allocator()
	t := thread.create(proc(t: ^thread.Thread) {
		when ODIN_OS == .Linux {
			// NOTE: Don't permit any signal delivery to threads on Linux.
			mask: posix.sigset_t
			posix.sigfillset(&mask)
			status := posix.pthread_sigmask(.BLOCK, &mask, nil)
			assert(status == nil, "failed to block signals")
		}
		entry := (proc(data: rawptr))(t.user_args[0])
		entry(t.data)
	})
	if t == nil {
		return 0, false
	}
	t.data = data
	t.user_args[0] = rawptr(entry)
	thread.start(t)
	return host.Thread(uintptr(t)), true
}

api_thread_join :: proc(a: ^host.Api, t: host.Thread) {
	context.allocator = runtime.heap_allocator()
	thread.destroy((^thread.Thread)(uintptr(t)))
}

api_cwd :: proc(
	_: rawptr,
	allocator: runtime.Allocator,
) -> (
	path: string,
	ok: bool,
) {
	cwd, err := os.get_working_directory(allocator)
	return cwd, err == nil
}

api_realpath :: proc(
	_: rawptr,
	path: string,
	allocator: runtime.Allocator,
) -> (
	path_out: string,
	ok: bool,
) {
	c, c_ok := path_cstring(path)
	if !c_ok do return "", false
	defer delete(c, runtime.heap_allocator())
	p := posix.realpath(c, nil)
	if p == nil {
		return "", false
	}
	defer posix.free(p)
	return strings.clone(string(p), allocator), true
}

@(private = "file")
errno_to_file_error :: proc(e: linux.Errno) -> Driver_File_Error {
	#partial switch e {
	case .NONE:
		return .None
	case .ENOENT, .ENOTDIR:
		return .Not_Exists
	case .EACCES, .EPERM:
		return .Permission
	case .EINVAL, .ENAMETOOLONG, .ELOOP:
		return .Invalid
	}
	return .Unknown
}

@(private = "file")
path_cstring :: proc(path: string) -> (cstring, bool) {
	if strings.index_byte(path, 0) >= 0 {
		return nil, false
	}
	return strings.clone_to_cstring(path, runtime.heap_allocator()), true
}

api_stat :: proc(_: rawptr, path: string) -> (Driver_Stat, Driver_File_Error) {
	c, c_ok := path_cstring(path)
	if !c_ok do return {}, .Invalid
	defer delete(c, runtime.heap_allocator())
	st: linux.Stat
	if e := linux.stat(c, &st); e != .NONE {
		return {}, errno_to_file_error(e)
	}
	return {
		size = i64(st.size),
		is_dir = linux.S_ISDIR(st.mode),
		identity = {domain = u64(st.dev), record = u64(st.ino)},
		has_identity = true,
	}, .None
}

api_read_file :: proc(
	_: rawptr,
	path: string,
	allocator: runtime.Allocator,
) -> ([]u8, Driver_File_Error) {
	c, c_ok := path_cstring(path)
	if !c_ok do return nil, .Invalid
	defer delete(c, runtime.heap_allocator())
	fd, e := linux.open(c, {.NONBLOCK, .CLOEXEC})
	if e != .NONE {
		return nil, errno_to_file_error(e)
	}
	defer linux.close(fd)
	st: linux.Stat
	if linux.fstat(fd, &st) != .NONE ||
	   !linux.S_ISREG(st.mode) || st.size < 0 {
		return nil, .Invalid
	}
	remember_input_identity(path, {u64(st.dev), u64(st.ino)})
	data := make([]u8, int(st.size), allocator)
	read := 0
	for read < len(data) {
		got, err := linux.read(fd, data[read:])
		if err == .EINTR {
			continue
		}
		if err != .NONE {
			delete(data, allocator)
			return nil, errno_to_file_error(err)
		}
		if got == 0 {
			break
		}
		read += got
	}
	if read != len(data) {
		delete(data, allocator)
		return nil, .Invalid
	}
	return data, .None
}

api_dir_read :: proc(
	_: rawptr,
	path: string,
	allocator: runtime.Allocator,
) -> (
	[]Driver_Dir_Entry,
	Driver_File_Error,
) {
	c, c_ok := path_cstring(path)
	if !c_ok do return nil, .Invalid
	defer delete(c, runtime.heap_allocator())
	fd, e := linux.open(c, {.DIRECTORY, .CLOEXEC})
	if e != .NONE {
		return nil, .Not_Dir if e == .ENOTDIR else errno_to_file_error(e)
	}
	dir := posix.fdopendir(posix.FD(fd))
	if dir == nil {
		linux.close(fd)
		return nil, .Unknown
	}
	defer posix.closedir(dir)
	dfd := linux.Fd(posix.dirfd(dir))

	entries := make([dynamic]Driver_Dir_Entry, 0, 64, allocator)
	for {
		entry := posix.readdir(dir)
		if entry == nil {
			break
		}
		entry_name := cstring(&entry.d_name[0])
		name := string(entry_name)
		if name == "." || name == ".." {
			continue
		}
		st: linux.Stat
		if linux.fstatat(dfd, entry_name, &st, {.SYMLINK_NOFOLLOW}) != .NONE {
			continue
		}
		if linux.S_ISLNK(st.mode) {
			#partial switch linux.fstatat(dfd, entry_name, &st, {}) {
			case .NONE:
			case .ENOENT, .ENOTDIR, .ELOOP:
				continue // dangling
			case:
				st = {}
			}
		}
		append(
			&entries,
			Driver_Dir_Entry {
				name = strings.clone(name, allocator),
				size = i64(st.size),
				is_dir = linux.S_ISDIR(st.mode),
			},
		)
	}
	return entries[:], .None
}

api_write_file :: proc(a: ^host.Api, path: string, data: []u8) -> Driver_File_Error {
	heap := runtime.heap_allocator()
	dir := path[:strings.last_index_byte(path, '/') + 1]
	if dir == "" do dir = "."
	staging, dir_err := os.make_directory_temp(dir, ".odinc2-out-*", heap)
	if dir_err != nil {
		return os_error_to_file_error(dir_err)
	}
	defer delete(staging, heap)
	defer os.remove(staging)
	temp := strings.concatenate({staging, "/output"}, heap)
	defer delete(temp, heap)
	defer os.remove(temp)
	if err := os.write_entire_file(temp, data); err != nil {
		return os_error_to_file_error(err)
	}
	if err := os.rename(temp, path); err != nil {
		return os_error_to_file_error(err)
	}
	return .None
}

@(private = "file")
os_error_to_file_error :: proc(err: os.Error) -> Driver_File_Error {
	if errno, ok := os.is_platform_error(err); ok {
		return errno_to_file_error(linux.Errno(errno))
	}
	#partial switch e in err {
	case os.General_Error:
		#partial switch e {
		case .Not_Exist:
			return .Not_Exists
		case .Invalid_Path, .Invalid_File:
			return .Invalid
		}
	}
	return .Unknown
}

Source_FS_Key :: struct {
	dev, ino: u64,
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
source_path_clean :: proc(path: string) -> string {
	path := path
	parts: [dynamic]string
	explicit_root := strings.has_prefix(path, "/")
	for part in strings.split_iterator(&path, "/") {
		if part == "" || part == "." do continue
		if part == ".." {
			if len(parts) > 0 do pop(&parts)
			continue
		}
		append(&parts, part)
	}
	result := strings.join(parts[:], "/", runtime.heap_allocator())
	if explicit_root do result = strings.concatenate({"/", result}, runtime.heap_allocator())
	return result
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
	for root in source_state.sandbox_roots {
		if source_path_under(path, root) do return true
	}
	return false
}

@(private = "file")
source_canonical :: proc(path: string, allocator: runtime.Allocator) -> (string, host.Source_Error) {
	resolved, ok := api_realpath(nil, path, allocator)
	if !ok do return "", .Not_Found
	if !source_allowed(resolved) {
		delete(resolved, allocator)
		return "", .Sandbox_Denied
	}
	return resolved, .None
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

source_state_set_root :: proc(root: string) {
	heap := runtime.heap_allocator()
	if source_state.collections == nil do source_state.collections = make(map[string]string, heap)
	for name in ([?]string{"base", "core", "vendor", "shared"}) {
		path := strings.concatenate({root, "/", name}, heap)
		if _, err := api_stat(nil, path); err == .None {
			source_state.collections[name] = path
		} else {
			delete(path, heap)
		}
	}
}

driver_configure_source :: proc(entry_locator: string, single_file: bool) {
	source_state.entry_locator = strings.clone(entry_locator, runtime.heap_allocator())
	source_state.single_file = single_file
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
	tmp := source_resolve_candidate(importer, spec)
	if tmp == "" do return 0, "", .Not_Found
	defer delete(tmp, runtime.heap_allocator())
	canonical, err := source_canonical(tmp, runtime.heap_allocator())
	if err != .None do return 0, "", err
	defer delete(canonical, runtime.heap_allocator())
	st, stat_err := api_stat(nil, canonical)
	if stat_err != .None do return 0, "", source_error_from_file(stat_err)
	is_file := importer == 0 && source_state.single_file
	if !st.is_dir && !is_file do return 0, "", .Not_Package
	key := Source_FS_Key{u64(st.identity.domain), u64(st.identity.record)}
	if id, ok := source_state.pkg_by_identity[key]; ok {
		return id, strings.clone(canonical, allocator), .None
	}
	id := host.Package_ID(len(source_state.pkg_paths) + 1)
	source_state.pkg_by_identity[key] = id
	append(&source_state.pkg_paths, strings.clone(canonical, runtime.heap_allocator()))
	return id, strings.clone(canonical, allocator), .None
}

@(private = "file")
source_emit_file :: proc(path, name: string, allocator: runtime.Allocator, sink: host.Package_File_Sink, sink_data: rawptr) -> host.Source_Error {
	bytes, err := api_read_file(nil, path, allocator)
	if err != .None do return source_error_from_file(err)
	origin := host.Origin_ID(len(source_state.origin_dirs) + 1)
	append(&source_state.origin_dirs, strings.clone(source_path_dir(path), runtime.heap_allocator()))
	file := host.Source_File{
		origin = origin,
		name = name,
		display_name = strings.clone(path, allocator),
		bytes = bytes,
	}
	if !sink(sink_data, file) do return .Invalid
	return .None
}

source_stream_package :: proc(user_data: rawptr, pkg: host.Package_ID, allocator: runtime.Allocator, sink: host.Package_File_Sink, sink_data: rawptr) -> host.Source_Error {
	i := int(pkg) - 1
	if i < 0 || i >= len(source_state.pkg_paths) do return .Not_Found
	path := source_state.pkg_paths[i]
	st, err := api_stat(nil, path)
	if err != .None do return source_error_from_file(err)
	if !st.is_dir {
		name := path_last_basename(path)
		if !strings.has_suffix(name, ".odin") do return .Not_Package
		return source_emit_file(path, name, allocator, sink, sink_data)
	}
	entries, dir_err := api_dir_read(nil, path, runtime.heap_allocator())
	if dir_err != .None do return source_error_from_file(dir_err)
	defer delete(entries, runtime.heap_allocator())
	for entry in entries {
		if entry.is_dir || !strings.has_suffix(entry.name, ".odin") do continue
		file_path := strings.concatenate({path, "/", entry.name}, runtime.heap_allocator())
		err := source_emit_file(file_path, entry.name, allocator, sink, sink_data)
		delete(file_path, runtime.heap_allocator())
		if err != .None do return err
	}
	return .None
}

@(private = "file")
source_asset_path :: proc(origin: host.Origin_ID, relative_name: string, canonical: bool) -> (string, host.Source_Error) {
	i := int(origin) - 1
	if i < 0 || i >= len(source_state.origin_dirs) do return "", .Not_Found
	path := strings.concatenate({source_state.origin_dirs[i], "/", relative_name}, runtime.heap_allocator())
	if !canonical do return path, .None
	result, err := source_canonical(path, runtime.heap_allocator())
	delete(path, runtime.heap_allocator())
	return result, err
}

source_load_asset :: proc(user_data: rawptr, origin: host.Origin_ID, relative_name: string, allocator: runtime.Allocator) -> ([]u8, host.Source_Error) {
	path, err := source_asset_path(origin, relative_name, true)
	if err != .None do return nil, err
	defer delete(path, runtime.heap_allocator())
	st, stat_err := api_stat(nil, path)
	if stat_err != .None do return nil, source_error_from_file(stat_err)
	if st.is_dir do return nil, .Not_Package
	bytes, read_err := api_read_file(nil, path, allocator)
	if read_err != .None do return nil, source_error_from_file(read_err)
	return bytes, .None
}

source_stream_asset_dir :: proc(user_data: rawptr, origin: host.Origin_ID, relative_name: string, allocator: runtime.Allocator, sink: host.Asset_File_Sink, sink_data: rawptr) -> host.Source_Error {
	path, err := source_asset_path(origin, relative_name, true)
	if err != .None do return err
	defer delete(path, runtime.heap_allocator())
	entries, dir_err := api_dir_read(nil, path, runtime.heap_allocator())
	if dir_err != .None do return source_error_from_file(dir_err)
	defer delete(entries, runtime.heap_allocator())
	for entry in entries {
		if entry.is_dir do continue
		file_path := strings.concatenate({path, "/", entry.name}, runtime.heap_allocator())
		bytes, read_err := api_read_file(nil, file_path, allocator)
		delete(file_path, runtime.heap_allocator())
		if read_err != .None do return source_error_from_file(read_err)
		if !sink(sink_data, host.Asset_File{name = entry.name, bytes = bytes}) do return .Invalid
	}
	return .None
}

@(private = "file")
path_last_basename :: proc(path: string) -> string {
	trimmed := strings.trim_right(path, "/")
	if i := strings.last_index_byte(trimmed, '/'); i >= 0 do return trimmed[i+1:]
	return trimmed
}
