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
	os.exit(run(os.args[1:]))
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

api_is_terminal :: proc(a: ^host.Api, stream: host.Stream) -> bool {
	return os.is_tty(os.stderr if stream == .Stderr else os.stdout)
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

api_exit :: proc(a: ^host.Api, code: int) -> ! {
	os.exit(code)
}

api_getenv :: proc(
	a: ^host.Api,
	name: string,
	allocator: runtime.Allocator,
) -> (
	value: string,
	ok: bool,
) {
	return os.lookup_env(name, allocator)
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
	a: ^host.Api,
	allocator: runtime.Allocator,
) -> (
	path: string,
	ok: bool,
) {
	cwd, err := os.get_working_directory(allocator)
	return cwd, err == nil
}

api_realpath :: proc(
	a: ^host.Api,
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
errno_to_file_error :: proc(e: linux.Errno) -> host.File_Error {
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

api_stat :: proc(a: ^host.Api, path: string) -> (host.Stat, host.File_Error) {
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
	a: ^host.Api,
	path: string,
	allocator: runtime.Allocator,
) -> ([]u8, host.File_Error) {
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
	a: ^host.Api,
	path: string,
	allocator: runtime.Allocator,
) -> (
	[]host.Dir_Entry,
	host.File_Error,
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

	entries := make([dynamic]host.Dir_Entry, 0, 64, allocator)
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
			host.Dir_Entry {
				name = strings.clone(name, allocator),
				size = i64(st.size),
				is_dir = linux.S_ISDIR(st.mode),
			},
		)
	}
	return entries[:], .None
}

api_write_file :: proc(a: ^host.Api, path: string, data: []u8) -> host.File_Error {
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
os_error_to_file_error :: proc(err: os.Error) -> host.File_Error {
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
