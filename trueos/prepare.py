#!/usr/bin/env python3
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parent.parent
TRUEOS_DIR = ROOT / 'trueos'
BUILD = TRUEOS_DIR / 'build'
SDK = Path(sys.argv[1]).resolve()
ODIN_SON_TRUEOS = ROOT.parent / 'odin-son/trueos'

def overlay(source, dest, replace=()):
    dest.mkdir(parents=True, exist_ok=True)
    for item in source.iterdir():
        target = dest / item.name
        if target.is_symlink():
            target.unlink()
        if item.name in replace:
            shutil.copytree(item, target, dirs_exist_ok=True)
        elif not target.exists():
            target.symlink_to(item, target_is_directory=item.is_dir())

stage = BUILD / 'src'
if stage.exists():
    shutil.rmtree(stage)
stage.mkdir(parents=True)

for name in (
    'main.odin',
    'compile_options.odin',
    'driver_artifacts.odin',
    'driver_cli.odin',
    'driver_fs_types.odin',
    'driver_linux.odin',
    'driver_trueos.odin',
    'embedded.odin',
    'trueos_tui.odin',
    'formatter.source',
    'textlab.source',
    'mathlab.source',
):
    shutil.copy2(ROOT / name, stage / name)
for name in ('backend', 'checker', 'host', 'parser', 'pool'):
    shutil.copytree(ROOT / name, stage / name, dirs_exist_ok=True)

# Link the compiler's vendored packages so ../vendored/* imports resolve.
vendored = stage / 'vendored'
vendored.mkdir(parents=True, exist_ok=True)
if not (vendored / 'odin').exists():
    (vendored / 'odin').symlink_to(ROOT / 'vendored/odin', target_is_directory=True)
(vendored / 'odin-son').symlink_to(ROOT / 'vendored/odin-son', target_is_directory=True)

# Drop test files so core:testing isn't pulled in.
for test in stage.rglob('*_test.odin'):
    test.unlink()

# Stage the repository's language-neutral TRUEOS bindings.
shutil.copytree(ROOT / 'platform', stage / 'platform', dirs_exist_ok=True)

# Prepare disposable SDK overlay reusing odin-son's TRUEOS adapters.
sdk = BUILD / 'sdk'
if sdk.exists():
    shutil.rmtree(sdk)
overlay(SDK, sdk, ('base',))
if (sdk / 'core').is_symlink():
    (sdk / 'core').unlink()
overlay(SDK / 'core', sdk / 'core', ('fmt',))

shutil.copy2(ODIN_SON_TRUEOS / 'runtime.odin', sdk / 'base/runtime/os_specific_freestanding.odin')
shutil.copy2(ODIN_SON_TRUEOS / 'heap.odin', sdk / 'base/runtime/heap_allocator_other.odin')
shutil.copy2(ODIN_SON_TRUEOS / 'fmt.odin', sdk / 'core/fmt/fmt_trueos.odin')

# A freestanding assertion must still identify itself. Upstream deliberately
# leaves this branch empty and immediately traps, which turns every compiler
# assertion into an unexplained #UD. TRUEOS already provides stderr_write via
# odin-son's runtime, so use the normal source location and message printer.
runtime_core = sdk / 'base/runtime/core.odin'
runtime_core_text = runtime_core.read_text()
no_assert_message = '''when ODIN_OS == .Freestanding {
		// Do nothing
	} else {'''
print_assert_message = '''when ODIN_OS == .Freestanding {
		print_caller_location(loc)
		print_string(" ")
		print_string(prefix)
		if len(message) > 0 {
			print_string(": ")
			print_string(message)
		}
		print_byte('\\n')
	} else {'''
if no_assert_message not in runtime_core_text:
    raise SystemExit('runtime freestanding assertion adapter no longer matches upstream')
runtime_core.write_text(runtime_core_text.replace(no_assert_message, print_assert_message, 1))

# The compiler's big-number paths use u128 division. Avoid x86-64 assembly
# templates here: the TRUEOS code-generation profile does not execute them.
udiv = sdk / 'base/runtime/udivmod128.odin'
udiv_text = udiv.read_text()
if 'when ODIN_ARCH == .amd64 {' not in udiv_text:
    raise SystemExit('runtime u128 division adapter no longer matches upstream')
udiv.write_text(udiv_text.replace('when ODIN_ARCH == .amd64 {', 'when false {'))
udiv_text = udiv.read_text()
case = 'case ODIN_ARCH == .amd64 && d_hi == 0 && n_hi < d_lo:'
if case not in udiv_text:
    raise SystemExit('runtime u128 division case no longer matches upstream')
udiv.write_text(udiv_text.replace(case, 'case false:'))
udiv_text = udiv.read_text()
small = 'case ODIN_ARCH != .amd64 && n_hi == 0 && d_hi == 0:'
if small not in udiv_text:
    raise SystemExit('runtime u128 small-division case no longer matches upstream')
udiv.write_text(udiv_text.replace(small, 'case n_hi == 0 && d_hi == 0:'))

if (sdk / 'core/mem').is_symlink():
    (sdk / 'core/mem').unlink()
overlay(SDK / 'core/mem', sdk / 'core/mem', ('virtual',))
shutil.copy2(ODIN_SON_TRUEOS / 'virtual.odin', sdk / 'core/mem/virtual/virtual_other.odin')

if (sdk / 'core/sync').is_symlink():
    (sdk / 'core/sync').unlink()
overlay(SDK / 'core/sync', sdk / 'core/sync')
shutil.copy2(ODIN_SON_TRUEOS / 'sync.odin', sdk / 'core/sync/thread_trueos.odin')

# Freestanding stubs for core:c/libc constants/types and core:thread._IS_SUPPORTED.
if (sdk / 'core/c').is_symlink():
    (sdk / 'core/c').unlink()
overlay(SDK / 'core/c', sdk / 'core/c', ('libc',))
(sdk / 'core/c/libc/trueos_freestanding.odin').write_text('''#+build freestanding
package libc

SEEK_SET :: 0
SEEK_CUR :: 1
SEEK_END :: 2

LC_ALL      :: 6
LC_COLLATE  :: 3
LC_CTYPE    :: 0
LC_MESSAGES :: 5
LC_MONETARY :: 4
LC_NUMERIC  :: 1
LC_TIME     :: 2

wctype_t  :: distinct u64
wctrans_t :: distinct ^i32
fpos_t    :: distinct i64

tm :: struct {
	tm_sec:    int,
	tm_min:    int,
	tm_hour:   int,
	tm_mday:   int,
	tm_mon:    int,
	tm_year:   int,
	tm_wday:   int,
	tm_yday:   int,
	tm_isdst:  int,
}

_trueos_errno: i32
_get_errno :: proc "contextless" () -> ^i32 {
	return &_trueos_errno
}
''')

if (sdk / 'core/thread').is_symlink():
    (sdk / 'core/thread').unlink()
overlay(SDK / 'core/thread', sdk / 'core/thread')
(sdk / 'core/thread/thread_trueos_freestanding.odin').write_text('''#+build freestanding
package thread

import "base:runtime"
import "core:io"
import "core:time"

_IS_SUPPORTED :: false

Thread_Os_Specific :: struct {}

_create :: proc(procedure: Thread_Proc, priority: Thread_Priority, name: Maybe(string) = nil) -> ^Thread { return nil }
_get_name :: proc(thread: ^Thread, allocator := context.allocator, loc := #caller_location) -> (name: string, err: runtime.Allocator_Error) { return "", nil }
_start :: proc(thread: ^Thread) {}
_is_done :: proc(thread: ^Thread) -> bool { return true }
_join :: proc(thread: ^Thread) {}
_join_multiple :: proc(threads: ..^Thread) {}
_destroy :: proc(thread: ^Thread) {}
_terminate :: proc(thread: ^Thread, exit_code: int) {}
_yield :: proc() {}
_current_thread_id :: proc() -> int { return 0 }
''')

if (sdk / 'core/time').is_symlink():
    (sdk / 'core/time').unlink()
overlay(SDK / 'core/time', sdk / 'core/time')
time_other = sdk / 'core/time/time_other.odin'
if time_other.exists():
    time_other_text = time_other.read_text()
    if '#+build !freestanding' not in time_other_text:
        if '#+private\n' in time_other_text:
            time_other_text = time_other_text.replace('#+private\n', '#+private\n#+build !freestanding\n', 1)
        else:
            time_other_text = '#+build !freestanding\n' + time_other_text
        time_other.unlink()
        time_other.write_text(time_other_text)
(sdk / 'core/time/time_trueos_freestanding.odin').write_text('''#+build freestanding
package time

foreign _ {
	trueos_time_unix_nanos :: proc "c" () -> u64 ---
	trueos_time_monotonic_nanos :: proc "c" () -> u64 ---
	trueos_cabi_sleep_ms :: proc "c" (ms: u64) ---
	trueos_cabi_poll_once :: proc "c" () ---
}

_IS_SUPPORTED :: true

_now :: proc "contextless" () -> Time {
	return Time{_nsec = i64(trueos_time_unix_nanos())}
}

_sleep :: proc "contextless" (d: Duration) {
	if d > 0 {
		ms := u64(d / Millisecond)
		if ms > 0 do trueos_cabi_sleep_ms(ms)
	}
}

_tick_now :: proc "contextless" () -> Tick {
	return Tick{_nsec = i64(trueos_time_monotonic_nanos())}
}

_yield :: proc "contextless" () {
	trueos_cabi_poll_once()
}
''')

if (sdk / 'core/terminal').is_symlink():
    (sdk / 'core/terminal').unlink()
overlay(SDK / 'core/terminal', sdk / 'core/terminal')
(sdk / 'core/terminal/terminal_trueos_freestanding.odin').write_text('''#+build freestanding
package terminal

foreign _ {
	trueos_cabi_konsole_size :: proc "c" (cols, rows: ^u32) -> i32 ---
}

_is_terminal :: proc(f: $T) -> bool {
	_, _, ok := _get_terminal_size()
	return ok
}

_get_terminal_size :: proc "contextless" () -> (width, height: int, ok: bool) {
	cols, rows: u32
	if trueos_cabi_konsole_size(&cols, &rows) != 0 do return 0, 0, false
	if cols == 0 || rows == 0 do return 0, 0, false
	return int(cols), int(rows), true
}
''')

if (sdk / 'core/path').is_symlink():
    (sdk / 'core/path').unlink()
overlay(SDK / 'core/path', sdk / 'core/path', ('filepath',))
(sdk / 'core/path/filepath/trueos_freestanding.odin').write_text('''#+build freestanding
package filepath

SEPARATOR        :: '/'
SEPARATOR_STRING :: "/"
LIST_SEPARATOR   :: ':'
''')

if (sdk / 'core/os').is_symlink():
    (sdk / 'core/os').unlink()
overlay(SDK / 'core/os', sdk / 'core/os')
(sdk / 'core/os/trueos_freestanding.odin').write_text('''#+build freestanding
package os

import "base:runtime"
import "core:io"
import "core:time"

foreign _ {
	trueos_cabi_thread_available_parallelism :: proc "c" () -> int ---
	trueos_cabi_thread_current_id            :: proc "c" () -> int ---
	trueos_cabi_shell_attached_read_v1         :: proc "c" (out_ptr: rawptr, out_cap: uintptr) -> int ---
	trueos_cabi_shell_attached_observe_v1       :: proc "c" () -> u32 ---
	trueos_cabi_shell_attached_wait_after_v1    :: proc "c" (observed: u32, timeout_ms: u64) -> i32 ---
}

_Path_Separator        :: '/'
_Path_Separator_String :: "/"
_Path_List_Separator   :: ':'

_Platform_Error :: enum i32 {
	None = 0,
}

File_Impl :: struct {
	file: File,
	name: string,
	pos:  i64,
}

Read_Directory_Iterator_Impl :: struct {
	index: int,
}

@(private="package")
_file_stream_proc :: proc(stream_data: rawptr, mode: File_Stream_Mode, p: []byte, offset: i64, whence: io.Seek_From, allocator: runtime.Allocator) -> (n: i64, err: Error) {
	if mode != .Read do return 0, .Unsupported
	if len(p) == 0 do return 0, nil
	for {
		observed := trueos_cabi_shell_attached_observe_v1()
		got := trueos_cabi_shell_attached_read_v1(raw_data(p), uintptr(len(p)))
		if got > 0 {
			for i := 0; i < got; i += 1 {
				if p[i] == '\\r' do p[i] = '\\n'
			}
			return i64(got), nil
		}
		if got < 0 do return 0, .Unknown
		_ = trueos_cabi_shell_attached_wait_after_v1(observed, 1000)
	}
}

@(init)
_trueos_stdin_init :: proc "contextless" () {
	@(static) impl: File_Impl
	impl.name = "/dev/stdin"
	impl.file.impl = &impl
	impl.file.stream = {data = &impl, procedure = _file_stream_proc}
	stdin = &impl.file
}

_heap_allocator_proc :: proc(allocator_data: rawptr, mode: runtime.Allocator_Mode, size, alignment: int, old_memory: rawptr, old_size: int, location := #caller_location) -> ([]byte, runtime.Allocator_Error) {
	return runtime.heap_allocator_proc(allocator_data, mode, size, alignment, old_memory, old_size, location)
}

_is_path_separator :: proc(c: byte) -> bool { return c == '/' }
_are_paths_identical :: proc(a, b: string) -> bool { return a == b }

_lookup_env_alloc :: proc(key: string, allocator: runtime.Allocator) -> (string, bool) { return "", false }
_lookup_env_buf :: proc(buf: []u8, key: string) -> (string, Error) { return "", .Not_Exist }
_set_env :: proc(key, value: string) -> Error { return nil }
_unset_env :: proc(key: string) -> bool { return false }
_clear_env :: proc() {}
_environ :: proc(allocator: runtime.Allocator) -> ([]string, Error) { return nil, nil }

_lstat :: proc(name: string, allocator: runtime.Allocator) -> (File_Info, Error) { return {}, .Not_Exist }
_fstat :: proc(f: ^File, allocator: runtime.Allocator) -> (File_Info, Error) { return {}, .Not_Exist }
_same_file :: proc(fi1, fi2: File_Info) -> bool { return fi1.fullpath == fi2.fullpath }
_is_reserved_name :: proc(path: string) -> bool { return false }
_is_absolute_path :: proc(path: string) -> bool { return len(path) > 0 && path[0] == '/' }
_get_absolute_path :: proc(path: string, allocator: runtime.Allocator) -> (string, Error) { return path, nil }
_split_path :: proc(path: string) -> (dir, file: string) {
	for i := len(path) - 1; i >= 0; i -= 1 {
		if path[i] == '/' {
			return path[:i+1], path[i+1:]
		}
	}
	return "", path
}
_mkdir :: proc(name: string, perm: Permissions) -> Error { return nil }
_mkdir_all :: proc(path: string, perm: Permissions) -> Error { return nil }
_open :: proc(name: string, flags: File_Flags, perm: Permissions) -> (^File, Error) { return nil, .Not_Exist }
_new_file :: proc(handle: uintptr, name: string, allocator: runtime.Allocator) -> (^File, Error) { return nil, .Not_Exist }
_clone :: proc(f: ^File) -> (^File, Error) { return nil, .Invalid_File }
_truncate :: proc(f: ^File, size: i64) -> Error { return nil }
_clean_path_handle_start :: proc(path: string, buffer: []byte) -> (rooted: bool, start: int) {
	if len(path) > 0 && path[0] == '/' {
		return true, 1
	}
	return false, 0
}
_get_uid :: proc() -> int { return 0 }
_get_egid :: proc() -> int { return 0 }
_get_pid :: proc() -> int { return 0 }
_get_ppid :: proc() -> int { return 0 }
_get_current_thread_id :: proc "contextless" () -> int { return trueos_cabi_thread_current_id() }
_get_processor_core_count :: proc() -> int { return trueos_cabi_thread_available_parallelism() }

_pipe :: proc() -> (r, w: ^File, err: Error) { return nil, nil, .Unsupported }
_pipe_has_data :: proc(r: ^File) -> (bool, Error) { return false, nil }
_stat :: proc(name: string, allocator: runtime.Allocator) -> (File_Info, Error) { return {}, .Not_Exist }
_remove_all :: proc(path: string) -> Error { return nil }
_set_working_directory :: proc(dir: string) -> Error { return nil }
_get_executable_path :: proc(allocator: runtime.Allocator) -> (string, Error) { return "", nil }
_temp_dir :: proc(allocator: runtime.Allocator) -> (string, Error) { return "/tmp", nil }
_error_string :: proc(errno: i32) -> string { return "trueos error" }
_fd :: proc(f: ^File) -> uintptr { return 0 }
_name :: proc(f: ^File) -> string { return "" }
_get_working_directory :: proc(allocator: runtime.Allocator) -> (string, Error) { return "/", nil }
_get_relative_path_handle_start :: proc(base, target: string) -> bool { return true }
_sync :: proc(f: ^File) -> Error { return nil }
_remove :: proc(name: string) -> Error { return nil }
_get_euid :: proc() -> int { return 0 }
_get_gid :: proc() -> int { return 0 }
_process_info_by_pid :: proc(pid: int, selection: Process_Info_Fields, allocator: runtime.Allocator) -> (Process_Info, Error) { return {}, .Unsupported }
_process_info_by_handle :: proc(process: Process, selection: Process_Info_Fields, allocator: runtime.Allocator) -> (Process_Info, Error) { return {}, .Unsupported }
_current_process_info :: proc(selection: Process_Info_Fields, allocator: runtime.Allocator) -> (Process_Info, Error) { return {}, .Unsupported }
_process_list :: proc(allocator: runtime.Allocator) -> ([]int, Error) { return nil, nil }
_process_open :: proc(pid: int, flags: Process_Open_Flags) -> (Process, Error) { return {}, .Unsupported }
_process_start :: proc(desc: Process_Desc) -> (Process, Error) { return {}, .Unsupported }
_process_wait :: proc(process: Process, timeout: time.Duration = -1) -> (Process_State, Error) { return {}, .Unsupported }
_process_kill :: proc(process: Process) -> Error { return .Unsupported }
_process_close :: proc(process: Process) -> Error { return nil }
_get_common_path_len :: proc(base, target: string) -> int { return 0 }
_rename :: proc(old_path, new_path: string) -> Error { return .Unsupported }
_link :: proc(old_name, new_name: string) -> Error { return .Unsupported }
_symlink :: proc(old_name, new_name: string) -> Error { return .Unsupported }
_read_link :: proc(name: string, allocator: runtime.Allocator) -> (string, Error) { return "", .Unsupported }
_chdir :: proc(name: string) -> Error { return nil }
_chmod :: proc(name: string, mode: Permissions) -> Error { return nil }
_chown :: proc(name: string, uid, gid: int) -> Error { return nil }
_fchdir :: proc(f: ^File) -> Error { return nil }
_fchmod :: proc(f: ^File, mode: Permissions) -> Error { return nil }
_fchown :: proc(f: ^File, uid, gid: int) -> Error { return nil }
_lchown :: proc(name: string, uid, gid: int) -> Error { return nil }
_chtimes :: proc(name: string, atime, mtime: time.Time) -> Error { return nil }
_fchtimes :: proc(f: ^File, atime, mtime: time.Time) -> Error { return nil }
_exists :: proc(path: string) -> bool { return false }
_is_tty :: proc "contextless" (f: ^File) -> bool { return false }
_process_terminate :: proc(process: Process) -> Error { return .Unsupported }

_read_directory_iterator_init :: proc(it: ^Read_Directory_Iterator, f: ^File) {}
_read_directory_iterator_destroy :: proc(it: ^Read_Directory_Iterator) {}
_read_directory_iterator :: proc(it: ^Read_Directory_Iterator) -> (File_Info, int, bool) { return {}, 0, false }
''')

print(stage)
