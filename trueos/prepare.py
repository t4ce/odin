#!/usr/bin/env python3
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parent.parent
TRUEOS_DIR = ROOT / 'trueos'
BUILD = TRUEOS_DIR / 'build'
SDK = Path(sys.argv[1]).resolve()
ODIN_SON_TRUEOS = Path('/home/t4ce/Repositories/odin-son/trueos')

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

shutil.copy2(ROOT / 'main.odin', stage / 'main.odin')
for name in ('backend', 'checker', 'parser', 'pool'):
    shutil.copytree(ROOT / name, stage / name, dirs_exist_ok=True)

# Link vendored/odin-son so ../vendored/odin-son/* imports resolve.
vendored = stage / 'vendored'
vendored.mkdir(parents=True, exist_ok=True)
(vendored / 'odin-son').symlink_to(ROOT / 'vendored/odin-son', target_is_directory=True)

# Drop test files so core:testing isn't pulled in.
for test in stage.rglob('*_test.odin'):
    test.unlink()

# Copy odin-son's TRUEOS platform wrapper (freestanding os shim).
shutil.copytree(ODIN_SON_TRUEOS / 'platform', stage / 'platform', dirs_exist_ok=True)

# Prepare disposable SDK overlay reusing odin-son's TRUEOS adapters.
sdk = BUILD / 'sdk'
if sdk.exists():
    shutil.rmtree(sdk)
overlay(SDK, sdk, ('base',))
if (sdk / 'core').is_symlink():
    (sdk / 'core').unlink()
overlay(SDK / 'core', sdk / 'core', ('fmt',))

if (sdk / 'core/crypto').is_symlink():
    (sdk / 'core/crypto').unlink()
overlay(SDK / 'core/crypto', sdk / 'core/crypto', ('sha2',))
sha2 = sdk / 'core/crypto/sha2'
(sha2 / 'sha256_impl_hw_intel.odin').unlink(missing_ok=True)
p = sha2 / 'sha256_impl_hw_gen.odin'
p.write_text(p.read_text().replace('#+build !amd64\n', ''))

if (sdk / 'core/odin').is_symlink():
    (sdk / 'core/odin').unlink()
overlay(SDK / 'core/odin', sdk / 'core/odin', ('parser',))
(sdk / 'core/odin/parser/parse_files.odin').unlink(missing_ok=True)

shutil.copy2(ODIN_SON_TRUEOS / 'runtime.odin', sdk / 'base/runtime/os_specific_freestanding.odin')
shutil.copy2(ODIN_SON_TRUEOS / 'heap.odin', sdk / 'base/runtime/heap_allocator_other.odin')
shutil.copy2(ODIN_SON_TRUEOS / 'fmt.odin', sdk / 'core/fmt/fmt_trueos.odin')

if (sdk / 'core/mem').is_symlink():
    (sdk / 'core/mem').unlink()
overlay(SDK / 'core/mem', sdk / 'core/mem', ('virtual',))
shutil.copy2(ODIN_SON_TRUEOS / 'virtual.odin', sdk / 'core/mem/virtual/virtual_other.odin')

if (sdk / 'core/sync').is_symlink():
    (sdk / 'core/sync').unlink()
overlay(SDK / 'core/sync', sdk / 'core/sync')
shutil.copy2(ODIN_SON_TRUEOS / 'sync.odin', sdk / 'core/sync/thread_trueos.odin')

# Patch build_settings.odin to avoid core:sys/posix.{realpath,free,sysconf} on freestanding TRUEOS.
bs = stage / 'checker/build_settings.odin'
bs_txt = bs.read_text()
bs_txt = bs_txt.replace('p := posix.realpath(cstr, nil)\n\tdefer posix.free(p)', 'p: cstring = nil')
bs_txt = bs_txt.replace('resolved := posix.realpath(cpath, nil)', 'resolved: cstring = nil')
bs_txt = bs_txt.replace('posix.free(resolved)', '')
bs_txt = bs_txt.replace('posix.sysconf(posix.SC(posix._SC_NPROCESSORS_ONLN))', 'os.get_processor_core_count()')
bs.write_text(bs_txt)

# Patch packages.odin to avoid linux.fstat on freestanding TRUEOS.
pk = stage / 'checker/packages.odin'
pk_txt = pk.read_text()
pk_txt = pk_txt.replace('if linux.fstat(h, &st) == .NONE {', 'if false {')
pk.write_text(pk_txt)

# Minimal freestanding stub for checker/confine_linux.odin.
(stage / 'checker/confine_trueos.odin').write_text('''#+build freestanding
package checker

Confine_Handle :: distinct int
CONFINE_NO_HANDLE :: Confine_Handle(-1)
CONFINE_ANY :: 0
CONFINE_SANDBOX :: 1

confine_open :: proc(path: string, kind: int, out_handle: ^Confine_Handle, out_is_dir: ^bool) -> ConfineResult {
	out_handle^ = CONFINE_NO_HANDLE
	out_is_dir^ = false
	return Confine_NotExists
}
confine_close :: proc(h: Confine_Handle) {}
confine_size :: proc(h: Confine_Handle) -> i64 { return 0 }
confine_read :: proc(h: Confine_Handle, data: rawptr, size: int, bytes_read: ^int) -> bool {
	if bytes_read != nil { bytes_read^ = 0 }
	return false
}
confine_read_directory :: proc(path: string, list: ^[dynamic]FileInfo) -> ReadDirectoryError { return ReadDirectory_NotExists }
confine_free_directory :: proc(list: ^[dynamic]FileInfo) {}
confine_active :: proc() -> bool { return false }
confine_probe :: proc(fullpath: string, scope: int, out_is_dir: ^bool) -> ConfineResult {
	out_is_dir^ = false
	return Confine_NotExists
}
confine_add_root :: proc(root: string, primary: bool) -> bool { return true }
confine_scope_of :: proc(dir: string) -> int { return CONFINE_SANDBOX }
confine_collection_scope :: proc(dir: string) -> int { return CONFINE_ANY }
''')

# Patch backend/parallel.odin to avoid linux.getcpu on freestanding TRUEOS.
bp = stage / 'backend/parallel.odin'
bp_txt = bp.read_text()
bp_txt = bp_txt.replace('if largest do linux.getcpu(&pool.timing.work_largest_cpu_begin, nil)', '')
bp_txt = bp_txt.replace('linux.getcpu(&pool.timing.work_largest_cpu_end, nil)', '')
bp.write_text(bp_txt)

# Patch checker_paths.odin to avoid core:sys/posix.getcwd on freestanding TRUEOS.
cp = stage / 'checker/checker_paths.odin'
cp_txt = cp.read_text()
cp_txt = cp_txt.replace('import "core:sys/posix"\n', '')
cp_txt = cp_txt.replace(
    'buf: [4096]u8\n\tcwd := posix.getcwd(raw_data(buf[:]), len(buf))\n\tif cwd == nil {return ""}\n\treturn strings.concatenate({string(cwd), "/", path}, a)',
    'return strings.concatenate({"/", path}, a)',
)
cp.write_text(cp_txt)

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

if (sdk / 'core/terminal').is_symlink():
    (sdk / 'core/terminal').unlink()
overlay(SDK / 'core/terminal', sdk / 'core/terminal')
(sdk / 'core/terminal/terminal_trueos_freestanding.odin').write_text('''#+build freestanding
package terminal

_is_terminal :: proc(f: $T) -> bool { return false }
_get_terminal_size :: proc() -> (width, height: int, ok: bool) { return 0, 0, false }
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
import "core:time"

foreign _ {
	trueos_cabi_thread_available_parallelism :: proc "c" () -> int ---
	trueos_cabi_thread_current_id            :: proc "c" () -> int ---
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
