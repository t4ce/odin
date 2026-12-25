#+build freestanding
package platform

import "base:runtime"
import "core:strings"

foreign _ {
	trueos_cabi_async_fs_create_dir_all_start :: proc "c" (path: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_async_fs_metadata_start_v2 :: proc "c" (path: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_async_fs_typed_list_dir_start :: proc "c" (path: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_async_fs_read_start :: proc "c" (path: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_async_fs_rename_start_v2 :: proc "c" (old: rawptr, old_len: uintptr, new: rawptr, new_len: uintptr, flags: uintptr) -> i32 ---
	trueos_cabi_async_fs_write_begin :: proc "c" (path: rawptr, len, size: uintptr) -> i32 ---
	trueos_cabi_async_fs_write_chunk :: proc "c" (id: u32, offset: uintptr, data: rawptr, size: uintptr) -> i32 ---
	trueos_cabi_async_fs_write_commit :: proc "c" (id: u32) -> i32 ---
	trueos_cabi_async_fs_status :: proc "c" (id: u32) -> i32 ---
	trueos_cabi_async_fs_result_len :: proc "c" (id: u32) -> int ---
	trueos_cabi_async_fs_result_read :: proc "c" (id: u32, offset: uintptr, out: rawptr, cap: uintptr) -> int ---
	trueos_cabi_async_fs_discard :: proc "c" (id: u32) -> i32 ---

	trueos_cabi_poll_once :: proc "c" () ---
	trueos_cabi_write :: proc "c" (stream: u32, data: rawptr, len: uintptr) ---
	trueos_cabi_blueprint_shutdown :: proc "c" (data: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_blueprint_stop_control_v1 :: proc "c" (op: u32) -> i32 ---
	trueos_cabi_blueprint_launch_script_v1 :: proc "c" (data: rawptr, len: uintptr) -> i32 ---
	trueos_cabi_blueprint_terminal_lease_current_v1 :: proc "c" (ready: u64, epoch: ^u64) -> i32 ---
	trueos_cabi_blueprint_terminal_lease_release_v1 :: proc "c" (epoch: u64, ticket: ^u64) -> i32 ---
	trueos_cabi_blueprint_terminal_surface_snapshot_v1 :: proc "c" (generation: ^u64, cols, rows: ^u32) -> i32 ---
	trueos_cabi_shell_attached_read_byte :: proc "c" () -> i32 ---
	trueos_cabi_sleep_ms :: proc "c" (ms: u64) ---
	trueos_cabi_archive_unpack_start :: proc "c" (archive: rawptr, archive_len: uintptr, destination: rawptr, destination_len: uintptr) -> i32 ---
	trueos_cabi_archive_status :: proc "c" (id: u32) -> i32 ---
	trueos_cabi_archive_discard :: proc "c" (id: u32) -> i32 ---
	trueos_time_monotonic_nanos :: proc "c" () -> u64 ---
	trueos_time_unix_nanos :: proc "c" () -> u64 ---

	trueos_cabi_env_get_v1 :: proc "c" (key: rawptr, key_len: uintptr, out: rawptr, cap: uintptr) -> int ---
	trueos_cabi_env_current_dir :: proc "c" (out: rawptr, cap: uintptr) -> int ---

	sys_alloc_aligned :: proc "c" (size, align: uintptr) -> rawptr ---
	sys_dealloc :: proc "c" (ptr: rawptr) ---
}

// Codes are the native TRUEOS-V filesystem result codes. They are kept intact
// at this low layer instead of being translated into errno values.
Error :: enum i32 {
	None          = 0,
	Bad_UTF8      = -1,
	IO            = -2,
	Bad_Param     = -4,
	Out_Of_Memory = -5,
	Not_Found     = -8,
	Exists        = -9,
	Too_Large     = -7,
	Timeout       = -14,
	Busy          = -17,
	Permission    = -19,
	Unsupported   = -20,
}

as_error :: proc(code: i32) -> Error {
	switch code {
	case 0: return .None
	case -1: return .Bad_UTF8
	case -2: return .IO
	case -4: return .Bad_Param
	case -5: return .Out_Of_Memory
	case -7: return .Too_Large
	case -8: return .Not_Found
	case -9: return .Exists
	case -14: return .Timeout
	case -17: return .Busy
	case -19: return .Permission
	case -20: return .Unsupported
	}
	return .IO
}

Node_Kind :: enum u8 {
	File      = 1,
	Directory = 2,
}

Metadata :: struct {
	kind:     Node_Kind,
	size:     u64,
	file_id:  u64,
	root_id:  u32,
	revision: u64,
}

Dir_Entry :: struct {
	name: string,
	kind: Node_Kind,
}

Operation :: struct {
	id: u32,
}

operation_start :: proc(code: i32) -> (Operation, Error) {
	if code <= 0 do return {}, as_error(code if code != 0 else -4)
	return {id = u32(code)}, .None
}

operation_wait :: proc(op: Operation) -> Error {
	for {
		switch trueos_cabi_async_fs_status(op.id) {
		case 0:
			trueos_cabi_poll_once()
		case 1:
			return .None
		case:
			return as_error(trueos_cabi_async_fs_status(op.id))
		}
	}
}

operation_discard :: proc(op: Operation) {
	if op.id != 0 do trueos_cabi_async_fs_discard(op.id)
}

take_result :: proc(op: Operation, allocator: runtime.Allocator, limit: int) -> ([]u8, Error) {
	defer operation_discard(op)
	if err := operation_wait(op); err != .None do return nil, err
	length := int(trueos_cabi_async_fs_result_len(op.id))
	if length < 0 do return nil, as_error(i32(trueos_cabi_async_fs_result_len(op.id)))
	if length > limit do return nil, .Too_Large
	data := make([]u8, length, allocator)
	offset := 0
	for offset < length {
		cap := min(length-offset, 64*1024)
		got := int(trueos_cabi_async_fs_result_read(op.id, uintptr(offset), raw_data(data[offset:]), uintptr(cap)))
		if got <= 0 || got > cap {
			delete(data, allocator)
			return nil, .IO
		}
		offset += got
	}
	return data, .None
}

read_le32 :: proc(data: []u8, offset: int) -> u32 {
	return u32(data[offset]) | u32(data[offset+1])<<8 | u32(data[offset+2])<<16 | u32(data[offset+3])<<24
}

read_le64 :: proc(data: []u8, offset: int) -> u64 {
	lo := u64(read_le32(data, offset))
	hi := u64(read_le32(data, offset+4))
	return lo | hi<<32
}

metadata :: proc(path: string, allocator: runtime.Allocator) -> (Metadata, Error) {
	op, start_err := operation_start(trueos_cabi_async_fs_metadata_start_v2(raw_data(path), uintptr(len(path))))
	if start_err != .None do return {}, start_err
	data, err := take_result(op, allocator, 32)
	if err != .None do return {}, err
	defer delete(data, allocator)
	if len(data) != 32 do return {}, .IO
	kind := Node_Kind(data[0])
	if kind != .File && kind != .Directory do return {}, .IO
	return {
		kind = kind,
		size = read_le64(data, 4),
		file_id = read_le64(data, 12),
		root_id = read_le32(data, 20),
		revision = read_le64(data, 24),
	}, .None
}

read_file :: proc(path: string, allocator: runtime.Allocator, limit := 16*1024*1024) -> ([]u8, Error) {
	op, err := operation_start(trueos_cabi_async_fs_read_start(raw_data(path), uintptr(len(path))))
	if err != .None do return nil, err
	return take_result(op, allocator, limit)
}

list_dir :: proc(path: string, allocator: runtime.Allocator, temporaries: runtime.Allocator) -> ([]Dir_Entry, Error) {
	op, start_err := operation_start(trueos_cabi_async_fs_typed_list_dir_start(raw_data(path), uintptr(len(path))))
	if start_err != .None do return nil, start_err
	data, result_err := take_result(op, temporaries, 16*1024*1024)
	if result_err != .None do return nil, result_err
	defer delete(data, temporaries)
	if len(data) < 12 || string(data[:4]) != "TDL2" || data[4]&~u8(1) != 0 || data[5] != 0 || data[6] != 0 || data[7] != 0 do return nil, .IO
	count := int(read_le32(data, 8))
	entries := make([dynamic]Dir_Entry, 0, count, allocator)
	offset := 12
	for _ in 0..<count {
		if len(data)-offset < 8 do return nil, .IO
		kind := Node_Kind(data[offset])
		if (kind != .File && kind != .Directory) || data[offset+1] != 0 do return nil, .IO
		name_len := int(data[offset+2]) | int(data[offset+3])<<8
		offset += 8
		if name_len == 0 || name_len > len(data)-offset do return nil, .IO
		name := string(data[offset:offset+name_len])
		append(&entries, Dir_Entry{name = strings.clone(name, allocator), kind = kind})
		offset += name_len
	}
	if offset != len(data) do return nil, .IO
	return entries[:], .None
}

write_file :: proc(path: string, data: []u8) -> Error {
	op, err := operation_start(trueos_cabi_async_fs_write_begin(raw_data(path), uintptr(len(path)), uintptr(len(data))))
	if err != .None do return err
	defer operation_discard(op)
	offset := 0
	for offset < len(data) {
		end := min(offset+64*1024, len(data))
		if code := trueos_cabi_async_fs_write_chunk(op.id, uintptr(offset), raw_data(data[offset:end]), uintptr(end-offset)); code != 0 {
			return as_error(code)
		}
		offset = end
	}
	if code := trueos_cabi_async_fs_write_commit(op.id); code != 0 do return as_error(code)
	return operation_wait(op)
}

rename :: proc(old, new: string) -> Error {
	op, err := operation_start(trueos_cabi_async_fs_rename_start_v2(raw_data(old), uintptr(len(old)), raw_data(new), uintptr(len(new)), 1))
	if err != .None do return err
	defer operation_discard(op)
	return operation_wait(op)
}

write_file_atomic :: proc(path: string, data: []u8, allocator: runtime.Allocator) -> Error {
	temporary := strings.concatenate({path, ".odin-new"}, allocator)
	defer delete(temporary, allocator)
	if err := write_file(temporary, data); err != .None do return err
	if err := rename(temporary, path); err != .None do return err
	return .None
}

create_dir_all :: proc(path: string) -> Error {
	op, err := operation_start(trueos_cabi_async_fs_create_dir_all_start(raw_data(path), uintptr(len(path))))
	if err != .None do return err
	defer operation_discard(op)
	return operation_wait(op)
}

poll_once :: proc() { trueos_cabi_poll_once() }
write :: proc(stream: u32, data: []u8) { if len(data) > 0 do trueos_cabi_write(stream, raw_data(data), uintptr(len(data))) }
shutdown :: proc(reason: string) { _ = trueos_cabi_blueprint_shutdown(raw_data(reason), uintptr(len(reason))) }
stop_requested :: proc() -> bool { return trueos_cabi_blueprint_stop_control_v1(1) != 0 }
launch_script :: proc(payload: []u8) -> bool {
	return trueos_cabi_blueprint_launch_script_v1(raw_data(payload), uintptr(len(payload))) == 0
}
terminal_acquire :: proc(epoch: ^u64) -> bool { return trueos_cabi_blueprint_terminal_lease_current_v1(0, epoch) == 0 }
terminal_release :: proc(epoch: u64) { ticket: u64; _ = trueos_cabi_blueprint_terminal_lease_release_v1(epoch, &ticket) }
terminal_snapshot :: proc(generation: ^u64, cols, rows: ^u32) -> bool {
	return trueos_cabi_blueprint_terminal_surface_snapshot_v1(generation, cols, rows) == 0
}
read_key :: proc() -> i32 { return trueos_cabi_shell_attached_read_byte() }
sleep_ms :: proc(ms: u64) { trueos_cabi_sleep_ms(ms) }

unpack_archive :: proc(archive, destination: string) -> u32 {
	id := trueos_cabi_archive_unpack_start(raw_data(archive), uintptr(len(archive)), raw_data(destination), uintptr(len(destination)))
	return u32(id) if id > 0 else 0
}

wait_archive :: proc(id: u32) -> bool {
	for {
		code := trueos_cabi_archive_status(id)
		if code == 1 do return true
		if code != 0 do return false
		poll_once()
		sleep_ms(2)
	}
}
monotonic_nanos :: proc() -> u64 { return trueos_time_monotonic_nanos() }
unix_nanos :: proc() -> u64 { return trueos_time_unix_nanos() }

current_dir :: proc(allocator: runtime.Allocator) -> (string, bool) {
	length := int(trueos_cabi_env_current_dir(nil, 0))
	if length <= 0 do return "", false
	data := make([]u8, length, allocator)
	got := int(trueos_cabi_env_current_dir(raw_data(data), uintptr(len(data))))
	if got != length {
		delete(data, allocator)
		return "", false
	}
	return string(data), true
}

getenv :: proc(key: string, allocator: runtime.Allocator) -> (string, bool) {
	length := int(trueos_cabi_env_get_v1(raw_data(key), uintptr(len(key)), nil, 0))
	if length < 0 do return "", false
	data := make([]u8, length, allocator)
	got := int(trueos_cabi_env_get_v1(raw_data(key), uintptr(len(key)), raw_data(data), uintptr(len(data))))
	if got != length {
		delete(data, allocator)
		return "", false
	}
	return string(data), true
}

sys_alloc :: proc(size, alignment: uintptr) -> rawptr { return sys_alloc_aligned(size, alignment) }
sys_free :: proc(ptr: rawptr) { if ptr != nil do sys_dealloc(ptr) }
