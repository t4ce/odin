package checker

// No sandbox: paths go straight to host.api. -sandbox-root is refused (see
// path_init_sandbox), so confine_active is always false. See confine.odin.

import "../host"
import "core:slice"
import "core:strings"

// Uses the imports when CONFINE leaves out the rest of the file (for -vet).
_ :: host.File
_ :: slice.sort_by
_ :: strings.index_byte

when !CONFINE {
	ConfineHandle :: host.File
	CONFINE_NO_HANDLE :: ConfineHandle(max(uintptr))

	confine_active :: proc() -> bool {
		return false
	}

	confine_collection_scope :: proc(dir: string) -> int {
		return CONFINE_SANDBOX
	}

	confine_scope_of :: proc(dir: string) -> int {
		return CONFINE_SANDBOX
	}

	confine_close :: proc(h: ConfineHandle) {
		if h != CONFINE_NO_HANDLE {
			host.api->file_close(h)
		}
	}

	confine_identity :: proc(h: ConfineHandle) -> (dev, ino: u64, ok: bool) {
		return host.api->file_identity(h)
	}

	confine_size :: proc(h: ConfineHandle) -> i64 {
		return host.api->file_size(h)
	}

	confine_read :: proc(
		h: ConfineHandle,
		data: [^]u8,
		size: int,
		got: ^int,
	) -> bool {
		ok: bool
		got^, ok = host.api->file_read(h, data[:size])
		return ok
	}

	confine_add_root :: proc(dir: string, sandbox: bool) -> bool {
		return false
	}

	confine_clear_roots :: proc() {}

	confine_open :: proc(
		path: string,
		scope: int,
		out: ^ConfineHandle,
		is_dir: ^bool,
	) -> ConfineResult {
		out^ = CONFINE_NO_HANDLE
		is_dir^ = false
		if strings.index_byte(path, 0) >= 0 {
			return Confine_Invalid
		}
		f, dir, err := host.api->file_open(path)
		#partial switch err {
		case .None:
			out^ = f
			is_dir^ = dir
			return Confine_Ok
		case .Not_Exists:
			return Confine_NotExists
		case .Permission:
			return Confine_Permission
		}
		return Confine_Invalid
	}

	confine_probe :: proc(
		path: string,
		scope: int,
		is_dir: ^bool,
	) -> ConfineResult {
		h: ConfineHandle
		r := confine_open(path, scope, &h, is_dir)
		confine_close(h)
		return r
	}

	confine_read_directory :: proc(
		path: string,
		fi: ^[dynamic]FileInfo,
	) -> ReadDirectoryError {
		assert(fi != nil && fi^ == nil)
		dir := strings.trim_right(path, "/")
		if len(dir) == 0 {
			return ReadDirectory_InvalidPath
		}
		a := heap_allocator()
		entries, err := host.api->dir_read(dir, a)
		defer delete(entries, a)
		switch err {
		case .None:
		case .Not_Exists:
			return ReadDirectory_NotExists
		case .Not_Dir:
			return ReadDirectory_NotDir
		case .Permission:
			return ReadDirectory_Permission
		case .Invalid:
			return ReadDirectory_InvalidPath
		case .Unknown:
			return ReadDirectory_Unknown
		}

		fi^ = make([dynamic]FileInfo, 0, max(len(entries), 1), a)
		for e in entries {
			append(
				fi,
				FileInfo {
					name = e.name,
					fullpath = strings.concatenate({dir, "/", e.name}, a),
					size = e.size,
					is_dir = e.is_dir,
				},
			)
		}
		if len(fi^) == 0 {
			return ReadDirectory_Empty
		}
		slice.sort_by(fi^[:], proc(x, y: FileInfo) -> bool {return x.name < y.name})
		return ReadDirectory_None
	}

	confine_free_directory :: proc(fi: ^[dynamic]FileInfo) {
		a := heap_allocator()
		for entry in fi^ {
			delete(entry.name, a)
			delete(entry.fullpath, a)
		}
		delete(fi^)
		fi^ = nil
	}
}
