package checker

// No sandbox: paths go straight to host.api. -sandbox-root is refused (see
// path_init_sandbox), so confine_active is always false. See confine.odin.

import "../host"
import "core:slice"
import "core:strings"

// Uses the imports when CONFINE leaves out the rest of the file (for -vet).
_ :: slice.sort_by
_ :: strings.index_byte

when !CONFINE {
	// The unsandboxed checker still scopes calls as open/read/close, while the
	// host contract has no descriptor concept. This token carries the native
	// metadata and, when read, the complete file bytes returned by one host call.
	@(private = "file")
	Open_File :: struct {
		path:    string,
		stat:    host.Stat,
		data:    []u8,
		loaded:  bool,
		allocator: Allocator,
	}

	ConfineHandle :: ^Open_File
	CONFINE_NO_HANDLE: ConfineHandle = nil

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
		if h != nil {
			delete(h.data, h.allocator)
			delete(h.path, h.allocator)
			free(h, h.allocator)
		}
	}

	confine_identity :: proc(h: ConfineHandle) -> (dev, ino: u64, ok: bool) {
		if h == nil do return 0, 0, false
		return h.stat.identity.domain, h.stat.identity.record, h.stat.has_identity
	}

	confine_size :: proc(h: ConfineHandle) -> i64 {
		if h == nil do return -1
		return h.stat.size
	}

	confine_read :: proc(
		h: ConfineHandle,
		data: [^]u8,
		size: int,
		got: ^int,
	) -> bool {
		if h == nil || h.stat.is_dir || size < 0 do return false
		if !h.loaded {
			disk, err := host.source_read_file(h.path, h.allocator)
			if err != .None do return false
			h.data = disk
			h.loaded = true
		}
		if size > len(h.data) do return false
		copy(data[:size], h.data[:size])
		got^ = size
		return true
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
		if strings.index_byte(path, 0) >= 0 do return Confine_Invalid
		st, err := host.source_stat(path)
		#partial switch err {
		case .None:
		case .Not_Exists:
			return Confine_NotExists
		case .Permission:
			return Confine_Permission
		case .Not_Dir, .Invalid:
			return Confine_Invalid
		case .Unknown:
			return Confine_Invalid
		}
		a := heap_allocator()
		f := new(Open_File, a)
		f^ = {path = strings.clone(path, a), stat = st, allocator = a}
		out^ = f
		is_dir^ = st.is_dir
		return Confine_Ok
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
		entries, err := host.source_dir_read(dir, a)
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
