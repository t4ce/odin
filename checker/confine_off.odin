package checker

// Compatibility surface for legacy path-only helpers. Package and asset I/O no
// longer passes through this layer; the integration's Source_Provider owns all
// path, symlink, and sandbox policy.

when !CONFINE {
	ConfineHandle :: distinct u8
	CONFINE_NO_HANDLE: ConfineHandle = 0

	confine_active :: proc() -> bool { return false }
	confine_collection_scope :: proc(dir: string) -> int { return CONFINE_SANDBOX }
	confine_scope_of :: proc(dir: string) -> int { return CONFINE_SANDBOX }
	confine_close :: proc(h: ConfineHandle) {}
	confine_identity :: proc(h: ConfineHandle) -> (dev, ino: u64, ok: bool) { return 0, 0, false }
	confine_size :: proc(h: ConfineHandle) -> i64 { return -1 }
	confine_read :: proc(h: ConfineHandle, data: [^]u8, size: int, got: ^int) -> bool { return false }
	confine_add_root :: proc(dir: string, sandbox: bool) -> bool { return false }
	confine_clear_roots :: proc() {}
	confine_open :: proc(path: string, scope: int, out: ^ConfineHandle, is_dir: ^bool) -> ConfineResult {
		out^ = CONFINE_NO_HANDLE
		is_dir^ = false
		return Confine_NotExists
	}
	confine_probe :: proc(path: string, scope: int, is_dir: ^bool) -> ConfineResult {
		is_dir^ = false
		return Confine_NotExists
	}
	confine_read_directory :: proc(path: string, fi: ^[dynamic]FileInfo) -> ReadDirectoryError {
		return ReadDirectory_NotExists
	}
	confine_free_directory :: proc(fi: ^[dynamic]FileInfo) { delete(fi^) }
}
