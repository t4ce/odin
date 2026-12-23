#+build linux
package checker

// The sandbox on Linux: paths are opened component by component from each root's
// directory handle (openat2 RESOLVE_BENEATH when available), so no symlink or
// `..` leads outside the roots. See confine.odin.

import "core:slice"
import "core:strings"
import "core:sync"
import "core:sys/linux"
import "core:sys/posix"

// Uses the imports when CONFINE leaves out the rest of the file (for -vet).
_ :: slice.sort_by
_ :: strings.index_byte
_ :: sync.Mutex
_ :: linux.Fd
_ :: posix.FD

when CONFINE {
	ConfineHandle :: linux.Fd
	CONFINE_NO_HANDLE :: ConfineHandle(-1)

	@(private = "file")
	ConfineRoot :: struct {
		spelled: string,
		real:    string,
		handle:  ConfineHandle,
		sandbox: bool,
	}

	@(private = "file")
	confine_roots: [dynamic]ConfineRoot
	@(private = "file")
	confine_fast_off: bool

	confine_active :: proc() -> bool {
		return len(confine_roots) > 0
	}

	@(private = "file")
	confine__collapse :: proc(path: string) -> string {
		data := ([^]byte)(raw_data(path))[:len(path)]
		w := 0
		for c in data {
			if c == '/' && w > 0 && data[w - 1] == '/' {
				continue
			}
			data[w] = c
			w += 1
		}
		return string(data[:w])
	}

	@(private = "file")
	confine__normalize :: proc(path: string) -> string {
		// Dot components must be resolved after symlinks.
		p := confine__collapse(strings.clone(path, heap_allocator()))
		end := len(p)
		for end > 1 && p[end - 1] == '/' && !(end == 3 && p[1] == ':') {
			end -= 1
		}
		return p[:end]
	}

	@(private = "file")
	confine__prefix :: proc(path, root: string) -> bool {
		if len(root) == 0 || !strings.has_prefix(path, root) {
			return false
		}
		return(
			len(path) == len(root) ||
			root[len(root) - 1] == '/' ||
			path[len(root)] == '/' \
		)
	}

	@(private = "file")
	confine__find_root :: proc(path: string, scope: int, matched: ^int) -> int {
		best := -1
		matched^ = 0
		for r, i in confine_roots {
			if scope != CONFINE_ANY && !r.sandbox && i != scope {
				continue
			}
			if confine__prefix(path, r.spelled) &&
			   (best < 0 || len(r.spelled) > matched^) {
				best = i
				matched^ = len(r.spelled)
			}
			if confine__prefix(path, r.real) && (best < 0 || len(r.real) > matched^) {
				best = i
				matched^ = len(r.real)
			}
		}
		return best
	}

	confine_collection_scope :: proc(dir: string) -> int {
		n := confine__normalize(dir)
		defer delete(n, heap_allocator())
		for r, i in confine_roots {
			if !r.sandbox && (r.spelled == n || r.real == n) {
				return i
			}
		}
		return CONFINE_SANDBOX
	}

	confine_scope_of :: proc(dir: string) -> int {
		n := confine__normalize(dir)
		defer delete(n, heap_allocator())
		best := CONFINE_SANDBOX
		best_len := 0
		for r, i in confine_roots {
			if r.sandbox {
				continue
			}
			if confine__prefix(n, r.spelled) && len(r.spelled) > best_len {
				best = i
				best_len = len(r.spelled)
			}
			if confine__prefix(n, r.real) && len(r.real) > best_len {
				best = i
				best_len = len(r.real)
			}
		}
		return best
	}

	confine_close :: proc(h: ConfineHandle) {
		if h != CONFINE_NO_HANDLE {
			linux.close(h)
		}
	}

	@(private = "file")
	confine__errno :: proc(e: linux.Errno) -> ConfineResult {
		#partial switch e {
		case .ENOENT, .ENOTDIR:
			return Confine_NotExists
		case .EACCES, .EPERM:
			return Confine_Permission
		}
		return Confine_Invalid
	}

	@(private = "file")
	confine__classify :: proc(fd: ConfineHandle, is_dir: ^bool) -> ConfineResult {
		st: linux.Stat
		if linux.fstat(fd, &st) != .NONE {
			return Confine_Invalid
		}
		if linux.S_ISDIR(st.mode) {
			is_dir^ = true
			return Confine_Ok
		}
		if linux.S_ISREG(st.mode) {
			is_dir^ = false
			return Confine_Ok
		}
		return Confine_Invalid
	}

	@(private = "file")
	confine_open_direct :: proc(
		path: string,
		out: ^ConfineHandle,
		is_dir: ^bool,
	) -> ConfineResult {
		ha := heap_allocator()
		c := strings.clone_to_cstring(path, ha)
		defer delete(c, ha)

		fd, err := linux.open(c, {.NONBLOCK, .CLOEXEC})
		if err != .NONE {
			return confine__errno(err)
		}
		r := confine__classify(fd, is_dir)
		if r != Confine_Ok {
			confine_close(fd)
			return r
		}
		out^ = fd
		return Confine_Ok
	}

	@(private = "file")
	confine__step :: proc(
		dir: ConfineHandle,
		name: string,
		more: bool,
		out: ^ConfineHandle,
		kind: ^ConfineKind,
		target: ^string,
	) -> ConfineResult {
		assert(
			len(name) > 0 &&
			name != "." &&
			name != ".." &&
			strings.index_byte(name, '/') < 0,
		)
		ha := heap_allocator()
		c := strings.clone_to_cstring(name, ha)
		defer delete(c, ha)
		flags := linux.Open_Flags{.NOFOLLOW, .NONBLOCK, .CLOEXEC}
		if more {
			flags += {.DIRECTORY}
		}
		fd, err := linux.openat(dir, c, flags)
		if err != .NONE {
			buf: [4096]byte
			n, link_err := linux.readlinkat(dir, c, buf[:])
			if link_err == .NONE {
				if n == 0 || n >= len(buf) {
					return Confine_Invalid
				}
				target^ = strings.clone(string(buf[:n]), ha)
				kind^ = ConfineKind_Link
				return Confine_Ok
			}
			return confine__errno(err)
		}
		is_dir: bool
		r := confine__classify(fd, &is_dir)
		if r != Confine_Ok {
			confine_close(fd)
			return r
		}
		kind^ = is_dir ? ConfineKind_Dir : ConfineKind_File
		out^ = fd
		return Confine_Ok
	}

	@(private = "file")
	confine__reopen :: proc(
		dir: ConfineHandle,
		out: ^ConfineHandle,
	) -> ConfineResult {
		fd, err := linux.openat(dir, ".", {.DIRECTORY, .CLOEXEC})
		if err != .NONE {
			return confine__errno(err)
		}
		out^ = fd
		return Confine_Ok
	}

	@(private = "file")
	confine__fast :: proc(
		root: ConfineHandle,
		rest: string,
		out: ^ConfineHandle,
		is_dir: ^bool,
		res: ^ConfineResult,
	) -> bool {
		if sync.atomic_load_explicit(&confine_fast_off, .Relaxed) {
			return false
		}
		rest := strings.trim_left(rest, "/")
		ha := heap_allocator()
		c := strings.clone_to_cstring(len(rest) > 0 ? rest : ".", ha)
		defer delete(c, ha)

		RESOLVE_NO_MAGICLINKS :: 0x02
		RESOLVE_BENEATH :: 0x08
		flags := linux.Open_Flags{.NONBLOCK, .CLOEXEC}
		how := struct {
			flags:   u64,
			mode:    u64,
			resolve: u64,
		} {
			flags   = u64(transmute(u32)flags),
			resolve = RESOLVE_BENEATH | RESOLVE_NO_MAGICLINKS,
		}
		fd := linux.syscall(
			linux.SYS_openat2,
			root,
			transmute(uintptr)c,
			&how,
			size_of(how),
		)
		if fd < 0 {
			#partial switch linux.Errno(-fd) {
			case .ENOENT, .ENOTDIR:
				res^ = Confine_NotExists
				return true
			case .EACCES:
				res^ = Confine_Permission
				return true
			case .ENOSYS, .EPERM:
				sync.atomic_store_explicit(&confine_fast_off, true, .Relaxed)
			}
			return false
		}
		h := ConfineHandle(fd)
		res^ = confine__classify(h, is_dir)
		if res^ != Confine_Ok {
			confine_close(h)
			return true
		}
		out^ = h
		return true
	}

	@(private = "file")
	confine__open_root :: proc(dir: string, real: ^string) -> ConfineHandle {
		ha := heap_allocator()
		c := strings.clone_to_cstring(dir, ha)
		defer delete(c, ha)
		fd, err := linux.open(c, {.DIRECTORY, .CLOEXEC})
		if err != .NONE {
			return CONFINE_NO_HANDLE
		}
		if r := posix.realpath(c); r != nil {
			defer posix.free(r)
			real^ = confine__normalize(string(r))
		}
		return fd
	}

	confine_identity :: proc(h: ConfineHandle) -> (dev, ino: u64, ok: bool) {
		st: linux.Stat
		if linux.fstat(h, &st) != .NONE {
			return
		}
		return u64(st.dev), u64(st.ino), true
	}

	confine_size :: proc(h: ConfineHandle) -> i64 {
		st: linux.Stat
		if linux.fstat(h, &st) != .NONE {
			return -1
		}
		return i64(st.size)
	}

	confine_read :: proc(
		h: ConfineHandle,
		data: [^]u8,
		size: int,
		got: ^int,
	) -> bool {
		got^ = 0
		for got^ < size {
			n, err := linux.read(h, data[got^:size])
			if err == .EINTR {
				continue
			}
			if err != .NONE {
				return false
			}
			if n == 0 {
				break
			}
			got^ += n
		}
		return true
	}

	// Scope indices remain valid until teardown. Register all roots before checking paths.
	confine_add_root :: proc(dir: string, sandbox: bool) -> bool {
		if !strings.has_prefix(dir, "/") || strings.index_byte(dir, 0) >= 0 {
			return false
		}
		root := ConfineRoot {
			spelled = confine__normalize(dir),
			sandbox = sandbox,
		}
		root.handle = confine__open_root(root.spelled, &root.real)
		if root.handle == CONFINE_NO_HANDLE {
			delete(root.spelled, heap_allocator())
			return false
		}
		if len(root.real) == 0 {
			root.real = root.spelled
		}
		if confine_roots == nil {
			confine_roots = make([dynamic]ConfineRoot, 0, 0, heap_allocator())
		}
		append(&confine_roots, root)
		return true
	}

	confine_clear_roots :: proc() {
		ha := heap_allocator()
		for r in confine_roots {
			confine_close(r.handle)
			if raw_data(r.real) != raw_data(r.spelled) {
				delete(r.real, ha)
			}
			delete(r.spelled, ha)
		}
		delete(confine_roots)
		confine_roots = nil
	}

	@(private = "file")
	confine__walk :: proc(
		path: string,
		scope: int,
		out: ^ConfineHandle,
		is_dir: ^bool,
	) -> ConfineResult {
		ha := heap_allocator()
		cur := strings.clone(path, ha)
		defer {delete(cur, ha)}
		stack := make([dynamic]ConfineHandle, 0, 16, ha)
		defer delete(stack)
		links, restarts := 0, 0

		for {
			matched: int
			ri := confine__find_root(cur, scope, &matched)
			if ri < 0 {
				return Confine_Outside
			}
			root := confine_roots[ri]
			todo := cur[matched:]
			res: ConfineResult
			if confine__fast(root.handle, todo, out, is_dir, &res) {
				return res
			}

			append(&stack, root.handle)
			next: string
			for {
				todo = strings.trim_left(todo, "/")
				if len(todo) == 0 {
					if len(stack) == 1 {
						res = confine__reopen(stack[0], out)
					} else {
						out^ = pop(&stack)
						res = Confine_Ok
					}
					is_dir^ = res == Confine_Ok
					break
				}
				n := strings.index_byte(todo, '/')
				if n < 0 {
					n = len(todo)
				}
				comp := todo[:n]
				todo = todo[n:]
				if comp == "." {
					continue
				}
				if comp == ".." {
					if len(stack) > 1 {
						confine_close(pop(&stack))
						continue
					}
					up := confine__parent(root.real)
					if len(up) == 0 {
						res = Confine_Outside
						break
					}
					sep := strings.has_suffix(up, "/") ? "" : "/"
					next = confine__collapse(
						strings.concatenate({up, sep, strings.trim_left(todo, "/")}, ha),
					)
					break
				}
				h := CONFINE_NO_HANDLE
				kind := ConfineKind_File
				target: string
				res = confine__step(
					stack[len(stack) - 1],
					comp,
					len(todo) > 0,
					&h,
					&kind,
					&target,
				)
				if res != Confine_Ok {
					break
				}
				if kind == ConfineKind_Link {
					links += 1
					if links > 40 {
						delete(target, ha)
						res = Confine_Invalid
						break
					}
					todo = strings.trim_left(todo, "/")
					joined := target
					if len(todo) > 0 {
						joined = strings.concatenate({target, "/", todo}, ha)
						delete(target, ha)
					}
					joined = confine__collapse(joined)
					if strings.has_prefix(joined, "/") {
						next = joined
						break
					}
					delete(cur, ha)
					cur = joined
					todo = cur
					continue
				}
				if kind == ConfineKind_Dir {
					append(&stack, h)
					continue
				}
				if len(todo) > 0 {
					confine_close(h)
					res = Confine_NotExists
					break
				}
				out^ = h
				is_dir^ = false
				res = Confine_Ok
				break
			}
			for h in stack[1:] {
				confine_close(h)
			}
			clear(&stack)
			if len(next) == 0 {
				return res
			}
			delete(cur, ha)
			cur = next
			restarts += 1
			if restarts > 40 {
				return Confine_Invalid
			}
		}

		confine__parent :: proc(s: string) -> string {
			end := len(s)
			for end > 1 && s[end - 1] == '/' {
				end -= 1
			}
			s := s[:end]
			i := strings.last_index_byte(s, '/') + 1
			if i > 1 && !(i == 3 && s[1] == ':') {
				i -= 1
			}
			return i == len(s) ? "" : s[:i]
		}
	}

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
		if !confine_active() {
			return confine_open_direct(path, out, is_dir)
		}
		p := confine__normalize(path)
		defer delete(p, heap_allocator())
		return confine__walk(p, scope, out, is_dir)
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
		path := strings.trim_right(path, "/")
		if len(path) == 0 {
			return ReadDirectory_InvalidPath
		}
		h := CONFINE_NO_HANDLE
		is_dir: bool
		switch confine_open(path, CONFINE_ANY, &h, &is_dir) {
		case Confine_Ok:
		case Confine_NotExists:
			return ReadDirectory_NotExists
		case Confine_Outside:
			return ReadDirectory_Outside
		case Confine_Permission:
			return ReadDirectory_Permission
		case Confine_Invalid:
			return ReadDirectory_InvalidPath
		}
		if !is_dir {
			confine_close(h)
			return ReadDirectory_NotDir
		}
		dir := posix.fdopendir(posix.FD(h))
		if dir == nil {
			confine_close(h)
			return ReadDirectory_Unknown
		}
		defer posix.closedir(dir)
		dfd := ConfineHandle(posix.dirfd(dir))

		a := heap_allocator()
		fi^ = make([dynamic]FileInfo, 0, 100, a)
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
			filepath := strings.concatenate({path, "/", name}, a)
			st: linux.Stat
			if linux.fstatat(dfd, entry_name, &st, {.SYMLINK_NOFOLLOW}) != .NONE {
				delete(filepath, a)
				continue
			}
			size := i64(st.size)
			entry_is_dir := linux.S_ISDIR(st.mode)
			if linux.S_ISLNK(st.mode) {
				eh := CONFINE_NO_HANDLE
				e_dir: bool
				er := confine_open(filepath, CONFINE_ANY, &eh, &e_dir)
				if er == Confine_NotExists {
					delete(filepath, a)
					continue
				}
				entry_is_dir = false
				size = 0
				if er == Confine_Ok {
					entry_is_dir = e_dir
					size = confine_size(eh)
					confine_close(eh)
				}
			}
			append(
				fi,
				FileInfo {
					name = strings.clone(name, a),
					fullpath = filepath,
					size = size,
					is_dir = entry_is_dir,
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
