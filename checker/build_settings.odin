package checker

import "../host"
import "core:fmt"
import "core:path/slashpath"
import "core:strings"

get_analysis_flag_from_name :: proc(name: string) -> u64 {
	if name == "escape" {
		return AnalysisFlag_Escape
	} else if name == "atomic" {
		return AnalysisFlag_Atomic
	}
	return AnalysisFlag_NONE
}

get_vet_flag_from_name :: proc(name: string) -> u64 {
	if name == "unused" {return VetFlag_Unused
	} else if name == "unused-variables" {return VetFlag_UnusedVariables
	} else if name == "unused-imports" {return VetFlag_UnusedImports
	} else if name == "shadowing" {return VetFlag_Shadowing
	} else if name == "using-stmt" {return VetFlag_UsingStmt
	} else if name == "using-param" {return VetFlag_UsingParam
	} else if name == "style" {return VetFlag_Style
	} else if name == "semicolon" {return VetFlag_Semicolon
	} else if name == "deprecated" {return VetFlag_Deprecated
	} else if name == "cast" {return VetFlag_Cast
	} else if name == "tabs" {return VetFlag_Tabs
	} else if name == "unused-procedures" {return VetFlag_UnusedProcedures
	} else if name == "explicit-allocators" {return VetFlag_ExplicitAllocators
	} else if name == "when-shadowing" {return VetFlag_WhenShadowing
	} else if name == "nil-deref" {return VetFlag_NilDeref
	} else if name == "uninitialized" {return VetFlag_Uninitialized
	} else if name == "atomic-access" {return VetFlag_AtomicAccess}
	return VetFlag_NONE
}

get_feature_flag_from_name :: proc(name: string) -> u64 {
	if name == "dynamic-literals" {return OptInFeatureFlag_DynamicLiterals}
	if name ==
	   "integer-division-by-zero:trap" {return OptInFeatureFlag_IntegerDivisionByZero_Trap}
	if name ==
	   "integer-division-by-zero:zero" {return OptInFeatureFlag_IntegerDivisionByZero_Zero}
	if name ==
	   "integer-division-by-zero:self" {return OptInFeatureFlag_IntegerDivisionByZero_Self}
	if name ==
	   "integer-division-by-zero:all-bits" {return OptInFeatureFlag_IntegerDivisionByZero_AllBits}
	if name == "using-stmt" {return OptInFeatureFlag_UsingStmt}
	if name == "force-type-assert" {return OptInFeatureFlag_ForceTypeAssert}

	if name == "global-context" {return OptInFeatureFlag_GlobalContext}
	return OptInFeatureFlag_NONE
}

IS_ODIN_DEBUG :: proc() -> bool {return build_context.ODIN_DEBUG}

global_warnings_as_errors :: proc() -> bool {return(
		build_context.warnings_as_errors \
	)}

global_ignore_warnings :: proc() -> bool {return build_context.ignore_warnings}

MAX_ERROR_COLLECTOR_COUNT :: proc() -> int {
	if build_context.max_error_count <= 0 {
		return DEFAULT_MAX_ERROR_COLLECTOR_COUNT
	}
	return build_context.max_error_count
}

get_target_os_from_string :: proc(
	str: string,
	subtarget_: ^Subtarget = nil,
	subtarget_str: ^string = nil,
) -> TargetOsKind {
	os_name := str
	subtarget: string
	if i := strings.index_byte(str, ':'); i >= 0 {
		os_name = str[:i]
		subtarget = str[i + 1:]
	}

	kind := TargetOs_Invalid
	for i in 0 ..< int(TargetOs_COUNT) {
		if eq_ignore_case(target_os_names[i], os_name) {
			kind = TargetOsKind(i)
			break
		}
	}

	if subtarget_str != nil {subtarget_str^ = subtarget}

	if subtarget_ != nil {
		if len(subtarget) != 0 {
			subtarget_^ = Subtarget_Invalid

			if eq_ignore_case(subtarget, "generic") ||
			   eq_ignore_case(subtarget, "default") {
				subtarget_^ = Subtarget_Default
			} else {
				for i in 1 ..< int(Subtarget_COUNT) {
					if eq_ignore_case(subtarget_strings[i], subtarget) {
						subtarget_^ = Subtarget(i)
						break
					}
				}
			}
		} else {
			subtarget_^ = Subtarget_Default
		}
	}

	return kind

	eq_ignore_case :: proc(a, b: string) -> bool {
		if len(a) != len(b) {return false}
		for i in 0 ..< len(a) {
			x, y := a[i], b[i]
			if 'A' <= x && x <= 'Z' {x += 'a' - 'A'}
			if 'A' <= y && y <= 'Z' {y += 'a' - 'A'}
			if x != y {return false}
		}
		return true
	}
}

get_target_arch_from_string :: proc(str: string) -> TargetArchKind {
	for i in 0 ..< int(TargetArch_COUNT) {
		if eq_ignore_case(target_arch_names[i], str) {
			return TargetArchKind(i)
		}
	}
	return TargetArch_Invalid

	eq_ignore_case :: proc(a, b: string) -> bool {
		if len(a) != len(b) {return false}
		for i in 0 ..< len(a) {
			x, y := a[i], b[i]
			if 'A' <= x && x <= 'Z' {x += 'a' - 'A'}
			if 'A' <= y && y <= 'Z' {y += 'a' - 'A'}
			if x != y {return false}
		}
		return true
	}
}

is_excluded_target_filename :: proc(name: string) -> bool {
	name := name
	original_name := name
	_ = original_name
	if len(name) != 0 && name[len(name) - 1] != '.' {
		for i := len(name) - 1; i >= 0; i -= 1 {
			if name[i] == '.' {
				name = name[:i]
				break
			}
		}
	}

	if strings.has_prefix(name, ".") {
		// Ignore .*.odin files
		return true
	}

	str1: string
	str2: string
	n := 0

	str1 = name
	n = len(str1)
	for i := len(str1) - 1; i >= 0 && str1[i] != '_'; i -= 1 {
		n -= 1
	}
	str1 = str1[n:]

	str2 = name[:max(n - 1, 0)]
	n = len(str2)
	for i := len(str2) - 1; i >= 0 && str2[i] != '_'; i -= 1 {
		n -= 1
	}
	str2 = str2[n:]

	if str1 == name {
		return false
	}

	os1 := get_target_os_from_string(str1)
	arch1 := get_target_arch_from_string(str1)
	os2 := get_target_os_from_string(str2)
	arch2 := get_target_arch_from_string(str2)

	if os1 != TargetOs_Invalid && arch2 != TargetArch_Invalid {
		return(
			os1 != build_context.metrics.os ||
			arch2 != build_context.metrics.arch \
		)
	} else if arch1 != TargetArch_Invalid && os2 != TargetOs_Invalid {
		return(
			arch1 != build_context.metrics.arch ||
			os2 != build_context.metrics.os \
		)
	} else if os1 != TargetOs_Invalid {
		return os1 != build_context.metrics.os
	} else if arch1 != TargetArch_Invalid {
		return arch1 != build_context.metrics.arch
	}

	return false
}

add_library_collection :: proc(name, path: string) {
	lc := LibraryCollections{name, path}
	append(&library_collections, lc)
}

find_library_collection_path :: proc(name: string, path: ^string) -> bool {
	for lc in library_collections {
		if lc.name == name {
			if path != nil {path^ = lc.path}
			return true
		}
	}
	return false
}

is_arch_wasm :: proc() -> bool {
	#partial switch build_context.metrics.arch {
	case TargetArch_wasm32, TargetArch_wasm64p32:
		return true
	}
	return false
}

is_arch_x86 :: proc() -> bool {
	#partial switch build_context.metrics.arch {
	case TargetArch_i386, TargetArch_amd64:
		return true
	}
	return false
}

@(private = "file")
global_module_path: string
@(private = "file")
global_module_path_set: bool

odin_root_dir :: proc() -> string {
	if global_module_path_set {
		return global_module_path
	}

	a := permanent_allocator()
	found, ok := host.api->getenv("ODIN_ROOT", a)
	if ok {
		path := path_spelled_existing(a, found, nil)
		if len(path) != 0 {
			path, _ = strings.replace_all(path, "\\", "/", a)
			if path[len(path) - 1] != '/' {
				path = strings.concatenate({path, "/"}, a)
			}
		}

		global_module_path = path
		global_module_path_set = true
		return global_module_path
	}
	return internal_odin_root_dir()
}

internal_odin_root_dir :: proc() -> string {
	if global_module_path_set {
		return global_module_path
	}

	path := ODIN_ROOT
	if len(path) > 0 && path[len(path) - 1] != '/' {
		path = strings.concatenate({path, "/"}, permanent_allocator())
	}
	global_module_path = path
	global_module_path_set = true
	return path
}

@(thread_local)
path_to_fullpath_cache: map[string]PathToFullpathResult

path_to_fullpath :: proc(a: Allocator, s: string, ok_: ^bool) -> string {
	cached, found := path_to_fullpath_cache[s]
	if found {
		if ok_ != nil {ok_^ = cached.ok}
		return strings.clone(cached.result, a) or_else ""
	}

	p, p_ok := host.api->realpath(s, heap_allocator())
	defer delete(p, heap_allocator())
	if !p_ok {
		if ok_ != nil {ok_^ = false}

		// Path doesn't exist or is malformed, Windows's `GetFullPathNameW` does not check for
		// existence of the file where `realpath` does, which causes different behaviour between platforms.
		// Two things could be done here:
		// 1. clean the path and resolve it manually, just like the Windows function does,
		//    probably requires porting `filepath.clean` from Odin and doing some more processing.
		// 2. just return a copy of the original path.
		//
		// I have opted for 2 because it is much simpler + we already return `ok = false` + further
		// checks and processes will use the path and cause errors (which we want).
		result := strings.clone(s, a) or_else ""

		cached_result: PathToFullpathResult
		cached_result.result =
			strings.clone(result, permanent_allocator()) or_else ""
		cached_result.ok = false
		if path_to_fullpath_cache == nil {
			path_to_fullpath_cache = make(
				map[string]PathToFullpathResult,
				permanent_allocator(),
			)
		}
		path_to_fullpath_cache[strings.clone(s, permanent_allocator()) or_else ""] =
			cached_result

		return result
	}
	if ok_ != nil {ok_^ = true}
	result := strings.clone(string(p), a) or_else ""

	cached_result: PathToFullpathResult
	cached_result.result =
		strings.clone(result, permanent_allocator()) or_else ""
	cached_result.ok = true
	if path_to_fullpath_cache == nil {
		path_to_fullpath_cache = make(
			map[string]PathToFullpathResult,
			permanent_allocator(),
		)
	}
	path_to_fullpath_cache[strings.clone(s, permanent_allocator()) or_else ""] =
		cached_result

	return result
}

path_spelled_existing :: proc(
	a: Allocator,
	path: string,
	ok_: ^bool,
) -> string {
	res: string
	if len(path) != 0 {
		absolute := path
		owned_absolute: string
		defer delete(owned_absolute, heap_allocator())
		if path[0] != '/' {
			cwd, cwd_ok := host.api->cwd(heap_allocator())
			if cwd_ok && len(cwd) != 0 {
				defer delete(cwd, heap_allocator())
				sep := "" if cwd[len(cwd) - 1] == '/' else "/"
				owned_absolute = strings.concatenate(
					{cwd, sep, path},
					heap_allocator(),
				)
				absolute = owned_absolute
			} else {
				absolute = ""
			}
		}
		if len(absolute) != 0 {
			res = slashpath.clean(absolute, a)
		}
	}
	if ok_ != nil {
		_, stat_err := host.api->stat(res)
		ok_^ = len(res) > 0 && stat_err == .None
	}
	return res
}

get_fullpath_relative :: proc(
	a: Allocator,
	base_dir, path: string,
	ok_: ^bool,
) -> string {
	str := make([]u8, len(base_dir) + 1 + len(path) + 1, heap_allocator())
	defer delete(str)

	i := 0
	copy(str[i:], base_dir); i += len(base_dir)
	copy(str[i:], "/"); i += 1
	copy(str[i:], path); i += len(path)
	str[i] = 0

	// IMPORTANT NOTE(bill): Remove trailing path separators
	// this is required to make sure there is a conventional
	// notation for the path
	for ; i > 0; i -= 1 {
		c := str[i - 1]
		if c != '/' && c != '\\' {
			break
		}
	}

	res := string(str[:i])
	return path_spelled_existing(a, res, ok_)
}

get_fullpath_base_collection :: proc(
	a: Allocator,
	path: string,
	ok_: ^bool,
) -> string {
	module_dir := odin_root_dir()

	base := "base/"

	str_len := len(module_dir) + len(base) + len(path)
	str := make([]u8, str_len + 1, heap_allocator())
	defer delete(str)

	i := 0
	copy(str[i:], module_dir); i += len(module_dir)
	copy(str[i:], base); i += len(base)
	copy(str[i:], path); i += len(path)
	str[i] = 0

	res := string(str[:i])
	return path_spelled_existing(a, res, ok_)
}

get_fullpath_core_collection :: proc(
	a: Allocator,
	path: string,
	ok_: ^bool,
) -> string {
	module_dir := odin_root_dir()

	core := "core/"

	str_len := len(module_dir) + len(core) + len(path)
	str := make([]u8, str_len + 1, heap_allocator())
	defer delete(str)

	i := 0
	copy(str[i:], module_dir); i += len(module_dir)
	copy(str[i:], core); i += len(core)
	copy(str[i:], path); i += len(path)
	str[i] = 0

	res := string(str[:i])
	return path_spelled_existing(a, res, ok_)
}

show_error_line :: proc() -> bool {return(
		!build_context.hide_error_line &&
		!build_context.json_errors \
	)}

terse_errors :: proc() -> bool {return build_context.terse_errors}

json_errors :: proc() -> bool {return build_context.json_errors}

has_ansi_terminal_colours :: proc() -> bool {return(
		build_context.has_ansi_terminal_colours &&
		!json_errors() \
	)}

init_android_values :: proc(with_sdk: bool) {
	bc := &build_context
	{ 	// Android SDK/API Level
		default_level := "34"
		if !bc.minimum_os_version_string_given {
			bc.minimum_os_version_string = default_level
		}
		level: BigInt
		success := false
		big_int_from_string(&level, bc.minimum_os_version_string, &success)
		if !success {
			host.eprintf(
				"Warning: Invalid -minimum-os-version:%s for -subtarget:Android, defaulting to %s\n",
				bc.minimum_os_version_string,
				default_level,
			)
			bc.minimum_os_version_string = default_level
			big_int_from_string(&level, bc.minimum_os_version_string, &success)
			assert(success)
		}

		new_level := big_int_to_i64(&level)

		if new_level >= 29 {
			bc.ODIN_ANDROID_API_LEVEL = i32(new_level)
		} else if new_level >= 21 {
			// NOTE(bill): Android's runtime uses `@(thread_local)`
			// LLVM-C cannot select emulated TLS, and Android only loads ELF TLS from API level 29 (Android 10).
			host.eprintf(
				"Error: -subtarget:android requires -minimum-os-version:29 or higher, got %s\n",
				bc.minimum_os_version_string,
			)
			host.eprintf(
				"\tOdin uses ELF thread-local storage, which Android supports from API level 29\n",
			)
			host.api->exit(1)
		} else {
			host.eprintf(
				"Warning: Invalid -minimum-os-version:%s for -subtarget:Android, defaulting to %s\n",
				bc.minimum_os_version_string,
				default_level,
			)
			bc.ODIN_ANDROID_API_LEVEL = 34
		}
	}
	ndk, _ := host.api->getenv("ODIN_ANDROID_NDK", permanent_allocator())
	bc.ODIN_ANDROID_NDK = normalize(ndk)
	ndk_toolchain, _ := host.api->getenv(
		"ODIN_ANDROID_NDK_TOOLCHAIN",
		permanent_allocator(),
	)
	bc.ODIN_ANDROID_NDK_TOOLCHAIN = normalize(ndk_toolchain)
	sdk, _ := host.api->getenv("ODIN_ANDROID_SDK", permanent_allocator())
	bc.ODIN_ANDROID_SDK = normalize(sdk)

	if len(bc.ODIN_ANDROID_NDK) != 0 && len(bc.ODIN_ANDROID_NDK_TOOLCHAIN) == 0 {
		// NOTE(bill): The NDK's host tools are always in a directory named for x86_64. On macOS they are
		// universal binaries that run on Apple Silicon too.
		ndk_host := "linux-x86_64"
		bc.ODIN_ANDROID_NDK_TOOLCHAIN = strings.concatenate(
			{bc.ODIN_ANDROID_NDK, "toolchains/llvm/prebuilt/", ndk_host},
			temporary_allocator(),
		)

		bc.ODIN_ANDROID_NDK_TOOLCHAIN = normalize(bc.ODIN_ANDROID_NDK_TOOLCHAIN)
	}

	if len(bc.ODIN_ANDROID_NDK) == 0 && !with_sdk {
		host.eprintf("Error: ODIN_ANDROID_NDK not set\n")
		host.api->exit(1)
	}

	if len(bc.ODIN_ANDROID_NDK_TOOLCHAIN) == 0 && !with_sdk {
		host.eprintf("Error: ODIN_ANDROID_NDK not set\n")
		host.api->exit(1)
	}

	#partial switch bc.metrics.arch {
	case TargetArch_arm64:
		bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB = "aarch64-linux-android"
	case TargetArch_arm32:
		bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB = "arm-linux-androideabi"
	case TargetArch_amd64:
		bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB = "x86_64-linux-android"
	case TargetArch_i386:
		bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB = "i686-linux-android"
	}

	buf := fmt.aprintf(
		"%d/",
		bc.ODIN_ANDROID_API_LEVEL,
		allocator = temporary_allocator(),
	)
	bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB_LEVEL = strings.concatenate(
		{bc.ODIN_ANDROID_NDK_TOOLCHAIN_LIB, buf},
		permanent_allocator(),
	)

	bc.ODIN_ANDROID_NDK_TOOLCHAIN_SYSROOT = strings.concatenate(
		{bc.ODIN_ANDROID_NDK_TOOLCHAIN, "sysroot/"},
		permanent_allocator(),
	)

	if with_sdk {
		if len(bc.ODIN_ANDROID_SDK) == 0 {
			host.eprintf(
				"Error: ODIN_ANDROID_SDK not set, which is required for -build-mode:executable for -subtarget:android",
			)
			host.api->exit(1)
		}
	}

	normalize :: proc(path: string) -> string {
		if len(path) == 0 {return ""}
		sep :=
			"" if path[len(path) - 1] == '/' || path[len(path) - 1] == '\\' else "/"
		s := strings.concatenate({path, sep}, permanent_allocator())
		s, _ = strings.replace_all(s, "\\", "/", permanent_allocator())
		return s
	}
}

has_asm_extension :: proc(path: string) -> bool {
	ext: string
	for i := len(path) - 1; i >= 0; i -= 1 {
		if path[i] == '/' || path[i] == '\\' {break}
		if path[i] == '.' {
			ext = path[i:]
			break
		}
	}
	if ext == ".asm" {
		return true
	} else if ext == ".s" {
		return true
	} else if ext == ".S" {
		return true
	}
	return false
}

path_prefix_map_apply :: proc(path: string) -> string {
	for i := len(build_context.path_prefix_maps) - 1; i >= 0; i -= 1 {
		m := &build_context.path_prefix_maps[i]
		if len(path) < len(m.from) {
			continue
		}
		match := true
		for j in 0 ..< len(m.from) {
			a := path[j]
			b := m.from[j]
			if a != b {
				match = false
				break
			}
		}
		if !match {
			continue
		}
		rest := path[len(m.from):]
		from_ends_in_separator := m.from[len(m.from) - 1] == '/'
		if len(rest) > 0 && rest[0] != '/' && !from_ends_in_separator {
			continue
		}
		to_ends_in_separator :=
			len(m.to) > 0 &&
			(m.to[len(m.to) - 1] == '/' || m.to[len(m.to) - 1] == '\\')
		if len(rest) > 0 &&
		   rest[0] == '/' &&
		   (len(m.to) == 0 || to_ends_in_separator) {
			rest = rest[1:]
		}
		return strings.concatenate({m.to, rest}, permanent_allocator())
	}
	return path
}

// temporary
token_pos_to_string :: proc(pos: TokenPos) -> cstring {
	file := get_file_path_string(pos.file_id)
	#partial switch build_context.ODIN_ERROR_POS_STYLE {
	case ErrorPosStyle_Unix:
		return fmt.caprintf(
			"%s:%d:%d:",
			file,
			pos.line,
			pos.column,
			allocator = temporary_allocator(),
		)
	case:
		return fmt.caprintf(
			"%s(%d:%d)",
			file,
			pos.line,
			pos.column,
			allocator = temporary_allocator(),
		)
	}
}

normalize_minimum_os_version_string :: proc(version: string) -> string {
	assert(len(version) > 0)
	normalized: strings.Builder
	strings.builder_init(&normalized, permanent_allocator())

	granularity := 0
	pos := 0
	for {
		end := pos
		for end < len(version) && version[end] != '.' {end += 1}
		str := version[pos:end]
		pos = min(end + 1, len(version))
		if str == "" {break}
		if granularity > 0 {
			strings.write_string(&normalized, ".")
		}
		strings.write_string(&normalized, str)
		granularity += 1
	}

	for ; granularity < 3; granularity += 1 {
		strings.write_string(&normalized, ".0")
	}

	return strings.to_string(normalized)
}

init_build_context_error_pos_style :: proc() {
	build_context.ODIN_ERROR_POS_STYLE = ErrorPosStyle_Default

	found, ok := host.api->getenv("ODIN_ERROR_POS_STYLE", permanent_allocator())
	if ok {
		kind := ErrorPosStyle_Default
		style := found
		for len(style) > 0 &&
		    (style[len(style) - 1] == ' ' ||
				    style[len(style) - 1] == '\t' ||
				    style[len(style) - 1] == '\n' ||
				    style[len(style) - 1] == '\r') {
			style = style[:len(style) - 1]
		}
		for len(style) > 0 && style[len(style) - 1] == 0 {
			style = style[:len(style) - 1]
		}
		for len(style) > 0 &&
		    (style[0] == ' ' ||
				    style[0] == '\t' ||
				    style[0] == '\n' ||
				    style[0] == '\r') {
			style = style[1:]
		}
		if style == "" || style == "default" || style == "odin" {
			kind = ErrorPosStyle_Default
		} else if style == "unix" ||
		   style == "gcc" ||
		   style == "clang" ||
		   style == "llvm" {
			kind = ErrorPosStyle_Unix
		} else {
			host.eprintf("Invalid ODIN_ERROR_POS_STYLE: got %s\n", style)
			host.eprintf("Valid formats:\n")
			host.eprintf("\t\"default\" or \"odin\"\n")
			host.eprintf("\t\tpath(line:column) message\n")
			host.eprintf("\t\"unix\"\n")
			host.eprintf("\t\tpath:line:column: message\n")
			host.api->exit(1)
		}

		build_context.ODIN_ERROR_POS_STYLE = kind
	}
}

init_build_context :: proc(
	cross_target: ^TargetMetrics,
	subtarget: Subtarget,
) {
	bc := &build_context

	bc.affinity.core_count = host.api->cpu_count()
	bc.affinity.threads_per_core = 1
	bc.affinity.is_accurate = b32(bc.affinity.core_count > 0)
	if !bool(bc.affinity.is_accurate) {bc.affinity.core_count = 1}
	bc.affinity.thread_count = bc.affinity.core_count
	if bc.thread_count == 0 {
		bc.thread_count = max(bc.affinity.thread_count, 1)
	}

	bc.ODIN_VENDOR = "odin"
	bc.ODIN_VERSION = ODIN_VERSION
	bc.ODIN_ROOT = odin_root_dir()

	if bc.max_error_count <= 0 {
		bc.max_error_count = DEFAULT_MAX_ERROR_COLLECTOR_COUNT
	}

	bc.copy_file_contents = true
	metrics := &target_linux_amd64

	if cross_target != nil && metrics != cross_target {
		bc.different_os = cross_target.os != metrics.os
		bc.cross_compiling = true
		metrics = cross_target
	}

	assert(metrics.os != TargetOs_Invalid)
	assert(metrics.arch != TargetArch_Invalid)
	assert(metrics.ptr_size > 1)
	assert(metrics.int_size > 1)
	assert(metrics.max_align > 1)
	assert(metrics.max_simd_align > 1)

	assert(metrics.int_size >= metrics.ptr_size)
	if metrics.int_size > metrics.ptr_size {
		assert(metrics.int_size == 2 * metrics.ptr_size)
	}

	bc.metrics = metrics^

	bc.ODIN_OS = target_os_names[metrics.os]
	bc.ODIN_ARCH = target_arch_names[metrics.arch]
	bc.endian_kind = target_endians[metrics.arch]
	bc.ptr_size = i64(metrics.ptr_size)
	bc.int_size = i64(metrics.int_size)
	bc.max_align = i64(metrics.max_align)
	bc.max_simd_align = i64(metrics.max_simd_align)
	bc.link_flags = " "

	if bc.disable_red_zone {
		if is_arch_wasm() && bc.metrics.os == TargetOs_freestanding {
			host.eprintf("-disable-red-zone is not supported on this target")
			host.api->exit(1)
		}
	}

	// Generic freestanding targets have no process entry. TRUEOS Blueprints do:
	// the loader calls the argv entry selected by the package header.
	trueos := map_get(&bc.defined_values, "TRUEOS") != nil
	if bc.metrics.os == TargetOs_freestanding && !trueos {
		bc.no_entry_point = true
	} else {
		if bc.no_rtti {
			if !bc.bedrock {
				host.eprintf(
					"-no-rtti is only allowed on freestanding targets or '-bedrock'\n",
				)
				host.api->exit(1)
			}
		}
	}

	// Default to subsystem:CONSOLE on Windows targets
	if bc.ODIN_WINDOWS_SUBSYSTEM == Windows_Subsystem_UNKNOWN &&
	   bc.metrics.os == TargetOs_windows {
		bc.ODIN_WINDOWS_SUBSYSTEM = Windows_Subsystem_CONSOLE
	}

	if subtarget == Subtarget_Android {
		#partial switch build_context.build_mode {
		case BuildMode_DynamicLibrary,
		     BuildMode_Object,
		     BuildMode_Assembly,
		     BuildMode_LLVM_IR:
		case:
			if (build_context.command_kind & Command__does_build) != 0 {
				host.eprintf("Unsupported -build-mode for -subtarget:android\n")
				host.eprintf("\tCurrently only supporting: \n")
				// gb_printf_err("\t\texe\n");
				host.eprintf("\t\tshared\n")
				host.eprintf("\t\tobject\n")
				host.eprintf("\t\tassembly\n")
				host.eprintf("\t\tllvm-ir\n")
				host.api->exit(1)
			}
		}
	}

	if metrics.os == TargetOs_darwin {
		#partial switch subtarget {
		case Subtarget_iPhone:
			#partial switch metrics.arch {
			case TargetArch_arm64:
				bc.metrics.target_triplet = "arm64-apple-ios"
			case:
				panic("Unknown architecture for -subtarget:iphone")
			}
		case Subtarget_iPhoneSimulator:
			#partial switch metrics.arch {
			case TargetArch_arm64:
				bc.metrics.target_triplet = "arm64-apple-ios-simulator"
			case TargetArch_amd64:
				bc.metrics.target_triplet = "x86_64-apple-ios-simulator"
			case:
				panic("Unknown architecture for -subtarget:iphonesimulator")
			}
		}
	} else if metrics.os == TargetOs_openbsd {
		// Always use PIC for OpenBSD: it defaults to PIE
		if bc.reloc_mode == RelocMode_Default {
			bc.reloc_mode = RelocMode_PIC
		}
	} else if metrics.arch == TargetArch_riscv64 {
		// NOTE(laytan): didn't seem to work without this.
		if bc.reloc_mode == RelocMode_Default {
			bc.reloc_mode = RelocMode_PIC
		}
	} else if metrics.os == TargetOs_linux && subtarget == Subtarget_Android {
		// NOTE(bill): LLVM-C does not normalize triples, so they need the vendor. Read as `i686-linux-android`,
		// "linux" is the vendor and LLVM does not know it is Android: i386 gets a 4-byte aligned stack
		// and arm64 does not reserve x18, which Android's shadow call stack uses.
		#partial switch metrics.arch {
		case TargetArch_arm64:
			bc.metrics.target_triplet = "aarch64-unknown-linux-android"
			bc.reloc_mode = RelocMode_PIC
		case TargetArch_arm32:
			bc.metrics.target_triplet = "armv7a-unknown-linux-androideabi"
			bc.reloc_mode = RelocMode_PIC
		case TargetArch_amd64:
			bc.metrics.target_triplet = "x86_64-unknown-linux-android"
			bc.reloc_mode = RelocMode_PIC
		case TargetArch_i386:
			bc.metrics.target_triplet = "i686-unknown-linux-android"
			bc.reloc_mode = RelocMode_PIC
		case:
			panic("Unknown architecture for -subtarget:android")
		}
	} else if metrics.os == TargetOs_linux {
		if bc.reloc_mode == RelocMode_Default {
			bc.reloc_mode = RelocMode_PIC
		}
		#partial switch metrics.arch {
		case TargetArch_arm64, TargetArch_amd64:
			bc.no_plt = true
		}
	} else if subtarget == Subtarget_Playdate {
		// Uses generic triplet and arch to avoid issues with the playdates
		// single precision float fpu as well as issues with function lowering
		// when using the thumbv7em triplet.
		bc.metrics.target_triplet = "arm-unknown-unknown-gnueabihf"
		//no-movt required as playdate only handles R_ARM_ABS32 relocations
		playdate_features := "no-movt,armv7e-m,thumb2,m7,fpregs"
		if len(bc.target_features_string) > 0 {
			bc.target_features_string = strings.concatenate(
				{playdate_features, ",", bc.target_features_string},
				permanent_allocator(),
			)
		} else {
			bc.target_features_string = playdate_features
		}
	}

	if metrics.os == TargetOs_windows ||
	   metrics.os == TargetOs_darwin ||
	   metrics.os == TargetOs_linux ||
	   metrics.os == TargetOs_freebsd ||
	   metrics.os == TargetOs_openbsd ||
	   metrics.os == TargetOs_netbsd {
		// -stack-protector is supported
	} else {
		if bc.stack_protector != StackProtector_None {
			host.eprintf("-stack-protector is not supported on this target\n")
			host.api->exit(1)
		}
	}

	if bc.metrics.os == TargetOs_windows {
		#partial switch bc.metrics.arch {
		case TargetArch_amd64:
			bc.link_flags = "/machine:x64 "
		case TargetArch_i386:
			bc.link_flags = "/machine:x86 "
		}
	} else if bc.metrics.os == TargetOs_darwin {
		bc.link_flags = strings.concatenate(
			{"-target ", bc.metrics.target_triplet, " "},
			permanent_allocator(),
		)
	} else if is_arch_wasm() {
		link_flags: strings.Builder
		strings.builder_init(&link_flags, heap_allocator())
		strings.write_string(&link_flags, " ")

		// NOTE(laytan): Put the stack first in the memory,
		// causing a stack overflow to error immediately instead of corrupting globals.
		strings.write_string(&link_flags, "--stack-first ")
		// NOTE(laytan): default stack size is 64KiB, up to a more reasonable 1MiB.
		strings.write_string(&link_flags, "-z stack-size=1048576 ")

		// link_flags = gb_string_appendc(link_flags, "--export-all ");
		// link_flags = gb_string_appendc(link_flags, "--export-table ");
		// if (bc->metrics.arch == TargetArch_wasm64) {
		// 	link_flags = gb_string_appendc(link_flags, "-mwasm64 ");
		// }
		if bc.metrics.os != TargetOs_orca {
			strings.write_string(&link_flags, "--allow-undefined ")
		}
		if bc.no_entry_point || bc.metrics.os == TargetOs_orca {
			strings.write_string(&link_flags, "--no-entry ")
		}
		bc.link_flags = strings.to_string(link_flags)

		// Disallow on wasm
		bc.use_separate_modules = false
	}
	if bc.metrics.arch == TargetArch_riscv64 && bc.cross_compiling {
		bc.link_flags = "-target riscv64 "
	} else {
		// NOTE: for targets other than darwin, we don't specify a `-target` link flag.
		// This is because we don't support cross-linking and clang is better at figuring
		// out what the actual target for linking is,
		// for example, on x86/alpine/musl it HAS to be `x86_64-alpine-linux-musl` to link correctly.
		//
		// Note that codegen will still target the triplet we specify, but the intricate details of
		// a target shouldn't matter as much to codegen (if it does at all) as it does to linking.
	}

	// NOTE: needs to be done after adding the -target flag to the linker flags so the linker
	// does not annoy the user with version warnings.
	if metrics.os == TargetOs_darwin {
		if !bc.minimum_os_version_string_given {
			if subtarget == Subtarget_Default {
				bc.minimum_os_version_string = "11.0.0"
			} else if subtarget == Subtarget_iPhone ||
			   subtarget == Subtarget_iPhoneSimulator {
				// NOTE(harold): We default to 17.4 on iOS because that's when os_sync_wait_on_address was added and
				//               we'd like to avoid any potential App Store issues by using the private ulock_* there.
				bc.minimum_os_version_string = "17.4.0"
			}
		}
		bc.minimum_os_version_string = normalize_minimum_os_version_string(
			bc.minimum_os_version_string,
		)
		if subtarget == Subtarget_iPhoneSimulator {
			// For the iPhoneSimulator subtarget, the version must be between 'ios' and '-simulator'.
			suffix := "-simulator"
			assert(strings.has_suffix(bc.metrics.target_triplet, suffix))
			prefix := bc.metrics.target_triplet[:len(bc.metrics.target_triplet) -
			len(suffix)]
			bc.metrics.target_triplet = strings.concatenate(
				{prefix, bc.minimum_os_version_string, suffix},
				permanent_allocator(),
			)
		} else {
			bc.metrics.target_triplet = strings.concatenate(
				{bc.metrics.target_triplet, bc.minimum_os_version_string},
				permanent_allocator(),
			)
		}
	} else if selected_subtarget == Subtarget_Android {
		init_android_values(
			bc.build_mode == BuildMode_Executable &&
			(bc.command_kind & Command__does_build) != 0,
		)
	}

	if !bc.custom_optimization_level {
		// NOTE(bill): when building with `-debug` but not specifying an optimization level
		// default to `-o:none` to improve the debug symbol generation by default
		if bc.ODIN_DEBUG {
			bc.optimization_level = -1 // -o:none
		} else {
			bc.optimization_level = 0 // -o:minimal
		}
	}

	bc.optimization_level = clamp(bc.optimization_level, -1, 3)
	if bc.optimization_level <= 0 {
		if !is_arch_wasm() {
			bc.use_separate_modules = true
		}
	}
	if build_context.use_single_module {
		bc.use_separate_modules = false
	}
	if bc.lto_kind == LTO_Thin || bc.lto_kind == LTO_Thin_Files {
		if bc.build_mode == BuildMode_Assembly ||
		   bc.build_mode == BuildMode_LLVM_IR {
			host.eprintf(
				"-lto:thin is incompatible with -build-mode:asm and -build-mode:llvm-ir\n",
			)
			host.api->exit(1)
		}
		if bc.use_single_module {
			host.eprintf(
				"Warning: -lto:thin overrides -use-single-module; separate modules will be used\n",
			)
		}
		bc.use_separate_modules = true
		if bc.lto_kind == LTO_Thin_Files {
			bc.module_per_file = true
		}
	}

	bc.ODIN_VALGRIND_SUPPORT = false
	if build_context.metrics.os != TargetOs_windows {
		#partial switch bc.metrics.arch {
		case TargetArch_amd64:
			bc.ODIN_VALGRIND_SUPPORT = true
		}
	}
	if bc.metrics.os == TargetOs_freestanding {
		bc.ODIN_DEFAULT_TO_NIL_ALLOCATOR = !bc.ODIN_DEFAULT_TO_PANIC_ALLOCATOR
	}
}

// NOTE: the target feature and microarch lists are all sorted, so if it turns out to be slow (I don't think it will)
// a binary search is possible.
check_single_target_feature_is_valid :: proc(
	feature_list, feature: string,
) -> bool {
	it := feature_list
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		if str == feature {
			return true
		}
	}

	return false
}

find_target_feature_ignore_case :: proc(
	feature_list, feature: string,
) -> string {
	it := feature_list
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		if eq_ignore_case(str, feature) {
			return str
		}
	}

	return ""

	eq_ignore_case :: proc(a, b: string) -> bool {
		if len(a) != len(b) {return false}
		for i in 0 ..< len(a) {
			x, y := a[i], b[i]
			if 'A' <= x && x <= 'Z' {x += 'a' - 'A'}
			if 'A' <= y && y <= 'Z' {y += 'a' - 'A'}
			if x != y {return false}
		}
		return true
	}
}

check_target_feature_is_valid :: proc(
	feature: string,
	arch: TargetArchKind,
	invalid: ^string,
) -> bool {
	feature_list := target_features_list[arch]
	it := feature
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		feature_str := str
		if feature_str[0] == '+' || feature_str[0] == '-' {
			feature_str = feature_str[1:]
			if feature_str == "" {
				return false
			}
		}
		if !check_single_target_feature_is_valid(feature_list, feature_str) {
			if invalid != nil {invalid^ = str}
			return false
		}
	}

	return true
}

check_target_feature_is_valid_globally :: proc(
	feature: string,
	invalid: ^string,
) -> bool {
	it := feature
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		valid := false
		for arch in int(TargetArch_Invalid) ..< int(TargetArch_COUNT) {
			if check_target_feature_is_valid(str, TargetArchKind(arch), invalid) {
				valid = true
				break
			}
		}

		if !valid {
			if invalid != nil {invalid^ = str}
			return false
		}
	}

	return true
}

check_target_feature_is_valid_for_target_arch :: proc(
	feature: string,
	invalid: ^string,
) -> bool {
	return check_target_feature_is_valid(
		feature,
		build_context.metrics.arch,
		invalid,
	)
}

check_target_feature_is_enabled :: proc(
	feature: string,
	not_enabled: ^string,
) -> bool {
	it := feature
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		feature_str := str
		want_enabled := true
		if feature_str[0] == '+' || feature_str[0] == '-' {
			want_enabled = feature_str[0] == '+'
			feature_str = feature_str[1:]
		}
		if feature_str == "" {
			// a bare sign names no feature, which cannot be enabled
			if not_enabled != nil {not_enabled^ = str}
			return false
		}

		plus_str := strings.concatenate({"+", feature_str}, temporary_allocator())
		minus_str := strings.concatenate({"-", feature_str}, temporary_allocator())

		has_raw := string_set_exists(
			&build_context.target_features_set,
			feature_str,
		)
		has_plus := string_set_exists(&build_context.target_features_set, plus_str)
		has_minus := string_set_exists(
			&build_context.target_features_set,
			minus_str,
		)

		// NOTE(jakubtomsu): this way "feature" and "+feature" is ALWAYS equivalent,
		// and also allows the minus sign to do a final override.
		is_enabled := (has_plus || has_raw) && !has_minus

		if want_enabled != is_enabled {
			if not_enabled != nil {not_enabled^ = str}
			return false
		}
	}

	return true
}

check_target_feature_is_superset_of :: proc(
	superset, of: string,
	missing: ^string,
) -> bool {
	it := of
	for str in strings.split_iterator(&it, ",") {
		if len(str) == 0 {continue}
		if !check_single_target_feature_is_valid(superset, str) {
			if missing != nil {missing^ = str}
			return false
		}
	}
	return true
}

infer_object_extension_from_build_context :: proc() -> string {
	output_extension: string
	if is_arch_wasm() {
		output_extension = "wasm.o"
	} else {
		#partial switch build_context.metrics.os {
		case TargetOs_windows:
			output_extension = "obj"
		case:
			#partial switch build_context.metrics.abi {
			case TargetABI_Win64:
				output_extension = "obj"
			case:
				output_extension = "o"
			}
		}
	}
	return output_extension
}

// NOTE(Jeroen): Set/create the output and other paths and report an error as appropriate.
// We've previously called `parse_build_flags`, so `out_filepath` should be set.
init_build_paths :: proc(init_filename: string, out := "") -> bool {
	ha := heap_allocator()
	bc := &build_context

	// NOTE(Jeroen): We're pre-allocating BuildPathCOUNT slots so that certain paths are always at the same enumerated index.
	bc.build_paths = make(
		[dynamic]Path,
		int(BuildPathCOUNT),
		permanent_allocator(),
	)

	string_set_init(&bc.target_features_set, 1024)

	// Turn given init path into a `Path`, which includes normalizing it into a full path.
	main_path: Path
	if len(init_filename) != 0 {
		fullpath, resolved := host.api->realpath(init_filename, ha)
		if !resolved {
			if init_filename[0] == '/' {
				fullpath = strings.clone(init_filename, ha) or_else ""
			} else {
				cwd, cwd_ok := host.api->cwd(ha)
				if cwd_ok {
					fullpath = strings.concatenate({cwd, "/", init_filename}, ha)
					delete(cwd, ha)
				}
			}
		}
		defer delete(fullpath, ha)

		basename := fullpath
		if !path_is_directory(fullpath) {
			i := len(fullpath) - 1
			for ; i >= 0; i -= 1 {
				if fullpath[i] == '/' || fullpath[i] == '\\' {break}
			}
			basename = fullpath[:i] if i >= 0 else fullpath[:0]
		}
		main_path.basename = strings.clone(basename, ha) or_else ""
		if path_is_directory(fullpath) {
			// It's a directory. We don't need to tinker with the name and extension.
			// It could have a superfluous trailing `/`. Remove it if so.
			if len(main_path.basename) > 0 &&
			   main_path.basename[len(main_path.basename) - 1] == '/' {
				main_path.basename = main_path.basename[:len(main_path.basename) - 1]
			}
		} else {
			// Note(Dragos): Is the copy_string required if it's a substring?
			name_start :=
				len(main_path.basename) + 1 if len(main_path.basename) > 0 else 0
			name := fullpath[name_start:]
			if len(name) != 0 && name[len(name) - 1] != '.' {
				for i := len(name) - 1; i >= 0; i -= 1 {
					if name[i] == '.' {
						name = name[:i]
						break
					}
				}
			}
			main_path.name = strings.clone(name, ha) or_else ""
			ext: string
			for i := len(fullpath) - 1; i >= 0; i -= 1 {
				if fullpath[i] == '/' || fullpath[i] == '\\' {break}
				if fullpath[i] == '.' {
					ext = fullpath[i + 1:]
					break
				}
			}
			main_path.ext = strings.clone(ext, ha) or_else ""
		}
	}
	bc.build_paths[BuildPath_Main_Package] = main_path

	main_pkg := bc.build_paths[BuildPath_Main_Package]
	main_path_string: string
	defer delete(main_path_string, ha)
	if len(main_pkg.basename) + len(main_pkg.name) + len(main_pkg.ext) > 0 {
		if len(main_pkg.ext) > 0 {
			main_path_string = strings.concatenate(
				{main_pkg.basename, "/", main_pkg.name, ".", main_pkg.ext},
				ha,
			)
		} else {
			main_path_string = strings.concatenate(
				{main_pkg.basename, "/", main_pkg.name},
				ha,
			)
		}
	}
	main_pkg_is_dir := path_is_directory(main_path_string)
	if len(main_path_string) == 0 {
		main_pkg_is_dir = path_is_directory(".")
	}
	root_name := main_pkg.basename
	for len(root_name) > 0 && root_name[len(root_name) - 1] == '/' {
		root_name = root_name[:len(root_name) - 1]
	}
	main_pkg_is_root := main_pkg_is_dir && len(root_name) == 0
	i := len(main_pkg.basename)
	for i > 0 && main_pkg.basename[i - 1] != '/' {i -= 1}
	build_project_name := main_pkg.basename[i:]
	if main_pkg_is_dir && !main_pkg_is_root {
		spelled := init_filename
		for len(spelled) > 1 && spelled[len(spelled) - 1] == '/' {
			spelled = spelled[:len(spelled) - 1]
		}
		i := len(spelled)
		for i > 0 && spelled[i - 1] != '/' {i -= 1}
		spelled = spelled[i:]
		if len(spelled) > 0 && spelled != "." && spelled != ".." {
			build_project_name = spelled
		}
	}

	if main_pkg_is_root || len(build_project_name) == 0 {
		// Happens when building a package at root.
		build_project_name = "/"
	}

	bc.ODIN_BUILD_PROJECT_NAME = build_project_name

	produces_output_file := false
	if bc.command_kind == Command_doc &&
	   (bc.cmd_doc_flags & CmdDocFlag_DocFormat) != 0 {
		produces_output_file = true
	} else if (bc.command_kind & Command__does_build) != 0 {
		produces_output_file = true
	}

	if !produces_output_file {
		// Command doesn't produce output files. We're done.
		return true
	}
	assert(bc.build_mode == BuildMode_Object)
	name := main_pkg.name
	if main_pkg_is_dir {
		name = build_project_name
	}
	if name == "/" {
		name = "output"
	}
	output := out
	if output == "" {
		output = name
	} else if path_is_directory(output) {
		output = strings.concatenate({output, "/", name}, context.allocator)
	}
	if path_extension(output) == "" {
		output = strings.concatenate({output, ".o"}, context.allocator)
	}
	output = path_to_full_path(context.allocator, output)
	separator := strings.last_index_byte(output, '/')
	if separator < 0 || separator == len(output) - 1 {
		host.eprintf("Invalid output path '%s'\n", out)
		return false
	}
	bc.build_paths[BuildPath_Output] = {
		basename = output[:separator],
		name     = output[separator + 1:],
	}
	return true
}
