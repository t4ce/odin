package odinc2

import jobs "pool"
import "backend"
import "base:runtime"
import "checker"
import "core:flags"
import "core:fmt"
import "core:mem/virtual"
import "core:os"
import "core:strings"
import "core:sync"
import "core:sys/linux"
import "core:sys/posix"
import "core:thread"
import "core:time"
import "host"
import "vendored/odin-son/utils/arna"

Command_Flags :: struct {
	pkg:                       string `args:"pos=0,required"`,
	build_mode:                string,
	out:                       string,
	odin_swiftself:            bool `usage:"Pass the Odin context in R13 instead of using the pinned Odin ABI"`,
	dev_first_proc:            [dynamic]string `usage:"Lower procedures whose name contains this before all others (repeatable)"`,
	dev_only_procs:            bool `usage:"With -dev-first-proc, stop after lowering the matching procedures, before inlining; writes no object"`,
	dev_inline:                bool `usage:"Inline direct calls after lowering all procedures"`,
	dev_opt:                   string `usage:"Replace the bac pass set: comma-separated Opt_Flag names (Sccp,Local_Peeps,Mem_Opt,Loop_Opt,Widen,Inline) or none"`,
	unsupported:               string,
	show_stats:                bool `usage:"Print bac's optimisation statistics to stderr after writing the object"`,
	file:                      bool,
	no_entry_point:            bool,
	disable_assert:            bool,
	no_bounds_check:           bool,
	target:                    string,
	microarch:                 string,
	target_features:           string,
	thread_count:              int,
	no_threaded_checker:       bool,
	no_escape_analysis:        bool,
	no_atomic_analysis:        bool,
	max_error_count:           int,
	export_semantics:          string,
	export_semantics_file:     string,
	export_semantics_for:      [dynamic]string,
	collection:                [dynamic]string,
	sandbox_root:              [dynamic]string,
	define:                    map[string]string,
	ignore_unused_defineables: bool,
	ignore_warnings:           bool,
	warnings_as_errors:        bool,
	terse_errors:              bool,
	json_errors:               bool,
	error_pos_style:           string,
}

main :: proc() {
	os.exit(run(os.args[1:]))
}

run :: proc(args: []string) -> int {
	host.api = &the_api
	if len(args) == 0 || (args[0] != "check" && args[0] != "build") {
		fmt.eprintln("Usage: odinc2 check <package-or-file> [flags]")
		fmt.eprintln(
			"       odinc2 build <package-or-file> -build-mode:obj [flags]",
		)
		return 1
	}
	build := args[0] == "build"

	permanent, temporary: arna.Allocator
	if host.arena_init(&permanent, jobs.PERMANENT_ARENA_RESERVE) != nil ||
	   host.arena_init(&temporary, jobs.TEMPORARY_ARENA_RESERVE) != nil {
		fmt.eprintln("odinc2: cannot reserve memory for the arenas")
		return 1
	}
	defer host.arena_destroy(&permanent)
	defer host.arena_destroy(&temporary)
	// The checker (and bac) take scratch scopes on every thread; pool workers
	// set up their own.
	host.scratch_init(jobs.SCRATCH_RESERVE)
	defer host.scratch_deinit()
	// common_memory.cpp:573-611: an allocator resolves the calling thread's arena
	// on every call, so a container made here and grown by a pool worker never
	// allocates from this thread's arena (upstream asserts the arena's owner).
	context.allocator = jobs.permanent_allocator()
	context.temp_allocator = jobs.temporary_allocator()
	jobs.bind_main_arenas(&permanent, &temporary)
	defer jobs.bind_main_arenas(nil, nil)

	checker.init_string_interner()
	checker.init_global_error_collector()
	init_terminal()
	root, root_env_set := os.lookup_env("ODIN_ROOT", context.allocator)
	if root_env_set && !os.is_directory(root) {
		if os.exists(root) {
			fmt.eprintf("Invalid ODIN_ROOT, expected a directory, got %s\n", root)
		} else {
			fmt.eprintf(
				"Invalid ODIN_ROOT, directory does not exist, got %s\n",
				root,
			)
		}
		return 1
	}
	root = checker.odin_root_dir()
	if root == "" {
		fmt.eprintln("Cannot find the Odin root directory; set ODIN_ROOT")
		return 1
	}
	for name in ([?]string{"base", "core"}) {
		path := checker.get_fullpath_relative(context.allocator, root, name, nil)
		if !os.is_directory(path) {
			fmt.eprintf(
				"Cannot find the library collection '%s'. Is the ODIN_ROOT set up correctly?\n",
				name,
			)
			return 1
		}
		checker.add_library_collection(name, path)
	}

	bc := &checker.build_context
	checker.map_init(&bc.defined_values)
	bc.export_semantics_for.allocator = context.allocator
	bc.sandbox_roots.allocator = context.allocator
	checker.init_build_context_error_pos_style()
	bc.command_kind = checker.Command_check
	if build {
		bc.command_kind = checker.Command_build
		bc.build_mode = checker.BuildMode_Object
	}
	bc.command = args[0]
	bc.no_output_files = !build
	bc.did_you_mean_limit = checker.DEFAULT_DID_YOU_MEAN_LIMIT
	checker.string_set_init(&bc.custom_attributes)
	checker.string_set_init(&bc.vet_packages)

	options := Command_Flags {
		max_error_count    = checker.DEFAULT_MAX_ERROR_COLLECTOR_COUNT,
		no_escape_analysis = true,
		no_atomic_analysis = true,
	}
	if err := flags.parse(&options, args[1:], .Odin); err != nil {
		flags.print_errors(
			Command_Flags,
			err,
			fmt.tprintf("odinc2 %s", args[0]),
			.Odin,
		)
		_, help := err.(flags.Help_Request)
		return 0 if help else 1
	}
	if build {
		if options.build_mode != "obj" {
			fmt.eprintln("odinc2 build requires -build-mode:obj")
			return 1
		}
		if options.unsupported != "" && options.unsupported != "error" {
			fmt.eprintln("Invalid -unsupported mode; expected 'error'")
			return 1
		}
	} else if options.build_mode != "" ||
	   options.out != "" ||
	   options.odin_swiftself ||
	   len(options.dev_first_proc) != 0 ||
	   options.dev_only_procs ||
	   options.dev_inline ||
	   options.dev_opt != "" ||
	   options.unsupported != "" ||
	   options.show_stats {
		fmt.eprintln(
			"-build-mode, -out, -odin-swiftself, -dev-first-proc, -dev-only-procs, -dev-inline, -dev-opt, -unsupported and -show-stats are build flags",
		)
		return 1
	}
	target, flags_ok := apply_flags(options)
	if !flags_ok {return 1}

	init_filename, path_ok := resolve_initial_package(options.pkg, options.file)
	if !path_ok {return 1}

	for name in ([?]string{"vendor", "shared"}) {
		if !checker.find_library_collection_path(name, nil) {
			checker.add_library_collection(
				name,
				checker.get_fullpath_relative(context.allocator, root, name, nil),
			)
		}
	}
	checker.init_build_context(target, checker.Subtarget_Default)
	if build &&
	   (bc.metrics.os != checker.TargetOs_linux ||
			   bc.metrics.arch != checker.TargetArch_amd64) {
		fmt.eprintln("odinc2 build supports only Linux amd64")
		return 1
	}
	if !checker.init_build_paths(init_filename, options.out) ||
	   !init_target_features() {
		return 1
	}

	thread_count := jobs.thread_count(options.thread_count) or_else 0
	if thread_count == 0 {
		return 1
	}
	bc.thread_count = thread_count
	// main.cpp:4853-4854: one pool for the whole compile. This thread is thread 0
	// and works whenever it waits; the others persist until the deferred destroy.
	checker.init_global_thread_pool()
	defer checker.thread_pool_destroy(&checker.global_thread_pool)
	// The pool may have started fewer threads than asked for.
	thread_count = bc.thread_count
	checker.init_universal()

	parser := checker.permanent_alloc_item(checker.Parser)
	c := checker.permanent_alloc_item(checker.Checker)
	c.parser = parser
	checker.init_checker(c)

	if !checker.init_parser(parser) {
		checker.print_all_errors()
		return 1
	}
	defer checker.destroy_parser(parser)
	defer checker.destroy_checker(c)
	frontend := Frontend{c = c, init_filename = init_filename}
	run_frontend(&frontend)
	if !frontend.ok {
		return 1
	}
	if build {
		if output_overwrites_an_input(parser) {
			return 1
		}
		out := checker.path_to_string(
			context.allocator,
			bc.build_paths[checker.BuildPath_Output],
		)
		backend.dev_first_procs = options.dev_first_proc[:]
		backend.dev_only_procs = options.dev_only_procs
		backend.dev_inline = options.dev_inline
		backend.dev_opt = options.dev_opt
		backend.show_stats = options.show_stats
		if !backend.build_object(
			c,
			out,
			options.unsupported == "error",
			thread_count,
			options.odin_swiftself,
		) {
			return 1
		}
	}
	return 0
}

apply_flags :: proc(
	options: Command_Flags,
) -> (
	target: ^checker.TargetMetrics,
	ok: bool,
) {
	bc := &checker.build_context
	bc.no_entry_point = options.no_entry_point
	bc.no_threaded_checker = options.no_threaded_checker
	bc.ignore_unused_defineables = options.ignore_unused_defineables
	bc.ignore_warnings = options.ignore_warnings
	bc.warnings_as_errors = options.warnings_as_errors
	bc.terse_errors = options.terse_errors
	bc.hide_error_line = options.terse_errors
	bc.json_errors = options.json_errors
	bc.ODIN_DISABLE_ASSERT = options.disable_assert
	bc.no_bounds_check = options.no_bounds_check

	if !options.no_escape_analysis || !options.no_atomic_analysis {
		fmt.eprintln("Escape and atomic analysis are unavailable in odinc2")
		return
	}
	bc.no_analysis_flags = checker.AnalysisFlag_All
	if options.max_error_count <= 0 {
		fmt.eprintln("-max-error-count must be greater than 0")
		return
	}
	bc.max_error_count = options.max_error_count
	if options.thread_count < 0 {
		fmt.eprintln("-thread-count expected a positive non-zero number")
		return
	}
	bc.thread_count = options.thread_count
	if options.ignore_warnings && options.warnings_as_errors {
		fmt.eprintln("-ignore-warnings cannot be used with -warnings-as-errors")
		return
	}
	switch {
	case options.error_pos_style == "":
	case strings.equal_fold(options.error_pos_style, "odin"),
	     strings.equal_fold(options.error_pos_style, "default"):
		bc.ODIN_ERROR_POS_STYLE = checker.ErrorPosStyle_Default
	case strings.equal_fold(options.error_pos_style, "unix"):
		bc.ODIN_ERROR_POS_STYLE = checker.ErrorPosStyle_Unix
	case:
		fmt.eprintln(
			"-error-pos-style options are 'unix', 'odin', and 'default' (odin)",
		)
		return
	}

	switch options.export_semantics {
	case "":
		if options.export_semantics_file != "" ||
		   len(options.export_semantics_for) != 0 {
			fmt.eprintln(
				"`-export-semantics-file` and `-export-semantics-for` need `-export-semantics:<format>`",
			)
			return
		}
	case "json":
		bc.export_semantics_format = checker.SemanticsFormat_Json
	case "cbor":
		bc.export_semantics_format = checker.SemanticsFormat_Cbor
	case:
		fmt.eprintf(
			"Invalid export format for -export-semantics:<string>, got %s\n",
			options.export_semantics,
		)
		fmt.eprintln("Valid export formats:\n\tjson\n\tcbor")
		return
	}
	if bc.export_semantics_format != checker.SemanticsFormat_Invalid {
		if options.export_semantics_file == "" {
			fmt.eprintln("No semantics file specified with `-export-semantics-file`")
			return
		}
		bc.export_semantics_file = checker.path_to_full_path(
			context.allocator,
			options.export_semantics_file,
		)
		if bc.export_semantics_file == "" {
			fmt.eprintf(
				"Invalid -export-semantics-file path, got %s\n",
				options.export_semantics_file,
			)
			return
		}
		for path in options.export_semantics_for {
			append(
				&bc.export_semantics_for,
				checker.path_to_full_path(context.allocator, path),
			)
		}
	}

	for spec in options.collection {
		name, _, path := strings.partition(spec, "=")
		if name == "" || path == "" {
			fmt.eprintf("Expected 'name=path', got '%s'\n", spec)
			return
		}
		if !checker.string_is_valid_identifier(name) {
			fmt.eprintf(
				"Library collection name '%s' must be a valid identifier\n",
				name,
			)
			return
		}
		if name == "_" {
			fmt.eprintln("Library collection name cannot be an underscore")
			return
		}
		if name == "system" {
			fmt.eprintln("Library collection name 'system' is reserved")
			return
		}
		prev_path: string
		if checker.find_library_collection_path(name, &prev_path) {
			fmt.eprintf(
				"Library collection '%s' already exists with path '%s'\n",
				name,
				prev_path,
			)
			return
		}
		fullpath := checker.path_spelled_existing(context.allocator, path, nil)
		if !os.is_directory(fullpath) {
			fmt.eprintf(
				"Library collection '%s' path must be a directory, got '%s'\n",
				name,
				fullpath if fullpath != "" else path,
			)
			return
		}
		checker.add_library_collection(name, fullpath)
	}
	for path in options.sandbox_root {
		fullpath := checker.path_spelled_existing(context.allocator, path, nil)
		if !os.is_directory(fullpath) {
			fmt.eprintf(
				"-sandbox-root must be a directory, got '%s'\n",
				fullpath if fullpath != "" else path,
			)
			return
		}
		append(&bc.sandbox_roots, fullpath)
	}
	for key, value in options.define {
		if !checker.string_is_valid_identifier(key) {
			fmt.eprintf(
				"Defined constant name '%s' must be a valid identifier\n",
				key,
			)
			return
		}
		if key == "_" {
			fmt.eprintln("Defined constant name cannot be an underscore")
			return
		}
		checker.map_set(&bc.defined_values, key, value)
	}
	if options.target != "" {
		for named in checker.named_targets {
			if strings.equal_fold(options.target, named.name) {
				target = named.metrics
				break
			}
		}
		if target == nil {
			if options.target != "?" {
				fmt.eprintf("Unknown target '%s'\n", options.target)
			}
			fmt.eprintln("All supported targets:")
			for named in checker.named_targets {
				fmt.eprintf("\t%s\n", named.name)
			}
			return
		}
	}
	if options.microarch == "native" {
		fmt.eprintln("-microarch:native requires LLVM host CPU detection")
		return
	}
	bc.microarch = options.microarch
	bc.target_features_string = options.target_features
	return target, true
}

resolve_initial_package :: proc(
	path: string,
	single_file: bool,
) -> (
	string,
	bool,
) {
	if path != "" && os.is_directory(path) {
		return path, true
	}
	if single_file {
		if !strings.has_suffix(path, ".odin") {
			fmt.eprintf(
				"Expected either a directory or a .odin file, got '%s'\n",
				path,
			)
		} else if !os.exists(path) {
			fmt.eprintf("The file '%s' was not found.\n", path)
		} else {
			return path, true
		}
		return "", false
	}

	collection, _, relative_path := strings.partition(path, ":")
	if collection != "" && relative_path != "" {
		if collection == "core" &&
		   (strings.has_prefix(relative_path, "runtime") ||
				   strings.has_prefix(relative_path, "intrinsics") ||
				   strings.has_prefix(relative_path, "builtin")) {
			collection = "base"
		}
		base: string
		if checker.find_library_collection_path(collection, &base) {
			fullpath := checker.get_fullpath_relative(
				context.allocator,
				base,
				relative_path,
				nil,
			)
			if os.is_directory(fullpath) {
				return fullpath, true
			}
		}
	}

	command := checker.build_context.command
	fmt.eprintf(
		"ERROR: `odinc2 %s` takes a package/directory as its first argument.\n",
		command,
	)
	if os.exists(path) {
		fmt.eprintf("Did you mean `odinc2 %s %s -file`?\n", command, path)
		fmt.eprintln(
			"The `-file` flag tells it to treat a file as a self-contained package.",
		)
	} else {
		fmt.eprintf("The file '%s' was not found.\n", path)
	}
	return "", false
}

init_target_features :: proc() -> bool {
	bc := &checker.build_context
	arch := bc.metrics.arch
	march := checker.get_final_microarchitecture()
	offset: i32
	for count in checker.target_microarch_counts[:int(arch)] {
		offset += count
	}

	default_features: string
	if arch == checker.TargetArch_riscv64 && march == "generic-rv64" {
		default_features = "64bit,a,c,d,f,m,relax,zicsr,zifencei"
		if bc.target_features_string == "" {
			bc.target_features_string = default_features
		} else {
			bc.target_features_string = strings.concatenate(
				{default_features, ",", bc.target_features_string},
			)
		}
	} else {
		found := false
		for entry in checker.microarch_features_list[offset:offset + checker.target_microarch_counts[arch]] {
			if march == entry.microarch {
				default_features = entry.features
				found = true
				break
			}
		}
		if !found && bc.microarch != "" {
			fmt.eprintf("Unknown microarchitecture '%s'.\n", march)
			return false
		}
	}
	for feature in strings.split_iterator(&default_features, ",") {
		if feature != "" {
			checker.string_set_add(&bc.target_features_set, feature)
		}
	}

	features := bc.target_features_string
	canonical := strings.builder_make()
	for item in strings.split_iterator(&features, ",") {
		if item == "" {continue}
		sign, opposite := "+", "-"
		name := item
		if item[0] == '-' {
			sign, opposite = "-", "+"
			name = item[1:]
		} else if item[0] == '+' {
			name = item[1:]
		}
		name = checker.find_target_feature_ignore_case(
			checker.target_features_list[arch],
			name,
		)
		if name == "" {
			fmt.eprintf("Unknown target feature '%s'.\n", item)
			return false
		}
		feature := strings.concatenate({sign, name})
		checker.string_set_remove(
			&bc.target_features_set,
			strings.concatenate({opposite, name}, context.temp_allocator),
		)
		checker.string_set_add(&bc.target_features_set, feature)
		if strings.builder_len(canonical) != 0 {
			strings.write_byte(&canonical, ',')
		}
		strings.write_string(&canonical, feature)
	}
	bc.target_features_string = strings.to_string(canonical)

	if arch == checker.TargetArch_riscv64 {
		disabled: string
		if !checker.check_target_feature_is_enabled("64bit,f,d,m", &disabled) {
			fmt.eprintf(
				"missing required target feature: \"%s\", enable it by setting a different -microarch or explicitly adding it through -target-features\n",
				disabled,
			)
			return false
		}
	}
	return true
}

init_terminal :: proc() {
	if _, set := os.lookup_env("NO_COLOR", context.temp_allocator); set {
		return
	}
	_, forced := os.lookup_env("FORCE_COLOR", context.temp_allocator)
	term := os.get_env("TERM", context.temp_allocator)
	odin_terminal := os.get_env("ODIN_TERMINAL", context.temp_allocator)
	checker.build_context.has_ansi_terminal_colours =
		forced ||
		(term != "dumb" && os.is_tty(os.stderr)) ||
		strings.equal_fold(odin_terminal, "ansi")
}

Frontend :: struct {
	c:             ^checker.Checker,
	init_filename: string,
	ok:            bool,
}

// main.cpp:4870-4917. Runs on the main thread, thread 0 of the global pool.
run_frontend :: proc(frontend: ^Frontend) {
	c := frontend.c
	parser := c.parser
	bc := &checker.build_context
	// main.cpp:4876
	parser.package_parsed_proc = checker.check_collect_package_entities_worker_proc

	_, profile := os.lookup_env("ODINC2_FRONTEND_STATS", context.allocator)
	start: time.Tick
	if profile do start = time.tick_now()
	if checker.parse_packages(parser, frontend.init_filename) != checker.ParseFile_None {
		assert(
			checker.any_errors(),
			"parse_packages failed but no error was reported.",
		)
	}
	if profile do fmt.eprintf("[frontend] parse=%v\n", time.tick_since(start))
	if checker.any_errors() {
		checker.print_all_errors()
		return
	}
	if profile do start = time.tick_now()
	checker.release_held_errors()
	checker.check_parsed_files(c)
	if !bc.ignore_unused_defineables {
		checker.check_defines(bc, c)
	}
	if bc.export_semantics_format != checker.SemanticsFormat_Invalid {
		checker.export_semantics(c)
	}
	if checker.any_errors() || checker.any_warnings() {
		checker.print_all_errors()
	}
	frontend.ok = !checker.any_errors()
	if profile do fmt.eprintf("[frontend] check=%v\n", time.tick_since(start))
}

output_overwrites_an_input :: proc(p: ^checker.Parser) -> bool {
	bc := &checker.build_context
	if len(bc.build_paths) <= int(checker.BuildPath_Output) {
		return false
	}
	out := &bc.build_paths[checker.BuildPath_Output]
	if len(out.name) == 0 {
		return false
	}
	heap := checker.heap_allocator()
	output_file := checker.path_to_string(heap, out^)
	defer delete(output_file, heap)
	out_id, err := os.stat(output_file, heap)
	if err != nil {
		return false
	}
	defer os.file_info_delete(out_id, heap)
	for pkg in p.packages {
		for f in pkg.files {
			id, stat_err := os.stat(f.fullpath, heap)
			if stat_err == nil {
				same := os.same_file(id, out_id)
				os.file_info_delete(id, heap)
				if same {
					fmt.eprintf(
						"Output path %s would overwrite the input %s.\n",
						output_file,
						f.fullpath,
					)
					return true
				}
			}
		}
	}
	return false
}

// The host.Api on Linux.

the_api := host.Api {
	allocator     = {runtime.heap_allocator_proc, nil},
	reserve       = api_reserve,
	commit        = api_commit,
	decommit      = api_decommit,
	release       = api_release,
	write         = api_write,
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
	file_open     = api_file_open,
	file_size     = api_file_size,
	file_read     = api_file_read,
	file_close    = api_file_close,
	file_identity = api_file_identity,
	dir_read      = api_dir_read,
	write_file    = api_write_file,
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
	return {size = i64(st.size), is_dir = linux.S_ISDIR(st.mode)}, .None
}

api_file_open :: proc(
	a: ^host.Api,
	path: string,
) -> (
	f: host.File,
	is_dir: bool,
	err: host.File_Error,
) {
	c, c_ok := path_cstring(path)
	if !c_ok do return 0, false, .Invalid
	defer delete(c, runtime.heap_allocator())
	fd, e := linux.open(c, {.NONBLOCK, .CLOEXEC})
	if e != .NONE {
		return 0, false, errno_to_file_error(e)
	}
	st: linux.Stat
	if linux.fstat(fd, &st) != .NONE ||
	   !(linux.S_ISDIR(st.mode) || linux.S_ISREG(st.mode)) {
		linux.close(fd)
		return 0, false, .Invalid
	}
	return host.File(uintptr(fd)), linux.S_ISDIR(st.mode), .None
}

api_file_size :: proc(a: ^host.Api, f: host.File) -> i64 {
	st: linux.Stat
	if linux.fstat(linux.Fd(f), &st) != .NONE {
		return -1
	}
	return i64(st.size)
}

api_file_read :: proc(a: ^host.Api, f: host.File, buf: []u8) -> (n: int, ok: bool) {
	for n < len(buf) {
		got, err := linux.read(linux.Fd(f), buf[n:])
		if err == .EINTR {
			continue
		}
		if err != .NONE {
			return n, false
		}
		if got == 0 {
			break
		}
		n += got
	}
	return n, true
}

api_file_close :: proc(a: ^host.Api, f: host.File) {
	linux.close(linux.Fd(f))
}

api_file_identity :: proc(a: ^host.Api, f: host.File) -> (dev, ino: u64, ok: bool) {
	st: linux.Stat
	if linux.fstat(linux.Fd(f), &st) != .NONE {
		return
	}
	return u64(st.dev), u64(st.ino), true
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
