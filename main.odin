package odinc2

import jobs "pool"
import "backend"
import "checker"
import "core:flags"
import "core:fmt"
import "core:strings"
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
	no_thread_local:           bool `usage:"Treat @(thread_local) globals as ordinary globals for a single-threaded target"`,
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

run :: proc(args: []string) -> int {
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
	root, root_env_set := host.api->getenv("ODIN_ROOT", context.allocator)
	if root_env_set && !host.path_is_directory(root) {
		if host.path_exists(root) {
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
		if !host.path_is_directory(path) {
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
	   options.no_thread_local ||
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
	   (bc.metrics.arch != checker.TargetArch_amd64 ||
			   (bc.metrics.os != checker.TargetOs_linux &&
					   bc.metrics.os != checker.TargetOs_freestanding)) {
		fmt.eprintln("odinc2 build supports Linux amd64 and freestanding amd64")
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
	bc.no_thread_local = options.no_thread_local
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
		if !host.path_is_directory(fullpath) {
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
		if !host.path_is_directory(fullpath) {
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
	if path != "" && host.path_is_directory(path) {
		return path, true
	}
	if single_file {
		if !strings.has_suffix(path, ".odin") {
			fmt.eprintf(
				"Expected either a directory or a .odin file, got '%s'\n",
				path,
			)
		} else if !host.path_exists(path) {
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
			if host.path_is_directory(fullpath) {
				return fullpath, true
			}
		}
	}

	command := checker.build_context.command
	fmt.eprintf(
		"ERROR: `odinc2 %s` takes a package/directory as its first argument.\n",
		command,
	)
	if host.path_exists(path) {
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
	if _, set := host.api->getenv("NO_COLOR", context.temp_allocator); set {
		return
	}
	_, forced := host.api->getenv("FORCE_COLOR", context.temp_allocator)
	term, _ := host.api->getenv("TERM", context.temp_allocator)
	odin_terminal, _ := host.api->getenv("ODIN_TERMINAL", context.temp_allocator)
	checker.build_context.has_ansi_terminal_colours =
		forced ||
		(term != "dumb" && host.api->is_terminal(.Stderr)) ||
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

	_, profile := host.api->getenv("ODINC2_FRONTEND_STATS", context.allocator)
	start: host.Tick
	if profile do start = host.tick_now()
	if checker.parse_packages(parser, frontend.init_filename) != checker.ParseFile_None {
		assert(
			checker.any_errors(),
			"parse_packages failed but no error was reported.",
		)
	}
	if profile do fmt.eprintf("[frontend] parse=%v\n", host.tick_since(start))
	if checker.any_errors() {
		checker.print_all_errors()
		return
	}
	if profile do start = host.tick_now()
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
	if profile do fmt.eprintf("[frontend] check=%v\n", host.tick_since(start))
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
	out_stat, err := host.api->stat(output_file)
	if err != .None || !out_stat.has_identity {
		return false
	}
	for pkg in p.packages {
		for f in pkg.files {
			st, stat_err := host.api->stat(f.fullpath)
			if stat_err == .None {
				same := st.has_identity && st.identity == out_stat.identity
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
