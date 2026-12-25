package odinc2

import jobs "pool"
import "backend"
import "checker"
import "core:fmt"
import "core:strings"
import "host"
import "vendored/odin-son/utils/arna"


compile :: proc(options: Compile_Options) -> int {
	build := options.build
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
	bc := &checker.build_context
	bc.has_ansi_terminal_colours = host.integration.ansi_colors
	for collection in host.integration.library_collections {
		checker.add_library_collection(collection.name, collection.path)
	}

	checker.map_init(&bc.defined_values)
	bc.export_semantics_for.allocator = context.allocator
	bc.sandbox_roots.allocator = context.allocator
	for root in host.integration.sandbox_roots do append(&bc.sandbox_roots, root)
	checker.init_build_context_error_pos_style()
	bc.command_kind = checker.Command_check
	if build {
		bc.command_kind = checker.Command_build
		bc.build_mode = checker.BuildMode_Object
	}
	bc.command = "build" if build else "check"
	bc.no_output_files = !build
	bc.did_you_mean_limit = checker.DEFAULT_DID_YOU_MEAN_LIMIT
	checker.string_set_init(&bc.custom_attributes)
	checker.string_set_init(&bc.vet_packages)
	checker.string_set_init(&bc.target_features_set, 1024)
	bc.ODIN_BUILD_PROJECT_NAME = options.project_name

	target, flags_ok := apply_flags(options)
	if !flags_ok {return 1}

	init_filename := options.pkg

	checker.init_build_context(target, checker.Subtarget_Default)
	if build &&
	   (bc.metrics.arch != checker.TargetArch_amd64 ||
			   (bc.metrics.os != checker.TargetOs_linux &&
					   bc.metrics.os != checker.TargetOs_freestanding)) {
		fmt.eprintln("odinc2 build supports Linux amd64 and freestanding amd64")
		return 1
	}
	if !init_target_features() {
		return 1
	}

	requested_parallelity := host.parallelity_lanes(options.parallelity)
	bc.thread_count = requested_parallelity
	// main.cpp:4853-4854: one pool for the whole compile. This thread is thread 0
	// and works whenever it waits; the others persist until the deferred destroy.
	checker.init_global_thread_pool()
	defer checker.thread_pool_destroy(&checker.global_thread_pool)
	// The pool may have started fewer threads than asked for.
	thread_count := bc.thread_count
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
		backend.dev_first_procs = options.dev_first_proc[:]
		backend.dev_only_procs = options.dev_only_procs
		backend.dev_inline = options.dev_inline
		backend.dev_opt = options.dev_opt
		backend.show_stats = options.show_stats
		if !backend.build_object(
			c,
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
	options: Compile_Options,
) -> (
	target: ^checker.TargetMetrics,
	ok: bool,
) {
	bc := &checker.build_context
	bc.no_entry_point = options.no_entry_point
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
	bc.thread_count = host.parallelity_lanes(options.parallelity)
	bc.no_threaded_checker = false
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
		for path in options.export_semantics_for {
			append(
				&bc.export_semantics_for,
				checker.path_to_full_path(context.allocator, path),
			)
		}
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

	profile := host.integration.profile_frontend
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

