package odinc2

import "checker"
import "base:runtime"
import "core:flags"
import "core:fmt"
import "core:strings"
import "host"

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
	parallelity:               int `usage:"Maximum compiler execution lanes, including the caller"`,
	thread_count:              int `usage:"Deprecated alias for -parallelity"`,
	no_threaded_checker:       bool `usage:"Deprecated; equivalent to -parallelity:1"`,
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

parse_compile_options :: proc(args: []string) -> (Compile_Options, int, bool) {
	if len(args) == 0 || (args[0] != "check" && args[0] != "build") {
		fmt.eprintln("Usage: odinc2 check <package-or-file> [flags]")
		fmt.eprintln(
			"       odinc2 build <package-or-file> -build-mode:obj [flags]",
		)
		return {}, 1, false
	}
	build := args[0] == "build"
	cli := Command_Flags {
		max_error_count    = checker.DEFAULT_MAX_ERROR_COLLECTOR_COUNT,
		no_escape_analysis = true,
		no_atomic_analysis = true,
	}
	if err := flags.parse(&cli, args[1:], .Odin); err != nil {
		flags.print_errors(Command_Flags, err, fmt.tprintf("odinc2 %s", args[0]), .Odin)
		_, help := err.(flags.Help_Request)
		return {}, 0 if help else 1, false
	}
	if build {
		if cli.build_mode != "obj" {
			fmt.eprintln("odinc2 build requires -build-mode:obj")
			return {}, 1, false
		}
		if cli.unsupported != "" && cli.unsupported != "error" {
			fmt.eprintln("Invalid -unsupported mode; expected 'error'")
			return {}, 1, false
		}
	} else if cli.build_mode != "" || cli.out != "" || cli.odin_swiftself ||
	   len(cli.dev_first_proc) != 0 || cli.dev_only_procs || cli.dev_inline ||
	   cli.dev_opt != "" || cli.unsupported != "" || cli.no_thread_local || cli.show_stats {
		fmt.eprintln(
			"-build-mode, -out, -odin-swiftself, -dev-first-proc, -dev-only-procs, -dev-inline, -dev-opt, -unsupported and -show-stats are build flags",
		)
		return {}, 1, false
	}
	if cli.export_semantics != "" && cli.export_semantics_file == "" {
		fmt.eprintln("No semantics file specified with `-export-semantics-file`")
		return {}, 1, false
	}
	parallelity := cli.parallelity
	if parallelity < 0 {
		fmt.eprintln("-parallelity must be at least 1")
		return {}, 1, false
	}
	if cli.thread_count != 0 {
		if parallelity != 0 && parallelity != cli.thread_count {
			fmt.eprintln("-parallelity and deprecated -thread-count disagree")
			return {}, 1, false
		}
		parallelity = cli.thread_count
	}
	if cli.no_threaded_checker {
		if parallelity > 1 {
			fmt.eprintln("deprecated -no-threaded-checker cannot be combined with parallelity above 1")
			return {}, 1, false
		}
		parallelity = 1
	}
	if parallelity == 0 do parallelity = 1
	return {
		build = build,
		pkg = cli.pkg,
		build_mode = cli.build_mode,
		out = cli.out,
		odin_swiftself = cli.odin_swiftself,
		dev_first_proc = cli.dev_first_proc,
		dev_only_procs = cli.dev_only_procs,
		dev_inline = cli.dev_inline,
		dev_opt = cli.dev_opt,
		unsupported = cli.unsupported,
		show_stats = cli.show_stats,
		file = cli.file,
		no_entry_point = cli.no_entry_point,
		disable_assert = cli.disable_assert,
		no_bounds_check = cli.no_bounds_check,
		target = cli.target,
		microarch = cli.microarch,
		target_features = cli.target_features,
		parallelity = host.Parallelity(parallelity),
		no_thread_local = cli.no_thread_local,
		no_escape_analysis = cli.no_escape_analysis,
		no_atomic_analysis = cli.no_atomic_analysis,
		max_error_count = cli.max_error_count,
		export_semantics = cli.export_semantics,
		export_semantics_file = cli.export_semantics_file,
		export_semantics_for = cli.export_semantics_for,
		collection = cli.collection,
		sandbox_root = cli.sandbox_root,
		define = cli.define,
		ignore_unused_defineables = cli.ignore_unused_defineables,
		ignore_warnings = cli.ignore_warnings,
		warnings_as_errors = cli.warnings_as_errors,
		terse_errors = cli.terse_errors,
		json_errors = cli.json_errors,
		error_pos_style = cli.error_pos_style,
	}, 0, true
}

driver_apply_cli_options :: proc(options: ^Compile_Options) -> bool {
	for spec in options.collection {
		name, _, path := strings.partition(spec, "=")
		if name == "" || path == "" {
			fmt.eprintf("Expected 'name=path', got '%s'\n", spec)
			return false
		}
		if !checker.string_is_valid_identifier(name) {
			fmt.eprintf("Library collection name '%s' must be a valid identifier\n", name)
			return false
		}
		if name == "_" {
			fmt.eprintln("Library collection name cannot be an underscore")
			return false
		}
		if name == "system" {
			fmt.eprintln("Library collection name 'system' is reserved")
			return false
		}
		if existing, exists := source_state.collections[name]; exists {
			fmt.eprintf("Library collection '%s' already exists with path '%s'\n", name, existing)
			return false
		}
		if !driver_is_directory(path) {
			fmt.eprintf("Library collection '%s' path must be a directory, got '%s'\n", name, path)
			return false
		}
		source_state.collections[name] = strings.clone(path, runtime.heap_allocator())
	}
	for path in options.sandbox_root {
		if !driver_is_directory(path) {
			fmt.eprintf("-sandbox-root must be a directory, got '%s'\n", path)
			return false
		}
		append(&source_state.sandbox_roots, strings.clone(path, runtime.heap_allocator()))
	}
	return true
}
