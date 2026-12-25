package odinc2

import "checker"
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
	checker.build_context.command = "build" if options.build else "check"
	entry, entry_ok := resolve_initial_package(options.pkg, options.file)
	if !entry_ok do return false
	options.pkg = entry
	collections := host.integration.library_collections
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
		for collection in collections {
			if collection.name == name {
				fmt.eprintf("Library collection '%s' already exists with path '%s'\n", name, collection.path)
				return false
			}
		}
		fullpath := checker.path_spelled_existing(context.allocator, path, nil)
		if !host.path_is_directory(fullpath) {
			fmt.eprintf("Library collection '%s' path must be a directory, got '%s'\n", name, fullpath if fullpath != "" else path)
			return false
		}
		append(&collections, host.Library_Collection{name, fullpath})
	}
	host.integration.library_collections = collections

	roots := host.integration.sandbox_roots
	for path in options.sandbox_root {
		fullpath := checker.path_spelled_existing(context.allocator, path, nil)
		if !host.path_is_directory(fullpath) {
			fmt.eprintf("-sandbox-root must be a directory, got '%s'\n", fullpath if fullpath != "" else path)
			return false
		}
		append(&roots, fullpath)
	}
	host.integration.sandbox_roots = roots
	return true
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

