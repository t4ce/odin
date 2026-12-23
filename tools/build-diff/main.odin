package build_diff

import "core:fmt"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:sys/linux"

USAGE :: `Usage: build-diff <package-or-file> [options] [-- program-args ...]

Build both compilers' Linux amd64 objects, link with the same command,
and compare program termination, stdout and stderr byte for byte.

  -oracle:<exe>      Reference compiler (default: /usr/bin/odin)
  -port:<exe>        Candidate compiler (default: same as oracle)
  -file              Single-file input (also inferred from a .odin suffix)
  -build-flag:<arg>   Add one argument to both compilers (repeatable)
  -oracle-flag:<arg>  Add one argument to the oracle (repeatable)
  -port-flag:<arg>    Add one argument to the candidate (repeatable)
  -linker:<exe>      C compiler driver (default: cc)
  -link-arg:<arg>     Add one link argument after the object (repeatable)
  -stdin:<path>      Read the same input file for both runs (default: /dev/null)
  -timeout:<secs>    Per build, link and run, 1–300 seconds (default: 300)
  -verbose           Show commands and build/link output

The oracle uses -use-single-module to emit one .o. A distinct port needs
to emit one .o without this flag. Both runs use the caller's working
directory, environment and the same executable path. Link defaults:
cc -no-pie -o <exe> <object> <link-args ...> -lm

Requires Linux amd64, GNU timeout and a working C toolchain.
Pass port-only flags only when testing the port.
Exit status: 0 match, 1 difference or candidate build/link failure after
a successful oracle run, 2 oracle, timeout or harness failure.`

WORKER_ARG :: "--process-worker"

Options :: struct {
	pkg:                                              string,
	oracle, port, linker, stdin:                      string,
	timeout:                                          int,
	file, verbose:                                    bool,
	build_flags, oracle_flags, port_flags, link_args: [dynamic]string,
	program_args:                                     []string,
}

Result :: struct {
	exit_code, signal: int,
	stdout, stderr:    []byte,
}

Stage_Status :: enum {
	Ok,
	Failed,
	Infrastructure,
}

main :: proc() {
	context.allocator = context.temp_allocator
	args := os.args[1:]
	if len(args) > 0 && args[0] == WORKER_ARG {
		os.exit(process_worker(args[1:]))
	}
	os.exit(run(args))
}

run :: proc(args: []string) -> (status: int) {
	if len(args) == 1 && (args[0] == "-h" || args[0] == "--help") {
		fmt.println(USAGE)
		return 0
	}
	if ODIN_OS != .Linux || ODIN_ARCH != .amd64 {
		fmt.fprintln(os.stderr, "build-diff requires a Linux amd64 host")
		return 2
	}

	opts, valid := parse_options(args)
	if !valid {
		fmt.fprintln(os.stderr, USAGE)
		return 2
	}
	self, self_err := os.get_executable_path(context.allocator)
	if self_err != nil {
		fmt.fprintf(os.stderr, "Could not locate build-diff: %v\n", self_err)
		return 2
	}
	scratch, err := os.make_directory_temp(
		"",
		"odinc2-build-diff-*",
		context.allocator,
	)
	if err != nil {
		fmt.fprintf(os.stderr, "Could not create temporary directory: %v\n", err)
		return 2
	}
	defer {
		if cleanup_err := os.remove_all(scratch); cleanup_err != nil {
			fmt.fprintf(os.stderr, "Could not remove %s: %v\n", scratch, cleanup_err)
			status = 2
		}
	}

	oracle, oracle_status := build_and_run(&opts, self, scratch, false)
	if oracle_status != .Ok {
		return 2
	}
	port, port_status := build_and_run(&opts, self, scratch, true)
	switch port_status {
	case .Failed:
		return 1
	case .Infrastructure:
		return 2
	case .Ok:
	}

	match := oracle.exit_code == port.exit_code && oracle.signal == port.signal
	if !match {
		fmt.printf(
			"Termination differs: oracle %s, port %s\n",
			termination(oracle),
			termination(port),
		)
	}
	stdout_match := compare_stream("stdout", oracle.stdout, port.stdout)
	stderr_match := compare_stream("stderr", oracle.stderr, port.stderr)
	if !match || !stdout_match || !stderr_match {
		return 1
	}
	fmt.printf(
		"Identical behavior for %s (%s, stdout %d bytes, stderr %d bytes)\n",
		opts.pkg,
		termination(oracle),
		len(oracle.stdout),
		len(oracle.stderr),
	)
	return 0
}

parse_options :: proc(args: []string) -> (opts: Options, valid: bool) {
	if len(args) == 0 || args[0] == "" || strings.starts_with(args[0], "-") {
		return
	}
	opts.pkg = args[0]
	opts.file = strings.has_suffix(opts.pkg, ".odin")
	for arg, i in args[1:] {
		if arg == "--" {
			opts.program_args = args[i + 2:]
			break
		}
		switch arg {
		case "-file":
			opts.file = true
			continue
		case "-verbose":
			opts.verbose = true
			continue
		}
		name, _, value := strings.partition(arg, ":")
		setting: ^string
		flags: ^[dynamic]string
		switch name {
		case "-oracle":
			setting = &opts.oracle
		case "-port":
			setting = &opts.port
		case "-linker":
			setting = &opts.linker
		case "-stdin":
			setting = &opts.stdin
		case "-build-flag":
			flags = &opts.build_flags
		case "-oracle-flag":
			flags = &opts.oracle_flags
		case "-port-flag":
			flags = &opts.port_flags
		case "-link-arg":
			flags = &opts.link_args
		case "-timeout":
			seconds, ok := strconv.parse_int(value)
			if ok && 1 <= seconds && seconds <= 300 && opts.timeout == 0 {
				opts.timeout = seconds
				continue
			}
		}
		if value != "" && setting != nil && setting^ == "" {
			setting^ = value
			continue
		}
		if value != "" && flags != nil {
			if name == "-link-arg" || compiler_flag_allowed(value) {
				append(flags, value)
				continue
			}
		}
		fmt.fprintf(
			os.stderr,
			"Invalid, conflicting or repeated option: %s\n",
			arg,
		)
		return
	}
	if opts.oracle == "" {opts.oracle = "/usr/bin/odin"}
	if opts.port == "" {opts.port = opts.oracle}
	if opts.linker == "" {opts.linker = "cc"}
	if opts.stdin == "" {opts.stdin = "/dev/null"}
	if opts.timeout == 0 {opts.timeout = 300}
	return opts, true
}

compiler_flag_allowed :: proc(flag: string) -> bool {
	name, _, _ := strings.partition(flag, ":")
	switch name {
	case "-out",
	     "-target",
	     "-build-mode",
	     "-file",
	     "-use-separate-modules",
	     "-lto":
		return false
	}
	return strings.starts_with(flag, "-")
}

build_and_run :: proc(
	opts: ^Options,
	self, scratch: string,
	port: bool,
) -> (
	result: Result,
	status: Stage_Status,
) {
	role := "port" if port else "oracle"
	compiler := opts.port if port else opts.oracle
	object := fmt.aprintf("%s/program.o", scratch)
	executable := fmt.aprintf("%s/program", scratch)
	build := make([dynamic]string)
	append(
		&build,
		compiler,
		"build",
		opts.pkg,
		"-target:linux_amd64",
		"-build-mode:obj",
		fmt.aprintf("-out:%s", object),
	)
	if opts.file {
		append(&build, "-file")
	}
	if !port || opts.port == opts.oracle {
		append(&build, "-use-single-module")
	}
	append(&build, ..opts.build_flags[:])
	flags := opts.port_flags[:] if port else opts.oracle_flags[:]
	append(&build, ..flags)
	_, status = execute_stage(
		opts,
		self,
		scratch,
		role,
		"build",
		"/dev/null",
		build[:],
	)
	if status != .Ok {
		return
	}
	if _, err := os.stat(object, context.allocator); err != nil {
		fmt.fprintf(
			os.stderr,
			"%s build did not produce %s: %v\n",
			role,
			object,
			err,
		)
		return result, .Failed
	}

	link := make([dynamic]string)
	append(&link, opts.linker, "-no-pie", "-o", executable, object)
	append(&link, ..opts.link_args[:])
	append(&link, "-lm")
	_, status = execute_stage(
		opts,
		self,
		scratch,
		role,
		"link",
		"/dev/null",
		link[:],
	)
	if status != .Ok {
		return
	}
	command := make([dynamic]string)
	append(&command, executable)
	append(&command, ..opts.program_args)
	result, status = execute_stage(
		opts,
		self,
		scratch,
		role,
		"run",
		opts.stdin,
		command[:],
	)
	if status == .Ok && !port {
		// Reuse the paths so argv[0] matches, but a missing output must not reuse an oracle artifact.
		for path in ([]string{object, executable}) {
			if err := os.remove(path); err != nil {
				fmt.fprintf(
					os.stderr,
					"Could not remove %s before the port build: %v\n",
					path,
					err,
				)
				return result, .Infrastructure
			}
		}
	}
	return
}

execute_stage :: proc(
	opts: ^Options,
	self, scratch, role, stage, stdin: string,
	command: []string,
) -> (
	result: Result,
	status: Stage_Status,
) {
	label := fmt.aprintf("%s %s", role, stage)
	stdout_path := fmt.aprintf("%s/%s-%s.stdout", scratch, role, stage)
	stderr_path := fmt.aprintf("%s/%s-%s.stderr", scratch, role, stage)
	wrapped := make([dynamic]string)
	// Kill the group together so the worker cannot exit while a descendant ignores TERM.
	append(
		&wrapped,
		"timeout",
		"--signal=KILL",
		fmt.aprintf("%ds", opts.timeout),
		self,
		WORKER_ARG,
		stdin,
		stdout_path,
		stderr_path,
	)
	append(&wrapped, ..command)
	if opts.verbose {
		fmt.fprintf(os.stderr, "%s: %q\n", label, command)
	}

	// process_exec polls the pipes in a busy loop, so the worker reports through files.
	status_path := fmt.aprintf("%s/%s-%s.status", scratch, role, stage)
	harness_path := fmt.aprintf("%s/%s-%s.harness", scratch, role, stage)
	state, termination_data, diagnostics, err := wait_worker(
		wrapped[:],
		status_path,
		harness_path,
	)
	if err != nil || state.exit_code != 0 || state.signal != 0 {
		fmt.fprintf(os.stderr, "%s could not complete: %q\n", label, command)
		switch {
		case err != nil:
			fmt.fprintf(os.stderr, "Could not execute timeout: %v\n", err)
		case state.signal == 9 || state.exit_code == 124 || state.exit_code == 137:
			fmt.fprintf(
				os.stderr,
				"Timed out after %ds (or timeout was killed); investigate this stage\n",
				opts.timeout,
			)
		case:
			fmt.fprintf(
				os.stderr,
				"Timeout or process worker failed (exit %d, signal %d)\n",
				state.exit_code,
				state.signal,
			)
		}
		show_output("harness stderr", diagnostics)
		for path, i in ([]string{stdout_path, stderr_path}) {
			if partial, err := os.read_entire_file(path, context.allocator);
			   err == nil {
				show_output("partial stdout" if i == 0 else "partial stderr", partial)
			}
		}
		return result, .Infrastructure
	}
	exit_text, sep, signal_text := strings.partition(
		strings.trim_space(string(termination_data)),
		" ",
	)
	exit_code, exit_ok := strconv.parse_int(exit_text)
	signal, signal_ok := strconv.parse_int(signal_text)
	if sep == "" || !exit_ok || !signal_ok {
		fmt.fprintf(
			os.stderr,
			"%s returned invalid process status: %q\n",
			label,
			termination_data,
		)
		return result, .Infrastructure
	}
	result.exit_code, result.signal = exit_code, signal
	for path, i in ([]string{stdout_path, stderr_path}) {
		output, err := os.read_entire_file(path, context.allocator)
		if err != nil {
			fmt.fprintf(os.stderr, "%s: could not read %s: %v\n", label, path, err)
			return result, .Infrastructure
		}
		if i == 0 {
			result.stdout = output
		} else {
			result.stderr = output
		}
	}

	failed := stage != "run" && (result.exit_code != 0 || result.signal != 0)
	if failed {
		fmt.fprintf(
			os.stderr,
			"%s failed (%s): %q\n",
			label,
			termination(result),
			command,
		)
	}
	if failed || (opts.verbose && stage != "run") {
		show_output("stdout", result.stdout)
		show_output("stderr", result.stderr)
	}
	return result, .Failed if failed else .Ok

	wait_worker :: proc(
		command: []string,
		status_path, harness_path: string,
	) -> (
		state: os.Process_State,
		status, diagnostics: []byte,
		err: os.Error,
	) {
		status_file := os.create(status_path) or_return
		defer os.close(status_file)
		harness_file := os.create(harness_path) or_return
		defer os.close(harness_file)

		worker := os.process_start(
			{command = command, stdout = status_file, stderr = harness_file},
		) or_return
		state = os.process_wait(worker) or_return

		status = os.read_entire_file(status_path, context.allocator) or_return
		diagnostics = os.read_entire_file(harness_path, context.allocator) or_return
		return
	}
}

// Keep timeout's status and diagnostics separate from the child's raw wait status and streams.
process_worker :: proc(args: []string) -> int {
	if len(args) < 4 {
		return 2
	}
	// A crashing program should not leave a core file in the caller's directory.
	limit := linux.RLimit{}
	if err := linux.setrlimit(.CORE, &limit); err != .NONE {
		fmt.fprintf(os.stderr, "Could not disable core files: %v\n", err)
		return 2
	}

	files: [3]^os.File
	defer {
		for file in files {
			if file != nil {
				os.close(file)
			}
		}
	}
	for path, i in args[:3] {
		err: os.Error
		if i == 0 {
			files[i], err = os.open(path)
		} else {
			files[i], err = os.create(path)
		}
		if err != nil {
			fmt.fprintf(os.stderr, "Could not open %s: %v\n", path, err)
			return 2
		}
	}
	child, err := os.process_start(
		{
			command = args[3:],
			stdin = files[0],
			stdout = files[1],
			stderr = files[2],
		},
	)
	if err != nil {
		fmt.fprintf(os.stderr, "Could not start %q: %v\n", args[3], err)
		return 2
	}
	state, wait_err := os.process_wait(child)
	if wait_err != nil || !state.exited {
		fmt.fprintf(os.stderr, "Could not wait for %q: %v\n", args[3], wait_err)
		return 2
	}
	fmt.printf("%d %d\n", state.exit_code, state.signal)
	return 0
}

termination :: proc(result: Result) -> string {
	if result.signal != 0 {
		return fmt.aprintf("signal %d", result.signal)
	}
	return fmt.aprintf("exit %d", result.exit_code)
}

compare_stream :: proc(name: string, oracle, port: []byte) -> bool {
	offset := 0
	for offset < min(len(oracle), len(port)) && oracle[offset] == port[offset] {
		offset += 1
	}
	if offset == len(oracle) && offset == len(port) {
		return true
	}
	fmt.printf(
		"%s differs at byte %d (zero-based; oracle %d bytes, port %d bytes)\n",
		name,
		offset,
		len(oracle),
		len(port),
	)
	fmt.printf(
		"  oracle: %s\n  port:   %s\n",
		excerpt(oracle, offset),
		excerpt(port, offset),
	)
	return false
}

excerpt :: proc(data: []byte, offset: int) -> string {
	if offset == len(data) {
		return "EOF"
	}
	return fmt.aprintf("%q", string(data[offset:min(offset + 64, len(data))]))
}

show_output :: proc(name: string, data: []byte) {
	if len(data) != 0 {
		fmt.fprintf(os.stderr, "%s:\n%s", name, string(data))
		if data[len(data) - 1] != '\n' {
			fmt.fprintln(os.stderr)
		}
	}
}
