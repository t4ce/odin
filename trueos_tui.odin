#+build freestanding
package odinc2

import "base:runtime"
import "core:fmt"
import "core:mem"
import "core:strings"
import "host"
import "platform"

@(private = "file")
Blueprint_Header :: struct {
	magic:       [4]u8,
	version:     u16,
	flags:       u16,
	entry:       u64,
	payload_len: u32,
	raw_len:     u32,
}

@(private = "file")
wrap_blueprint :: proc(object: []u8, allocator: runtime.Allocator) -> []u8 {
	#assert(size_of(Blueprint_Header) == 24)
	assert(len(object) <= int(max(u32)))
	// RAW | argv-v1 | filesystem-independent. A zero entry selects ELF main.
	header := Blueprint_Header{{'T', 'R', 'B', 'P'}, 1, 0x601, 0, u32(len(object)), u32(len(object))}
	result := make([]u8, size_of(header) + len(object), allocator)
	copy(result[:size_of(header)], mem.ptr_to_bytes(&header))
	copy(result[size_of(header):], object)
	return result
}

@(private = "file")
tui_compile_formatter :: proc(parallelity: host.Parallelity) -> (ok: bool, blueprint_path: string) {
	directory := ".odinc-examples/formatter"
	source_path := ".odinc-examples/formatter/main.odin"
	object_path := ".odinc-examples/formatter/formatter.o"
	blueprint_path = ".odinc-examples/formatter/formatter.bp"
	if platform.create_dir_all(directory) != .None do return false, blueprint_path
	err := platform.write_file_atomic(source_path, transmute([]u8)EMBEDDED_FORMATTER_SOURCE, runtime.heap_allocator())
	if err != .None do return false, blueprint_path

	parallelity_flag := "-parallelity:1"
	switch host.parallelity_lanes(parallelity) {
	case 2: parallelity_flag = "-parallelity:2"
	case 4: parallelity_flag = "-parallelity:4"
	case 8: parallelity_flag = "-parallelity:8"
	}
	args := [?]string{
		"build",
		directory,
		"-build-mode:obj",
		strings.concatenate({"-out:", object_path}),
		"-target:freestanding_amd64_sysv",
		"-no-thread-local",
		parallelity_flag,
		"-ignore-warnings",
		"-define:TRUEOS=true",
	}
	defer delete(args[3], runtime.heap_allocator())
	saved_context := context
	status := run(args[:])
	context = saved_context
	if status != 0 do return false, blueprint_path

	object, read_err := host.source_read_file(object_path, runtime.heap_allocator())
	if read_err != .None do return false, blueprint_path
	defer delete(object, runtime.heap_allocator())
	blueprint := wrap_blueprint(object, runtime.heap_allocator())
	defer delete(blueprint, runtime.heap_allocator())
	return platform.write_file_atomic(blueprint_path, blueprint, runtime.heap_allocator()) == .None, blueprint_path
}

@(private = "file")
tui_launch_formatter :: proc(blueprint_path: string) -> bool {
	heap := runtime.heap_allocator()
	data, read_err := host.source_read_file(blueprint_path, heap)
	if read_err != .None do return false
	defer delete(data, heap)
	if platform.create_dir_all("common/odinc") != .None do return false
	destination := "common/odinc/formatter.bp"
	if platform.write_file_atomic(destination, data, heap) != .None do return false
	payload := strings.concatenate({"./", destination, "\x00\x00headless"}, heap)
	defer delete(payload, heap)
	return platform.launch_script(transmute([]u8)payload)
}

@(private = "file")
tui_sdk_installed :: proc() -> bool {
	_, found := find_trueos_sdk_root(runtime.heap_allocator())
	return found
}

@(private = "file")
tui_install_sdk :: proc() -> bool {
	if !host.path_exists(SDK_ARCHIVE_PATH) do return false
	unpack := platform.unpack_archive(SDK_ARCHIVE_PATH, ".")
	if unpack == 0 || !platform.wait_archive(unpack) do return false
	_ = platform.trueos_cabi_archive_discard(unpack)
	_, found := find_trueos_sdk_root(runtime.heap_allocator())
	return found
}

@(private = "file")
tui_draw :: proc(cols, rows: int, status: string, built: bool, parallelity: host.Parallelity) -> bool {
	if cols < 32 || rows < 8 do return false
	buffer: [4096]u8
	text := fmt.bprintf(
		buffer[:],
		"\x1b[?25l\x1b[2J\x1b[H" +
			"odinc - TRUEOS native compiler\r\n" +
			"────────────────────────────────────────\r\n" +
			"> formatter                         [core:fmt]\r\n" +
			"  A small executable formatter example.\r\n" +
			"\r\n" +
			"  Enter  compile formatter.o and formatter.bp\r\n" +
			"  r      queue formatter.bp in its own VM\r\n" +
			"  d      unpack the local Odin release archive\r\n" +
			"  p      parallelity: %d lane(s)\r\n" +
			"  q      quit\r\n" +
			"\r\n" +
			"%s\r\n" +
			"\r\n" +
			"Output: %s\r\n",
		status,
		host.parallelity_lanes(parallelity),
		".odinc-examples/formatter/formatter.bp" if built else "not built",
	)
	platform.write(1, transmute([]u8)text)
	return true
}

run_tui :: proc() -> int {
	epoch: u64
	if !platform.terminal_acquire(&epoch) {
		fmt.eprintln("odinc: the compiler TUI needs a terminal; pass check/build arguments for batch mode")
		return 1
	}
	defer {
		platform.write(1, transmute([]u8)string("\x1b[0m\x1b[?25h\x1b[?1049l"))
		platform.terminal_release(epoch)
	}
	platform.write(1, transmute([]u8)string("\x1b[?1049h"))
	status := "Ready. Press Enter to compile the formatter example."
	built := false
	parallelity := host.Parallelity(1)
	sdk_installed := tui_sdk_installed()
	if !sdk_installed do status = "Odin SDK missing. Press d to unpack the local release archive."
	generation: u64
	last_cols, last_rows: u32
	dirty := true
	for !platform.stop_requested() {
		observed: u64
		cols, rows: u32
		if !platform.terminal_snapshot(&observed, &cols, &rows) {
			dirty = true
			platform.sleep_ms(25)
			continue
		}
		if observed != generation || cols != last_cols || rows != last_rows {
			generation, last_cols, last_rows = observed, cols, rows
			dirty = true
		}
		if platform.terminal_acquire(&epoch) do generation = observed
		if dirty {
			if !tui_draw(int(cols), int(rows), status, built, parallelity) do return 1
			dirty = false
		}
		key := platform.read_key()
		if key < 0 {
			platform.sleep_ms(20)
			continue
		}
		switch key {
		case 'q', 'Q', 3:
			return 0
		case 10, 13:
			if built {
				status = "Formatter already compiled. Press q to quit."
				break
			}
			if !sdk_installed {
				status = "Install the Odin source seed first with d."
				break
			}
			status = "Compiling embedded formatter example..."
			tui_draw(int(cols), int(rows), status, built, parallelity)
			ok, output := tui_compile_formatter(parallelity)
			built = ok
			if ok {
				if tui_launch_formatter(output) {
					status = "Compiled and queued formatter.bp in its own VM."
				} else {
					status = "Compiled formatter.bp, but the launch request failed."
				}
			} else {
				status = "Compilation failed; the compiler diagnostics are above."
			}
		case 'r', 'R':
			if !built {
				status = "Compile the formatter first with Enter."
			} else if tui_launch_formatter(".odinc-examples/formatter/formatter.bp") {
				status = "Formatter queued in its own VM."
			} else {
				status = "Launch request failed; see the system log."
			}
		case 'd', 'D':
			status = "Unpacking the local Odin release archive..."
			tui_draw(int(cols), int(rows), status, built, parallelity)
			sdk_installed = tui_install_sdk()
			if sdk_installed {
				status = "Odin release installed. Press Enter to compile."
			} else {
				status = "Local Odin release archive is missing or invalid."
			}
		case 'p', 'P':
			parallelity = host.Parallelity(1) if parallelity == host.Parallelity(8) else host.Parallelity(int(parallelity) * 2)
			status = "Parallelity changed. TRUEOS uses the largest worker set the host can start."
		}
		dirty = true
	}
	return 0
}
