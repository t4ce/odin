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
tui_compile_formatter :: proc() -> (ok: bool, blueprint_path: string) {
	directory := ".odinc-examples/formatter"
	source_path := ".odinc-examples/formatter/main.odin"
	object_path := ".odinc-examples/formatter/formatter.o"
	blueprint_path = ".odinc-examples/formatter/formatter.bp"
	if platform.create_dir_all(directory) != .None do return false, blueprint_path
	err := host.api->write_file(source_path, transmute([]u8)EMBEDDED_FORMATTER_SOURCE)
	if err != .None do return false, blueprint_path

	args := [?]string{
		"build",
		directory,
		"-build-mode:obj",
		strings.concatenate({"-out:", object_path}),
		"-target:freestanding_amd64_sysv",
		"-no-thread-local",
		"-thread-count:1",
		"-no-threaded-checker",
		"-ignore-warnings",
		"-define:TRUEOS=true",
	}
	defer delete(args[3], runtime.heap_allocator())
	saved_context := context
	status := run(args[:])
	context = saved_context
	if status != 0 do return false, blueprint_path

	object, read_err := host.api->read_file(object_path, runtime.heap_allocator())
	if read_err != .None do return false, blueprint_path
	defer delete(object, runtime.heap_allocator())
	blueprint := wrap_blueprint(object, runtime.heap_allocator())
	defer delete(blueprint, runtime.heap_allocator())
	return host.api->write_file(blueprint_path, blueprint) == .None, blueprint_path
}

@(private = "file")
tui_launch_formatter :: proc(blueprint_path: string) -> bool {
	heap := runtime.heap_allocator()
	data, read_err := host.api->read_file(blueprint_path, heap)
	if read_err != .None do return false
	defer delete(data, heap)
	if platform.create_dir_all("common/odinc") != .None do return false
	destination := "common/odinc/formatter.bp"
	if host.api->write_file(destination, data) != .None do return false
	payload := strings.concatenate({"./", destination, "\x00\x00headless"}, heap)
	defer delete(payload, heap)
	return platform.launch_script(transmute([]u8)payload)
}

@(private = "file")
tui_draw :: proc(cols, rows: int, status: string, built: bool) -> bool {
	if cols < 32 || rows < 8 do return false
	buffer: [4096]u8
	text := fmt.bprintf(
		buffer[:],
		"\x1b[?25l\x1b[2J\x1b[H" +
			"odinc - TRUEOS native compiler\n" +
			"────────────────────────────────────────\n" +
			"> formatter                         [core:fmt]\n" +
			"  A small executable formatter example.\n" +
			"\n" +
			"  Enter  compile formatter.o and formatter.bp\n" +
			"  r      queue formatter.bp in its own VM\n" +
			"  q      quit\n" +
			"\n" +
			"%s\n" +
			"\n" +
			"Output: %s\n",
		status,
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
			if !tui_draw(int(cols), int(rows), status, built) do return 1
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
			status = "Compiling embedded formatter example..."
			tui_draw(int(cols), int(rows), status, built)
			ok, output := tui_compile_formatter()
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
		}
		dirty = true
	}
	return 0
}
