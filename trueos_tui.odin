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
Demo_Kind :: enum u8 {
	Formatter,
	Textlab,
	Mathlab,
}

@(private = "file")
Demo :: struct {
	kind:           Demo_Kind,
	name:           string,
	packages:       string,
	summary:        string,
	source:         string,
	source_path:    string,
	object_path:    string,
	blueprint_path: string,
	launch_path:    string,
}

@(private = "file")
DEMOS := [?]Demo{
	{
		kind = .Formatter,
		name = "formatter",
		packages = "core:fmt",
		summary = "Format a small text report.",
		source = EMBEDDED_FORMATTER_SOURCE,
		source_path = ".odinc-examples/formatter/main.odin",
		object_path = ".odinc-examples/formatter/formatter.o",
		blueprint_path = ".odinc-examples/formatter/formatter.bp",
		launch_path = "common/odinc/formatter.bp",
	},
	{
		kind = .Textlab,
		name = "textlab",
		packages = "core:fmt + core:strings + core:unicode/utf8",
		summary = "Count words and Unicode runes.",
		source = EMBEDDED_TEXTLAB_SOURCE,
		source_path = ".odinc-examples/textlab/main.odin",
		object_path = ".odinc-examples/textlab/textlab.o",
		blueprint_path = ".odinc-examples/textlab/textlab.bp",
		launch_path = "common/odinc/textlab.bp",
	},
	{
		kind = .Mathlab,
		name = "mathlab",
		packages = "core:fmt + core:math + core:slice",
		summary = "Sort samples and compute statistics.",
		source = EMBEDDED_MATHLAB_SOURCE,
		source_path = ".odinc-examples/mathlab/main.odin",
		object_path = ".odinc-examples/mathlab/mathlab.o",
		blueprint_path = ".odinc-examples/mathlab/mathlab.bp",
		launch_path = "common/odinc/mathlab.bp",
	},
}

@(private = "file")
wrap_blueprint :: proc(object: []u8, allocator: runtime.Allocator) -> []u8 {
	#assert(size_of(Blueprint_Header) == 24)
	assert(len(object) <= int(max(u32)))
	header := Blueprint_Header{{'T', 'R', 'B', 'P'}, 1, 0x601, 0, u32(len(object)), u32(len(object))}
	result := make([]u8, size_of(header) + len(object), allocator)
	copy(result[:size_of(header)], mem.ptr_to_bytes(&header))
	copy(result[size_of(header):], object)
	return result
}

@(private = "file")
tui_dir :: proc(path: string) -> string {
	if i := strings.last_index_byte(path, '/'); i >= 0 do return path[:i]
	return "."
}

@(private = "file")
tui_compile_example :: proc(demo: Demo, parallelity: host.Parallelity) -> (ok: bool, blueprint_path: string) {
	blueprint_path = demo.blueprint_path
	if platform.create_dir_all(tui_dir(demo.object_path)) != .None do return false, blueprint_path
	driver_set_memory_entry(transmute([]u8)demo.source, demo.source_path)

	parallelity_flag := "-parallelity:1"
	switch host.parallelity_lanes(parallelity) {
	case 2: parallelity_flag = "-parallelity:2"
	case 4: parallelity_flag = "-parallelity:4"
	case 8: parallelity_flag = "-parallelity:8"
	}
	args := [?]string{
		"build",
		"@memory",
		"-build-mode:obj",
		strings.concatenate({"-out:", demo.object_path}),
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

	object, read_err := platform.read_file(demo.object_path, runtime.heap_allocator())
	if read_err != .None do return false, blueprint_path
	defer delete(object, runtime.heap_allocator())
	blueprint := wrap_blueprint(object, runtime.heap_allocator())
	defer delete(blueprint, runtime.heap_allocator())
	return platform.write_file_atomic(demo.blueprint_path, blueprint, runtime.heap_allocator()) == .None, blueprint_path
}

@(private = "file")
tui_launch_example :: proc(demo: Demo, blueprint_path: string) -> bool {
	heap := runtime.heap_allocator()
	data, read_err := platform.read_file(blueprint_path, heap)
	if read_err != .None do return false
	defer delete(data, heap)
	if platform.create_dir_all("common/odinc") != .None do return false
	if platform.write_file_atomic(demo.launch_path, data, heap) != .None do return false
	payload := strings.concatenate({"./", demo.launch_path, "\x00\x00headless"}, heap)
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
	if _, meta_err := platform.metadata(SDK_ARCHIVE_PATH, runtime.heap_allocator()); meta_err != .None do return false
	unpack := platform.unpack_archive(SDK_ARCHIVE_PATH, ".")
	if unpack == 0 || !platform.wait_archive(unpack) do return false
	_ = platform.trueos_cabi_archive_discard(unpack)
	_, found := find_trueos_sdk_root(runtime.heap_allocator())
	return found
}

@(private = "file")
demo_built :: proc(mask: u32, kind: Demo_Kind) -> bool {
	return mask & (u32(1) << u32(kind)) != 0
}

@(private = "file")
demo_mark_built :: proc(mask: ^u32, kind: Demo_Kind) {
	mask^ |= u32(1) << u32(kind)
}

@(private = "file")
demo_marker :: proc(selected: int, kind: Demo_Kind) -> string {
	return ">" if selected == int(kind) else " "
}

@(private = "file")
tui_draw :: proc(cols, rows: int, status: string, built: u32, parallelity: host.Parallelity, selected: int) -> bool {
	if cols < 32 || rows < 18 do return false
	selected_demo := DEMOS[selected]
	output := selected_demo.blueprint_path if demo_built(built, selected_demo.kind) else "not built"
	buffer: [4096]u8
	text := fmt.bprintf(
		buffer[:],
		"\x1b[?25l\x1b[2J\x1b[H" +
			"odinc - TRUEOS native compiler\r\n" +
			"────────────────────────────────────────\r\n" +
			"%s formatter   [core:fmt]\r\n" +
			"    Format a small text report.\r\n" +
			"%s textlab     [core:fmt + strings + unicode/utf8]\r\n" +
			"    Count words and Unicode runes.\r\n" +
			"%s mathlab     [core:fmt + math + slice]\r\n" +
			"    Sort samples and compute statistics.\r\n" +
			"\r\n" +
			"  j/k, 1-3  select example\r\n" +
			"  Enter      compile selected example\r\n" +
			"  r          queue selected Blueprint\r\n" +
			"  d          unpack local Odin release archive\r\n" +
			"  p          parallelity: %d lane(s)\r\n" +
			"  q          quit\r\n" +
			"\r\n" +
			"%s\r\n" +
			"\r\n" +
			"Output: %s\r\n",
		demo_marker(selected, .Formatter), demo_marker(selected, .Textlab), demo_marker(selected, .Mathlab),
		host.parallelity_lanes(parallelity),
		status,
		output,
	)
	platform.write(1, transmute([]u8)text)
	return true
}

@(private = "file")
selected_change_status :: proc(demo: Demo) -> string {
	#partial switch demo.kind {
	case .Formatter: return "Selected formatter. Press Enter to compile."
	case .Textlab:   return "Selected textlab. Press Enter to compile."
	case .Mathlab:   return "Selected mathlab. Press Enter to compile."
	}
	return "Selected example. Press Enter to compile."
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
	status := "Ready. Select an example and press Enter to compile it."
	built: u32
	parallelity := host.Parallelity(1)
	selected: int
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
			if !tui_draw(int(cols), int(rows), status, built, parallelity, selected) do return 1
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
		case 'j', 'J':
			selected = (selected + 1) % len(DEMOS)
			status = selected_change_status(DEMOS[selected])
		case 'k', 'K':
			selected = (selected + len(DEMOS) - 1) % len(DEMOS)
			status = selected_change_status(DEMOS[selected])
		case '1', '2', '3':
			selected = int(key - '1')
			status = selected_change_status(DEMOS[selected])
		case 10, 13:
			demo := DEMOS[selected]
			if demo_built(built, demo.kind) {
				status = "Selected example is already compiled."
				break
			}
			if !sdk_installed {
				status = "Install the Odin source seed first with d."
				break
			}
			status = "Compiling selected embedded example..."
			tui_draw(int(cols), int(rows), status, built, parallelity, selected)
			ok, output := tui_compile_example(demo, parallelity)
			if ok {
				demo_mark_built(&built, demo.kind)
				if tui_launch_example(demo, output) {
					status = "Compiled and queued selected Blueprint."
				} else {
					status = "Compiled selected Blueprint, but launch failed."
				}
			} else {
				status = "Compilation failed; the compiler diagnostics are above."
			}
		case 'r', 'R':
			demo := DEMOS[selected]
			if !demo_built(built, demo.kind) {
				status = "Compile the selected example first with Enter."
			} else if tui_launch_example(demo, demo.blueprint_path) {
				status = "Selected Blueprint queued in its own VM."
			} else {
				status = "Launch request failed; see the system log."
			}
		case 'd', 'D':
			status = "Unpacking the local Odin release archive..."
			tui_draw(int(cols), int(rows), status, built, parallelity, selected)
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
