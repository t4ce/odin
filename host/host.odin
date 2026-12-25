// The compiler's only way to reach the operating system. checker, backend, pool
// and parser call `api`; the driver (main.odin) implements it, so those
// packages build for targets without an OS such as freestanding_wasm32.
package host

import "base:runtime"
import "core:fmt"

Thread :: distinct uintptr
Stream :: enum u8 {
	Stdout,
	Stderr,
}
Api :: struct {
	// General purpose heap.
	allocator:     runtime.Allocator,
	reserve:       proc(a: ^Api, size: uint) -> ([]u8, runtime.Allocator_Error),
	commit:        proc(a: ^Api, ptr: rawptr, size: uint) -> runtime.Allocator_Error,
	decommit:      proc(a: ^Api, ptr: rawptr, size: uint),
	release:       proc(a: ^Api, ptr: rawptr, size: uint),
	// Must be safe to call concurrently; one call is one message.
	write:         proc(a: ^Api, stream: Stream, data: []u8),
	cpu_count:     proc(a: ^Api) -> int,
	// Wall clock, nanoseconds since the unix epoch.
	time_now:      proc(a: ^Api) -> i64,
	// Monotonic nanoseconds, for profiling.
	tick_now:      proc(a: ^Api) -> i64,
	// Runs `entry(data)` on a new thread, which starts with a default context.
	// A host without threads returns `ok = false`; the pool then runs
	// single-threaded. It must not run `entry` synchronously instead: a pool
	// worker's `entry` does not return while the pool runs.
	thread_start:  proc(a: ^Api, entry: proc(data: rawptr), data: rawptr) -> (t: Thread, ok: bool),
	// Waits for the thread to finish and releases it.
	thread_join:   proc(a: ^Api, t: Thread),
}

// Set by the driver before anything else runs.
api: ^Api

path_exists :: proc(path: string) -> bool {
	_, err := source_stat(path)
	return err == .None
}

path_is_directory :: proc(path: string) -> bool {
	st, err := source_stat(path)
	return err == .None && st.is_dir
}

// Printing. Formats into a stack buffer, or the heap for long messages, then
// writes the whole message at once.

@(private)
PRINT_BUFFER_SIZE :: 1024

@(private)
write_string :: proc(stream: Stream, s: string) {
	api->write(stream, transmute([]u8)s)
}

@(private)
writef :: proc(stream: Stream, newline: bool, format: string, args: []any) {
	buf: [PRINT_BUFFER_SIZE]u8
	s := fmt.bprintf(buf[:], format, ..args, newline = newline)
	if len(s) < len(buf) {
		write_string(stream, s)
		return
	}
	s = fmt.aprintf(format, ..args, allocator = api.allocator, newline = newline)
	write_string(stream, s)
	delete(s, api.allocator)
}

@(private)
writeln :: proc(stream: Stream, newline: bool, sep: string, args: []any) {
	buf: [PRINT_BUFFER_SIZE]u8
	s := fmt.bprint(buf[:], ..args, sep = sep) if !newline else fmt.bprintln(buf[:], ..args, sep = sep)
	if len(s) < len(buf) {
		write_string(stream, s)
		return
	}
	if newline {
		s = fmt.aprintln(..args, sep = sep, allocator = api.allocator)
	} else {
		s = fmt.aprint(..args, sep = sep, allocator = api.allocator)
	}
	write_string(stream, s)
	delete(s, api.allocator)
}

eprintf :: proc(format: string, args: ..any) {writef(.Stderr, false, format, args)}
eprintfln :: proc(format: string, args: ..any) {writef(.Stderr, true, format, args)}
eprint :: proc(args: ..any, sep := " ") {writeln(.Stderr, false, sep, args)}
eprintln :: proc(args: ..any, sep := " ") {writeln(.Stderr, true, sep, args)}
printf :: proc(format: string, args: ..any) {writef(.Stdout, false, format, args)}
print :: proc(args: ..any, sep := " ") {writeln(.Stdout, false, sep, args)}
println :: proc(args: ..any, sep := " ") {writeln(.Stdout, true, sep, args)}

// Time, for profiling.

Tick :: distinct i64
Duration :: distinct i64 // nanoseconds

tick_now :: proc() -> Tick {return Tick(api->tick_now())}
tick_diff :: proc(start, end: Tick) -> Duration {return Duration(end - start)}
tick_since :: proc(start: Tick) -> Duration {return tick_diff(start, tick_now())}
duration_milliseconds :: proc(d: Duration) -> f64 {return f64(d) / 1e6}
