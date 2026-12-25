package host

Library_Collection :: struct {
	name: string,
	path: string,
}

// Maximum number of compiler execution lanes, including the calling thread.
// The host may provide fewer workers; the compiler uses the actual pool size.
Parallelity :: distinct int

parallelity_lanes :: proc(p: Parallelity) -> int {
	return max(int(p), 1)
}

// Integration is a snapshot computed by the driver before compilation starts.
// Compiler packages consume explicit values from this structure and never
// inspect the process environment or terminal themselves.
Integration :: struct {
	odin_root:               string,
	error_pos_style:         string,
	android_ndk:             string,
	android_ndk_toolchain:   string,
	android_sdk:             string,
	ansi_colors:             bool,
	profile_frontend:        bool,
	profile_backend:         bool,
	trace_backend:           bool,
	profile_backend_inline:  bool,
	library_collections:     [dynamic]Library_Collection,
	sandbox_roots:           [dynamic]string,
}

integration: Integration
