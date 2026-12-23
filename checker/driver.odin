package checker

// main.cpp

init_global_thread_pool :: proc() {
	thread_count := max(build_context.thread_count, 1)
	worker_count := thread_count // +1
	thread_pool_init(&global_thread_pool, worker_count, "ThreadPoolWorker")
	// The host may start fewer threads than asked; everything after uses the
	// count the pool really has.
	build_context.thread_count = thread_pool_thread_count(&global_thread_pool)
}

check_defines :: proc(bc: ^BuildContext, c: ^Checker) {
	for entry in bc.defined_values.entries {
		name := entry.key
		found := false
		for &def in c.info.defineables {
			if def.name == name {
				found = true
				break
			}
		}
		if !found {
			begin_error_block()
			defer end_error_block()
			warning((^Ast)(nil), "given -define:%s is unused in the project", name)
			if !global_ignore_warnings() {
				error_line(
					"\tSuggestion: use the -show-defineables flag for an overview of the possible defines\n",
				)
			}
		}
	}
}

// NOTE(Jeroen): Naively turns a Path into a string.
path_to_string :: proc(a: Allocator, path: Path) -> string {
	if len(path.basename) + len(path.name) + len(path.ext) == 0 {
		return ""
	}
	n := len(path.basename) + 1 + len(path.name) + 1
	if len(path.ext) > 0 {
		n += len(path.ext) + 1
	}
	str := make([]u8, n, a)
	i := copy(str, transmute([]u8)path.basename)
	str[i] = '/'
	i += 1
	i += copy(str[i:], transmute([]u8)path.name)
	if len(path.ext) > 0 {
		str[i] = '.'
		i += 1
		i += copy(str[i:], transmute([]u8)path.ext)
	}
	str[i] = 0
	return string(str[:i])
}
