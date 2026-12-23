package checker

import "../host"
import "core:mem"
import "core:strings"

debugf :: proc(format: string, args: ..any) {
	if build_context.show_debug_messages {
		mutex_lock(&debugf_mutex)
		host.eprintf("[DEBUG] ")
		host.eprintf(format, ..args)
		mutex_unlock(&debugf_mutex)
	}
}

string_compare :: proc(a, b: string) -> i32 {
	if raw_data(a) == raw_data(b) {return i32(len(a) - len(b))}
	if raw_data(a) == nil {return -1}
	if raw_data(b) == nil {return +1}
	res := i32(mem.compare_ptrs(raw_data(a), raw_data(b), min(len(a), len(b))))
	if res == 0 {res = i32(len(a) - len(b))}
	return res
}

filename_from_path :: proc(s: string) -> string {
	for i := len(s) - 1; i >= 0; i -= 1 {
		if s[i] == '/' || s[i] == '\\' {break}
		if s[i] == '.' {return s[:i]}
	}
	return ""
}

ATTRIBUTE_USER_TAG_NAME :: "tag"

checker_trim_whitespace :: proc(str: string) -> string {
	str := strings.trim_right(str, " \t\n\r")
	str = strings.trim_right(str, "\x00")
	return strings.trim_left(str, " \t\n\r")
}
