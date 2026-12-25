package checker

import "../host"
import "core:strings"

path_last_element_spelled :: proc(s: string) -> string {
	s := s
	for len(s) > 1 && path_is_separator_spelled(s[len(s) - 1]) {
		when ODIN_OS == .Windows {
			if len(s) == 3 && s[1] == ':' {break}
		}
		s = s[:len(s) - 1]
	}
	i := len(s)
	for i > 0 && !path_is_separator_spelled(s[i - 1]) {
		when ODIN_OS == .Windows {
			if i == 2 && s[1] == ':' {break}
		}
		i -= 1
	}
	return s[i:]
}

path_is_separator_spelled :: proc(c: u8) -> bool {
	when ODIN_OS == .Windows {
		return c == '/' || c == '\\'
	} else {
		return c == '/'
	}
}

path_to_full_path :: proc(a: Allocator, path: string) -> string {
	return strings.clone(path, a)
}

path_is_directory :: proc(path: string) -> bool {
	return false
}

path_extension :: proc(str: string) -> string {
	i := len(str)
	for i > 0 {
		i -= 1
		if str[i] == '/' || str[i] == '\\' {break}
		if str[i] == '.' {return str[i:]}
	}
	return ""
}
