package checker

import "../host"
import "base:intrinsics"
import core_fmt "core:fmt"
import "core:slice"
import "core:strings"
import "core:sync"
import "core:unicode/utf8"

begin_error_mute :: proc() {
	global_error_context.mute_depth += 1
}
end_error_mute :: proc() {
	assert(global_error_context.mute_depth > 0)
	global_error_context.mute_depth -= 1
}
error_mute_count :: proc() -> i64 {
	return global_error_context.mute_count
}
error_thread_count :: proc() -> i64 {
	return global_error_context.error_count + global_error_context.mute_count
}
error_count_again :: proc() {
	if global_error_context.mute_depth > 0 {
		global_error_context.mute_count += 1
	} else {
		global_error_context.error_count += 1
	}
}
is_error_muted :: proc() -> bool {
	return global_error_context.mute_depth > 0
}

set_caret_label :: proc(text: cstring) {
	caret := &global_error_context.caret
	caret.label_vertical = false
	if text == nil {
		caret.label[0] = 0
	} else {
		s := string(text)
		n := min(len(s), len(caret.label) - 1)
		copy(caret.label[:n], transmute([]u8)s[:n])
		caret.label[n] = 0
	}
}
set_caret_label_vertical :: proc(text: cstring) {
	set_caret_label(text)
	global_error_context.caret.label_vertical = true
}
set_caret_secondary :: proc(pos, end: TokenPos, text: cstring) {
	caret := &global_error_context.caret
	caret.sec_present = text != nil
	caret.sec_pos = pos
	caret.sec_end = end
	s := string(text) if text != nil else ""
	n := min(len(s), len(caret.sec_label) - 1)
	copy(caret.sec_label[:n], transmute([]u8)s[:n])
	caret.sec_label[n] = 0
}

push_error_value :: proc(
	pos: TokenPos,
	kind: ErrorValueKind = ErrorValue_Error,
) {
	assert(
		!sync.atomic_load(&global_error_collector.curr_error_value_set),
		"Possible race condition in error handling system, please report this with an issue",
	)
	ev := ErrorValue {
		kind = kind,
		pos  = pos,
	}
	ev.msg.allocator = heap_allocator()
	global_error_collector.curr_error_value = ev
	sync.atomic_store(&global_error_collector.curr_error_value_set, true)
}
pop_error_value :: proc() {
	mutex_lock(&global_error_collector.mutex)
	if sync.atomic_load(&global_error_collector.curr_error_value_set) {
		insts := &global_error_context.instantiations
		if (insts.proc_ != nil || insts.records != nil) &&
		   global_error_collector.curr_error_value.kind == ErrorValue_Error {
			error_out_instantiations()
		}
		if global_error_context.hold {
			append(
				&global_error_collector.held_error_values,
				global_error_collector.curr_error_value,
			)
		} else {
			append(
				&global_error_collector.error_values,
				global_error_collector.curr_error_value,
			)
		}
		global_error_collector.curr_error_value = {}
		sync.atomic_store(&global_error_collector.curr_error_value_set, false)
	}
	mutex_unlock(&global_error_collector.mutex)
}
try_pop_error_value :: proc() {
	if !sync.atomic_load(&global_error_collector.in_block) {
		pop_error_value()
	}
}
get_error_value :: proc() -> ^ErrorValue {
	assert(
		sync.atomic_load(&global_error_collector.curr_error_value_set),
		"Possible race condition in error handling system, please report this with an issue",
	)
	return &global_error_collector.curr_error_value
}

any_errors :: proc() -> bool {
	return sync.atomic_load(&global_error_collector.count) != 0
}
any_warnings :: proc() -> bool {
	return sync.atomic_load(&global_error_collector.warning_count) != 0
}
init_global_error_collector :: proc() {
	global_error_collector.error_values = make(
		[dynamic]ErrorValue,
		heap_allocator(),
	)
	global_error_collector.held_error_values = make(
		[dynamic]ErrorValue,
		heap_allocator(),
	)
	global_file_path_strings = make([dynamic]string, 1, 4096, heap_allocator())
	global_files = make([dynamic]^AstFile, 1, 4096, heap_allocator())
}

set_file_path_string :: proc(index: i32, path: string) -> bool {
	ok := false
	assert(index >= 0)
	// mutex_lock(&global_error_collector.path_mutex);
	mutex_lock(&global_files_mutex)
	if int(index) >= len(global_file_path_strings) {
		resize(&global_file_path_strings, int(index) + 1)
	}
	prev := global_file_path_strings[index]
	if len(prev) == 0 {
		global_file_path_strings[index] = path
		ok = true
	}
	mutex_unlock(&global_files_mutex)
	// mutex_unlock(&global_error_collector.path_mutex);
	return ok
}
thread_safe_set_ast_file_from_id :: proc(index: i32, file: ^AstFile) -> bool {
	ok := false
	assert(index >= 0)
	// mutex_lock(&global_error_collector.path_mutex);
	mutex_lock(&global_files_mutex)
	if int(index) >= len(global_files) {
		resize(&global_files, int(index) + 1)
	}
	prev := global_files[index]
	if prev == nil {
		global_files[index] = file
		ok = true
	}
	mutex_unlock(&global_files_mutex)
	// mutex_unlock(&global_error_collector.path_mutex);
	return ok
}
get_file_path_string :: proc(index: i32) -> string {
	assert(index >= 0)
	// mutex_lock(&global_error_collector.path_mutex);
	mutex_lock(&global_files_mutex)
	path: string
	if int(index) < len(global_file_path_strings) {
		path = global_file_path_strings[index]
	}
	mutex_unlock(&global_files_mutex)
	// mutex_unlock(&global_error_collector.path_mutex);
	return path
}
thread_safe_get_ast_file_from_id :: proc(index: i32) -> ^AstFile {
	assert(index >= 0)
	// mutex_lock(&global_error_collector.path_mutex);
	mutex_lock(&global_files_mutex)
	file: ^AstFile
	if int(index) < len(global_files) {
		file = global_files[index]
	}
	mutex_unlock(&global_files_mutex)
	// mutex_unlock(&global_error_collector.path_mutex);
	return file
}

// use AFTER PARSER
thread_unsafe_get_ast_file_from_id :: proc(index: i32) -> ^AstFile {
	assert(index >= 0)
	file: ^AstFile
	if int(index) < len(global_files) {
		file = global_files[index]
	}
	return file
}

default_error_out_va :: proc(fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {
		// NOTE(bill): the error this would continue was muted, so there is no current error value
		return
	}
	text := core_fmt.aprintf(string(fmt), ..va, allocator = heap_allocator())
	defer delete(text, heap_allocator())
	n := len(text)
	if n > 0 {
		ev := get_error_value()
		if terse_errors() {
			for i := 0; i < n && !ev.seen_newline; i += 1 {
				c := text[i]
				if c == '\n' {
					ev.seen_newline = true
				}
				append(&ev.msg, c)
			}
		} else {
			append(&ev.msg, text)
		}
	}
}
error_out_va := default_error_out_va
begin_error_block :: proc() {
	mutex_lock(&global_error_collector.mutex)
	sync.atomic_store(&global_error_collector.in_block, true)
}
end_error_block :: proc() {
	pop_error_value()
	sync.atomic_store(&global_error_collector.in_block, false)
	mutex_unlock(&global_error_collector.mutex)
}
error_out :: proc(fmt: cstring, args: ..any) {
	error_out_va(fmt, args)
}

terminal_set_colours :: proc(
	style: TerminalStyle,
	foreground: TerminalColour,
) {
	if has_ansi_terminal_colours() {
		ss := "0"
		switch style {
		case TerminalStyle_Normal:
			ss = "0"
		case TerminalStyle_Bold:
			ss = "1"
		case TerminalStyle_Underline:
			ss = "4"
		}
		switch foreground {
		case TerminalColour_White:
			error_out("\x1b[%s;37m", ss)
		case TerminalColour_Red:
			error_out("\x1b[%s;31m", ss)
		case TerminalColour_Yellow:
			error_out("\x1b[%s;33m", ss)
		case TerminalColour_Green:
			error_out("\x1b[%s;32m", ss)
		case TerminalColour_Cyan:
			error_out("\x1b[%s;36m", ss)
		case TerminalColour_Blue:
			error_out("\x1b[%s;34m", ss)
		case TerminalColour_Purple:
			error_out("\x1b[%s;35m", ss)
		case TerminalColour_Black:
			error_out("\x1b[%s;30m", ss)
		case TerminalColour_Grey:
			error_out("\x1b[%s;90m", ss)
		}
	}
}
terminal_reset_colours :: proc() {
	if has_ansi_terminal_colours() {
		error_out("\x1b[0m")
	}
}
show_error_on_line :: proc(pos, end: TokenPos) -> int {
	get_error_value().end = end

	// Consume the caret annotations now, so they are cleared even on an early return and can never leak
	// onto a later error's line.
	caret := global_error_context.caret
	global_error_context.caret = {}
	if !show_error_line() {
		return -1
	}
	error_start_index_bytes: i32
	the_line := get_file_line_as_string(pos, &error_start_index_bytes)
	defer gb_string_free(the_line)
	if raw_data(the_line.buf) == nil || gb_string_length(the_line) == 0 {
		terminal_set_colours(TerminalStyle_Normal, TerminalColour_Grey)
		error_out("\t( empty line )\n")
		terminal_reset_colours()
		if raw_data(the_line.buf) ==
		   nil {return -1} else {return int(error_start_index_bytes)}
	}

	// These two will be used like an Odin slice later.
	line_text := strings.to_string(the_line)
	line_length_bytes := i32(len(line_text))
	full_line_length_bytes := line_length_bytes
	line_length_runes: i32
	line_length_graphemes: i32
	line_width: i32
	error_start_index_graphemes: i32 = -1
	error_start_width: i32
	error_start_index_runes: i32

	it := utf8.decode_grapheme_iterator_make(line_text)
	for _, g in utf8.decode_grapheme_iterate(&it) {
		if error_start_index_graphemes < 0 &&
		   g.byte_index == int(error_start_index_bytes) {
			error_start_index_graphemes = line_length_graphemes
			error_start_width = line_width
			error_start_index_runes = i32(g.rune_index)
		}
		line_width += i32(g.width)
		line_length_graphemes += 1
	}
	line_length_runes = i32(it.rune_count)

	// The units below are counted in visual, monospace cells.
	MAX_LINE_LENGTH :: 80
	MAX_TAB_WIDTH :: 8
	ELLIPSIS_PADDING :: 8 // `...  ...`
	MIN_LEFT_VIEW :: 8
	// A rough estimate of how many characters we'll insert, at most:
	MAX_INSERTED_WIDTH :: MAX_TAB_WIDTH + ELLIPSIS_PADDING
	MAX_LINE_LENGTH_PADDED :: MAX_LINE_LENGTH - MAX_INSERTED_WIDTH
	if error_start_index_graphemes < 0 {
		error_start_index_graphemes = 0
		error_start_width = 0
		error_start_index_runes = 0
	}
	if error_start_index_graphemes == 0 &&
	   error_start_index_bytes != 0 &&
	   line_length_graphemes != 0 {
		// The error index in graphemes was not found, but we did find a valid Unicode string.
		//
		// This is an edge case where the error is sitting on a newline or the
		// end of the line, as that is the only location we could not have checked.
		error_start_index_graphemes = line_length_graphemes
		error_start_width = line_width
		error_start_index_runes = line_length_runes
	}
	error_out("\t")
	show_right_ellipsis := false
	squiggle_padding: i32
	window_open_bytes: i32
	window_close_bytes: i32
	window_open_width: i32
	if line_width > MAX_LINE_LENGTH_PADDED {
		// Now that we know the line is over the length limit, we have to
		// compose a visual window in which to display the error.
		window_open_graphemes: i32
		window_closed := false
		index: i32
		width_before: i32
		it = utf8.decode_grapheme_iterator_make(
			strings.to_string(the_line)[:full_line_length_bytes],
		)
		for _, g in utf8.decode_grapheme_iterate(&it) {
			if index >= 1 &&
			   index < error_start_index_graphemes &&
			   error_start_width - width_before >= MIN_LEFT_VIEW {
				window_open_graphemes = index
				window_open_width = width_before
				window_open_bytes = i32(g.byte_index)
			}
			if !window_closed &&
			   index >= error_start_index_graphemes &&
			   width_before + i32(g.width) - error_start_width >=
				   MAX_LINE_LENGTH_PADDED - MIN_LEFT_VIEW {
				window_closed = true
				window_close_bytes = i32(g.byte_index)
			}
			width_before += i32(g.width)
			index += 1
		}
		if window_close_bytes == 0 {
			// The window ends at the end of the line.
			window_close_bytes = line_length_bytes
		}
		if !window_closed {
			// Hit the end of the string early on the right side; expand backwards.
			expand_limit := window_open_graphemes
			index = 0
			width_before = 0
			it = utf8.decode_grapheme_iterator_make(
				strings.to_string(the_line)[:full_line_length_bytes],
			)
			for _, g in utf8.decode_grapheme_iterate(&it) {
				if index >= expand_limit {break}
				if index >= 1 && line_width - width_before >= MAX_LINE_LENGTH_PADDED {
					window_open_graphemes = index
					window_open_width = width_before
					window_open_bytes = i32(g.byte_index)
				}
				width_before += i32(g.width)
				index += 1
			}
		}
		core_fmt.assertf(
			window_close_bytes >= window_open_bytes,
			"Error line truncation window has wrong byte indices. (open, close: %d, %d)",
			window_open_bytes,
			window_close_bytes,
		)
		if window_close_bytes != line_length_bytes {show_right_ellipsis = true}
		// Close the window, going left.
		line_length_bytes = window_close_bytes
		// Adjust the slice of text. In Odin, this would be:
		// `line_text = line_text[window_left_bytes:]`
		line_text = line_text[window_open_bytes:]
		line_length_bytes -= window_open_bytes
		assert(line_length_bytes >= 0, "Bounds-checking error: line_length_bytes")
		if window_open_bytes > 0 {
			error_out("... ")
			squiggle_padding += 4
		}
	} else {
		// No truncation needed.
		window_open_bytes = 0
		window_close_bytes = line_length_bytes
	}
	// the width of the graphemes between the window's start and the error
	squiggle_padding += error_start_width - window_open_width
	// Start printing code.
	terminal_set_colours(TerminalStyle_Normal, TerminalColour_White)
	error_out("%s", line_text[:line_length_bytes])
	squiggle_length: i32
	trailing_squiggle := false
	if end.file_id == pos.file_id {
		// The error has an endpoint.
		if end.line > pos.line {
			// Error goes to next line.
			// Always show the ellipsis in this case
			show_right_ellipsis = true
			squiggle_length = line_width - error_start_width
			trailing_squiggle = error_start_index_graphemes < line_length_graphemes
		} else if end.line == pos.line && end.column > pos.column {
			// Error terminates before line end.
			error_end_index_runes :=
				error_start_index_runes + end.column - pos.column
			index: i32
			it = utf8.decode_grapheme_iterator_make(
				strings.to_string(the_line)[:full_line_length_bytes],
			)
			for _, g in utf8.decode_grapheme_iterate(&it) {
				index += 1
				if index <= error_start_index_graphemes {continue}
				if g.rune_index >= int(error_end_index_runes) {
					break
				} else if g.byte_index >= int(window_close_bytes) {
					trailing_squiggle = true
					break
				}
				squiggle_length += i32(g.width)
			}
		}
	}
	if squiggle_length == 0 {
		// The error is at one spot; no range known, or it is empty.
		squiggle_length = 1
	}
	if show_right_ellipsis {error_out(" ...")}

	// Secondary span (drawn to the left of the primary on the same line): compute its padding/width the
	// same way as the primary's, and only draw it if it sits fully to the left within the window.
	sec_pad: i32
	sec_len: i32
	draw_sec :=
		caret.sec_present &&
		caret.sec_pos.line == pos.line &&
		caret.sec_end.line == pos.line
	if draw_sec {
		sec_start_rune :=
			error_start_index_runes + (caret.sec_pos.column - pos.column)
		sec_end_rune :=
			error_start_index_runes + (caret.sec_end.column - pos.column)
		if window_open_bytes > 0 {sec_pad += 4}
		it = utf8.decode_grapheme_iterator_make(
			strings.to_string(the_line)[:full_line_length_bytes],
		)
		for _, g in utf8.decode_grapheme_iterate(&it) {
			if g.byte_index < int(window_open_bytes) {continue}
			if g.rune_index >= int(sec_start_rune) {break}
			sec_pad += i32(g.width)
		}
		it = utf8.decode_grapheme_iterator_make(
			strings.to_string(the_line)[:full_line_length_bytes],
		)
		for _, g in utf8.decode_grapheme_iterate(&it) {
			if g.rune_index < int(sec_start_rune) {continue}
			if g.rune_index >= int(sec_end_rune) {break}
			sec_len += i32(g.width)
		}
		if sec_len < 1 {sec_len = 1}
		if sec_start_rune >= error_start_index_runes ||
		   sec_pad + sec_len > squiggle_padding {
			draw_sec = false // overlaps or is not to the left; skip rather than misalign
		}
	}
	error_out("\n\t")
	printed: i32
	terminal_set_colours(TerminalStyle_Bold, TerminalColour_Green)
	if draw_sec {
		for i := sec_pad - printed; i > 0; i -= 1 {error_out(" ")}
		printed = sec_pad
		error_out("^")
		for k := sec_len - 2; k > 0; k -= 1 {error_out("~")}
		if sec_len >= 2 {error_out("^")}
		printed += sec_len
	}
	for i := squiggle_padding - printed; i > 0; i -= 1 {error_out(" ")}
	if squiggle_length > 0 {
		error_out("^")
		squiggle_length -= 1
	}
	for ; squiggle_length > 1; squiggle_length -= 1 {error_out("~")}
	if squiggle_length > 0 {
		if trailing_squiggle {error_out("~ ...")} else {error_out("^")}
	}
	if caret.label[0] != 0 && !caret.label_vertical {
		terminal_set_colours(TerminalStyle_Normal, TerminalColour_Grey)
		error_out(" %s", string(cstring(&caret.label[0])))
	}
	// NOTE(Feoramund): Specifically print a newline, then reset colours,
	// instead of the other way around. Otherwise the printing mechanism
	// will collapse the newline for reasons currently beyond my ken.
	error_out("\n")
	terminal_reset_colours()
	// A vertical label hangs under its span: `|` then the text, aligned to the span's column. The
	// secondary span takes priority (its label explains the primary); otherwise a vertical primary label.
	vpad: i32 = -1
	vtext: cstring
	if draw_sec && caret.sec_label[0] != 0 {
		vpad = sec_pad
		vtext = cstring(&caret.sec_label[0])
	} else if caret.label_vertical && caret.label[0] != 0 {
		vpad = squiggle_padding
		vtext = cstring(&caret.label[0])
	}
	if vpad >= 0 && vtext != nil && ([^]u8)(vtext)[0] != 0 {
		error_out("\t")
		for i := vpad; i > 0; i -= 1 {error_out(" ")}
		terminal_set_colours(TerminalStyle_Bold, TerminalColour_Green)
		error_out("|\n")
		terminal_reset_colours()
		error_out("\t")
		for i := vpad; i > 0; i -= 1 {error_out(" ")}
		terminal_set_colours(TerminalStyle_Normal, TerminalColour_Grey)
		error_out("%s\n", string(vtext))
		terminal_reset_colours()
	}
	return int(squiggle_padding)
}
error_out_empty :: proc() {
	error_out("")
}
error_out_pos :: proc(pos: TokenPos) {
	terminal_set_colours(TerminalStyle_Bold, TerminalColour_White)
	error_out("%s ", string(token_pos_to_string(pos)))
	terminal_reset_colours()
}
error_out_coloured :: proc(
	str: cstring,
	style: TerminalStyle,
	foreground: TerminalColour,
) {
	terminal_set_colours(style, foreground)
	error_out(str)
	terminal_reset_colours()
}

error_va :: proc(pos, end: TokenPos, fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {
		global_error_context.mute_count += 1
		return
	}
	global_error_context.error_count += 1
	count := &global_error_collector.count
	if global_error_context.hold {count = &global_error_collector.held_count}
	sync.atomic_add(count, 1)
	mutex_lock(&global_error_collector.mutex)
	if sync.atomic_load(&global_error_collector.count) >
	   i64(MAX_ERROR_COLLECTOR_COUNT()) {
		print_all_errors()
		mutex_unlock(&global_error_collector.mutex)
		return
	}
	push_error_value(pos, ErrorValue_Error)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured("Error: ", TerminalStyle_Normal, TerminalColour_Red)
		error_out_va(fmt, va)
		error_out("\n")
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {
			error_out_empty()
		} else {
			error_out_pos(pos)
			error_out_coloured("Error: ", TerminalStyle_Normal, TerminalColour_Red)
		}
		error_out_va(fmt, va)
		error_out("\n")
		show_error_on_line(pos, end)
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}
warning_va :: proc(pos, end: TokenPos, fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {return}
	if global_warnings_as_errors() {
		error_va(pos, end, fmt, va)
		return
	}
	if global_ignore_warnings() {return}
	if global_error_context.hold {
		sync.atomic_add(&global_error_collector.held_warning_count, 1)
	} else {
		sync.atomic_add(&global_error_collector.warning_count, 1)
	}
	mutex_lock(&global_error_collector.mutex)
	push_error_value(pos, ErrorValue_Warning)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured(
			"Warning: ",
			TerminalStyle_Normal,
			TerminalColour_Yellow,
		)
		error_out_va(fmt, va)
		error_out("\n")
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {
			error_out_empty()
		} else {
			error_out_pos(pos)
			error_out_coloured(
				"Warning: ",
				TerminalStyle_Normal,
				TerminalColour_Yellow,
			)
		}
		error_out_va(fmt, va)
		error_out("\n")
		show_error_on_line(pos, end)
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}
error_line_va :: proc(fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {
		return
	}
	error_out_va(fmt, va)
}
error_no_newline_va :: proc(pos: TokenPos, fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {
		global_error_context.mute_count += 1
		return
	}
	global_error_context.error_count += 1
	count := &global_error_collector.count
	if global_error_context.hold {count = &global_error_collector.held_count}
	sync.atomic_add(count, 1)
	mutex_lock(&global_error_collector.mutex)
	if sync.atomic_load(&global_error_collector.count) >
	   i64(MAX_ERROR_COLLECTOR_COUNT()) {
		print_all_errors()
		mutex_unlock(&global_error_collector.mutex)
		return
	}
	push_error_value(pos, ErrorValue_Error)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured("Error: ", TerminalStyle_Normal, TerminalColour_Red)
		error_out_va(fmt, va)
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {error_out_empty()} else {error_out_pos(pos)}
		if has_ansi_terminal_colours() {
			error_out_coloured("Error: ", TerminalStyle_Normal, TerminalColour_Red)
		}
		error_out_va(fmt, va)
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}
syntax_error_va :: proc(pos, end: TokenPos, fmt: cstring, va: []any) {
	if global_error_context.mute_depth > 0 {
		global_error_context.mute_count += 1
		return
	}
	global_error_context.error_count += 1
	sync.atomic_add(&global_error_collector.count, 1)
	mutex_lock(&global_error_collector.mutex)
	if sync.atomic_load(&global_error_collector.count) >
	   i64(MAX_ERROR_COLLECTOR_COUNT()) {
		print_all_errors()
		mutex_unlock(&global_error_collector.mutex)
		return
	}
	push_error_value(pos, ErrorValue_Error)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured(
			"Syntax Error: ",
			TerminalStyle_Normal,
			TerminalColour_Red,
		)
		error_out_va(fmt, va)
		error_out("\n")
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {error_out_empty()} else {error_out_pos(pos)}
		error_out_coloured(
			"Syntax Error: ",
			TerminalStyle_Normal,
			TerminalColour_Red,
		)
		error_out_va(fmt, va)
		error_out("\n")
		show_error_on_line(pos, end)
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}
syntax_error_with_verbose_va :: proc(
	pos, end: TokenPos,
	fmt: cstring,
	va: []any,
) {
	if global_error_context.mute_depth > 0 {
		global_error_context.mute_count += 1
		return
	}
	global_error_context.error_count += 1
	sync.atomic_add(&global_error_collector.count, 1)
	mutex_lock(&global_error_collector.mutex)
	if sync.atomic_load(&global_error_collector.count) >
	   i64(MAX_ERROR_COLLECTOR_COUNT()) {
		print_all_errors()
		mutex_unlock(&global_error_collector.mutex)
		return
	}
	push_error_value(pos, ErrorValue_Error)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured(
			"Syntax Error: ",
			TerminalStyle_Normal,
			TerminalColour_Red,
		)
		error_out_va(fmt, va)
		error_out("\n")
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {error_out_empty()} else {error_out_pos(pos)}
		if has_ansi_terminal_colours() {
			error_out_coloured(
				"Syntax Error: ",
				TerminalStyle_Normal,
				TerminalColour_Red,
			)
		}
		error_out_va(fmt, va)
		error_out("\n")
		show_error_on_line(pos, end)
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}
syntax_warning_va :: proc(pos, end: TokenPos, fmt: cstring, va: []any) {
	if global_warnings_as_errors() {
		syntax_error_va(pos, end, fmt, va)
		return
	}
	if global_ignore_warnings() {return}
	mutex_lock(&global_error_collector.mutex)
	sync.atomic_add(&global_error_collector.warning_count, 1)
	push_error_value(pos, ErrorValue_Warning)
	if pos.line == 0 {
		error_out_empty()
		error_out_coloured(
			"Syntax Warning: ",
			TerminalStyle_Normal,
			TerminalColour_Yellow,
		)
		error_out_va(fmt, va)
		error_out("\n")
	} else {
		// global_error_collector.prev = pos;
		if json_errors() {error_out_empty()} else {error_out_pos(pos)}
		error_out_coloured(
			"Syntax Warning: ",
			TerminalStyle_Normal,
			TerminalColour_Yellow,
		)
		error_out_va(fmt, va)
		error_out("\n")
		// show_error_on_line(pos, end);
	}
	try_pop_error_value()
	mutex_unlock(&global_error_collector.mutex)
}

warning_Token :: proc(token: Token, fmt: cstring, args: ..any) {
	token := token
	warning_va(token.pos, token_pos_end(&token), fmt, args)
}
warning :: proc {
	warning_Token,
	warning_ast,
}
error_Token :: proc(token: Token, fmt: cstring, args: ..any) {
	token := token
	error_va(token.pos, token_pos_end(&token), fmt, args)
}
error_TokenPos :: proc(pos: TokenPos, fmt: cstring, args: ..any) {
	token: Token
	token.pos = pos
	error_va(pos, {}, fmt, args)
}
error :: proc {
	error_Token,
	error_TokenPos,
	error_ast,
}
error_line :: proc(fmt: cstring, args: ..any) {
	error_line_va(fmt, args)
}
syntax_error_Token :: proc(token: Token, fmt: cstring, args: ..any) {
	token := token
	syntax_error_va(token.pos, token_pos_end(&token), fmt, args)
}
syntax_error_TokenPos :: proc(pos: TokenPos, fmt: cstring, args: ..any) {
	syntax_error_va(pos, {}, fmt, args)
}
syntax_error :: proc {
	syntax_error_Token,
	syntax_error_TokenPos,
	syntax_error_ast,
}
syntax_warning :: proc(token: Token, fmt: cstring, args: ..any) {
	syntax_warning_va(token.pos, {}, fmt, args)
}
syntax_error_with_verbose_TokenPos :: proc(
	pos, end: TokenPos,
	fmt: cstring,
	args: ..any,
) {
	syntax_error_with_verbose_va(pos, end, fmt, args)
}
syntax_error_with_verbose :: proc {
	syntax_error_with_verbose_TokenPos,
	syntax_error_with_verbose_ast,
}
compiler_error :: proc(fmt: cstring, args: ..any) {
	if any_errors() || any_warnings() {
		print_all_errors()
	}
	text := core_fmt.aprintf(string(fmt), ..args, allocator = heap_allocator())
	host.eprintf("Internal Compiler Error: %s\n", text)
	delete(text, heap_allocator())
	intrinsics.debug_trap()
}

release_held_errors :: proc() {
	kept_error_count := 0
	for ev in global_error_collector.held_error_values {
		// NOTE: as many as are printed when exiting at the error after the maximum
		if ev.kind == ErrorValue_Error {
			old := kept_error_count
			kept_error_count += 1
			if old >= MAX_ERROR_COLLECTOR_COUNT() {continue}
		}
		append(&global_error_collector.error_values, ev)
	}
	clear(&global_error_collector.held_error_values)
	sync.atomic_add(
		&global_error_collector.count,
		sync.atomic_exchange(&global_error_collector.held_count, 0),
	)
	sync.atomic_add(
		&global_error_collector.warning_count,
		sync.atomic_exchange(&global_error_collector.held_warning_count, 0),
	)
	if sync.atomic_load(&global_error_collector.count) >
	   i64(MAX_ERROR_COLLECTOR_COUNT()) {
		print_all_errors()
		mutex_unlock(&global_error_collector.mutex)
		return
	}
}
exit_with_errors :: proc() {
	if any_errors() || any_warnings() {
		print_all_errors()
	}
}

error_article_table := [][2]string {
	{"a ", "bit_set literal"},
	{"a ", "constant declaration"},
	{"a ", "dynamic array literal"},
	{"a ", "map index"},
	{"a ", "map literal"},
	{"a ", "matrix literal"},
	{"a ", "polymorphic type argument"},
	{"a ", "procedure argument"},
	{"a ", "simd vector literal"},
	{"a ", "slice literal"},
	{"a ", "structure literal"},
	{"a ", "variable declaration"},
	{"an ", "'any' literal"},
	{"an ", "array literal"},
	{"an ", "enumerated array literal"},
}

// Returns definite or indefinite article matching `context_name`, or "" if not found.
error_article :: proc(context_name: string) -> string {
	for i in 0 ..< len(error_article_table) {
		if context_name == error_article_table[i][1] {
			return error_article_table[i][0]
		}
	}
	return ""
}
json_escape_char :: proc(res: gbString, c: u8) -> gbString {
	res := res
	c := c
	switch c {
	case '\n':
		res = gb_string_appendc(res, "\\n")
	case '"':
		res = gb_string_appendc(res, "\\\"")
	case '\\':
		res = gb_string_appendc(res, "\\\\")
	case '\b':
		res = gb_string_appendc(res, "\\b")
	case '\f':
		res = gb_string_appendc(res, "\\f")
	case '\r':
		res = gb_string_appendc(res, "\\r")
	case '\t':
		res = gb_string_appendc(res, "\\t")
	case:
		if c <= '\x1f' {
			res = gb_string_append_fmt(res, "\\u%04x", c)
		} else {
			res = gb_string_append_length(res, &c, 1)
		}
	}
	return res
}

token_pos_cmp :: proc(a, b: TokenPos) -> i32 {
	if a.offset != b.offset {return -1 if a.offset < b.offset else 1}
	if a.line != b.line {return -1 if a.line < b.line else 1}
	if a.column != b.column {return -1 if a.column < b.column else 1}
	x := get_file_path_string(a.file_id)
	y := get_file_path_string(b.file_id)
	if raw_data(x) == raw_data(y) {return i32(len(x) - len(y))}
	if raw_data(x) == nil {return -1}
	if raw_data(y) == nil {return 1}
	for i in 0 ..< min(len(x), len(y)) {
		if x[i] != y[i] {return i32(x[i]) - i32(y[i])}
	}
	return i32(len(x) - len(y))
}

errors_already_printed: bool

print_all_errors :: proc() {
	if errors_already_printed {
		if sync.atomic_load(&global_error_collector.warning_count) ==
		   i64(len(global_error_collector.error_values)) {
			for &ev in global_error_collector.error_values {
				delete(ev.msg)
			}
			clear(&global_error_collector.error_values)
			errors_already_printed = false
		}
		return
	}
	assert(any_errors() || any_warnings())

	// stable, so that of the errors at the same position, the first reported is kept, see the merging below
	values := &global_error_collector.error_values
	slice.sort_by(values^[:], proc(x, y: ErrorValue) -> bool {
		return token_pos_cmp(x.pos, y.pos) < 0
	})

	{ 	// NOTE(bill): merge neighbouring errors
		default_lines_to_skip := 1
		if show_error_line() {
			// NOTE(bill): this will always be 2 extra lines
			default_lines_to_skip += 2
		}
		prev_ev: ^ErrorValue
		for i := 0; i < len(values^); {
			ev := &values[i]
			if prev_ev != nil && token_pos_cmp(prev_ev.pos, ev.pos) == 0 {
				text := string(ev.msg[:])
				pos := 0
				for lines_to_skip := default_lines_to_skip;
				    lines_to_skip > 0;
				    lines_to_skip -= 1 {
					line := split_line(text, &pos)
					if len(line) == 0 {break}
				}
				// Merge additional text (suggestions for example) into the previous error.
				current := string(prev_ev.msg[:])
				addition := text[pos:]
				if len(addition) > 0 && !strings.contains(current, addition) {
					append(&prev_ev.msg, addition)
				}
				delete(ev.msg)
				ordered_remove(values, i)
			} else {
				prev_ev = ev
				i += 1
			}
		}
	}
	res := gb_string_make(heap_allocator(), "")
	defer gb_string_free(res)
	if json_errors() {
		res = gb_string_append_fmt(res, "{\n")
		res = gb_string_append_fmt(res, "\t\"error_count\": %d,\n", len(values^))
		res = gb_string_append_fmt(res, "\t\"errors\": [\n")
		for i in 0 ..< len(values^) {
			ev := values[i]
			res = gb_string_append_fmt(res, "\t\t{\n")
			res = gb_string_append_fmt(res, "\t\t\t\"type\": \"")
			if ev.kind == ErrorValue_Warning {
				res = gb_string_append_fmt(res, "warning")
			} else {
				res = gb_string_append_fmt(res, "error")
			}
			res = gb_string_append_fmt(res, "\",\n")
			if ev.pos.file_id != 0 {
				res = gb_string_append_fmt(res, "\t\t\t\"pos\": {\n")
				res = gb_string_append_fmt(res, "\t\t\t\t\"file\": \"")
				file := get_file_path_string(ev.pos.file_id)
				for k in 0 ..< len(file) {res = json_escape_char(res, file[k])}
				res = gb_string_append_fmt(res, "\",\n")
				res = gb_string_append_fmt(
					res,
					"\t\t\t\t\"offset\": %d,\n",
					ev.pos.offset,
				)
				res = gb_string_append_fmt(res, "\t\t\t\t\"line\": %d,\n", ev.pos.line)
				res = gb_string_append_fmt(
					res,
					"\t\t\t\t\"column\": %d,\n",
					ev.pos.column,
				)
				end_column := max(ev.end.column, ev.pos.column)
				res = gb_string_append_fmt(
					res,
					"\t\t\t\t\"end_column\": %d\n",
					end_column,
				)
				res = gb_string_append_fmt(res, "\t\t\t},\n")
			} else {
				res = gb_string_append_fmt(res, "\t\t\t\"pos\": null,\n")
			}
			res = gb_string_append_fmt(res, "\t\t\t\"msgs\": [\n")
			lines := make([dynamic]string, heap_allocator())
			{
				defer delete(lines)
				text := string(ev.msg[:])
				pos := 0
				for {
					line := split_line(text, &pos)
					if len(line) == 0 {break}
					line = trim_line(line)
					append(&lines, line)
				}
				if len(lines) > 0 {
					res = gb_string_append_fmt(res, "\t\t\t\t\"")
					for j in 0 ..< len(lines) {
						line := lines[j]
						for k in 0 ..< len(line) {res = json_escape_char(res, line[k])}
						if j + 1 < len(lines) {
							res = gb_string_append_fmt(res, "\",\n")
							res = gb_string_append_fmt(res, "\t\t\t\t\"")
						}
					}
					res = gb_string_append_fmt(res, "\"\n")
				}
			}
			res = gb_string_append_fmt(res, "\t\t\t]\n")
			res = gb_string_append_fmt(res, "\t\t}")
			if i + 1 != len(values^) {res = gb_string_append_fmt(res, ",")}
			res = gb_string_append_fmt(res, "\n")
		}
		res = gb_string_append_fmt(res, "\t]\n")
		res = gb_string_append_fmt(res, "}\n")
	} else {
		for i in 0 ..< len(values^) {
			ev := values[i]
			text := string(ev.msg[:])
			pos := 0
			for line_idx := 0;; line_idx += 1 {
				line := split_line(text, &pos)
				if len(line) == 0 {break}
				line = trim_line(line)
				res = gb_string_append_length(res, raw_data(line), len(line))
				res = gb_string_appendc(res, " \n")
				if line_idx == 0 && terse_errors() {break}
			}
		}
	}
	host.eprint(strings.to_string(res))
	errors_already_printed = true

	split_line :: proc(text: string, pos: ^int) -> string {
		start := pos^
		if start == len(text) {return ""}
		for i in start ..< len(text) {
			if text[i] == '\n' {
				pos^ = i + 1
				return text[start:i]
			}
		}
		pos^ = len(text)
		return text[start:]
	}
	trim_line :: proc(text: string) -> string {
		n := len(text)
		for n > 0 {
			c := text[n - 1]
			if c == ' ' ||
			   c == '\t' ||
			   c == '\n' ||
			   c == '\r' ||
			   c == 0 {n -= 1} else {break}
		}
		return text[:n]
	}
}
