package sync_odin_vendor

import "core:fmt"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strings"

USAGE :: `Usage: odin run tools/sync_odin_vendor [-- -check]

Copy core:odin/tokenizer and core:odin/ast into vendored/odin/{tokenizer,ast},
rewriting the tokenizer import to "../tokenizer" and patching the tokenizer's
default error handler into a no-op, so the packages build on freestanding.

The Odin root comes from the ODIN_ROOT environment variable, else the
compiler's built-in ODIN_ROOT. The repo root is resolved from this source
file's directory (#directory/../..), so the working directory is irrelevant.

  -check   Write nothing; exit 1 listing missing, differing and extra files
           if the vendored copy is out of sync, 0 otherwise.`

REPO_ROOT :: #directory + "/../.."

Package :: struct {
	name: string, // directory under core/odin and vendored/odin
}

PACKAGES :: [?]Package{{name = "tokenizer"}, {name = "ast"}}

TOKENIZER_IMPORT :: `"core:odin/tokenizer"`
TOKENIZER_IMPORT_LOCAL :: `"../tokenizer"`

// Exact upstream text of the tokenizer's default error handler. If upstream
// changes it, the sync fails and this pattern must be updated by hand.
ERROR_HANDLER_OLD :: `default_error_handler :: proc(pos: Pos, msg: string, args: ..any) {
	fmt.eprintf("%s(%d:%d) ", pos.file, pos.line, pos.column)
	fmt.eprintf(msg, ..args)
	fmt.eprintf("\n")
}
`

ERROR_HANDLER_NEW :: `default_error_handler :: proc(pos: Pos, msg: string, args: ..any) {
	// Patched by tools/sync_odin_vendor: no printing, so the package builds on freestanding targets.
}
`

FMT_IMPORT_LINE :: "import \"core:fmt\"\n"

// Text that must not survive in the vendored output.
FORBIDDEN :: [?]string{"fmt.print", "fmt.eprint", "fmt.fprint", "\"core:os", "core:odin/"}

Output :: struct {
	name:    string, // file name inside the vendored package dir
	content: string,
}

main :: proc() {
	context.allocator = context.temp_allocator

	check := false
	for arg in os.args[1:] {
		switch arg {
		case "-check":
			check = true
		case "-help", "--help", "-h":
			fmt.println(USAGE)
			return
		case:
			fmt.eprintln(USAGE)
			os.exit(2)
		}
	}

	odin_root, found := os.lookup_env("ODIN_ROOT", context.allocator)
	if !found || odin_root == "" {
		odin_root = ODIN_ROOT
	}
	repo_root, _ := filepath.clean(REPO_ROOT)

	out_of_sync: [dynamic]string
	for pkg in PACKAGES {
		rel_core := fmt.aprintf("core/odin/%s", pkg.name)
		src_dir, _ := filepath.join({odin_root, rel_core})
		dst_dir, _ := filepath.join({repo_root, "vendored", "odin", pkg.name})

		outputs := generate(src_dir, rel_core, pkg.name)
		existing := list_files(dst_dir, allow_missing = true)

		for out in outputs {
			path, _ := filepath.join({dst_dir, out.name})
			data, err := os.read_entire_file(path, context.allocator)
			if err == nil && string(data) == out.content {
				continue
			}
			rel := fmt.aprintf("vendored/odin/%s/%s", pkg.name, out.name)
			if check {
				append(&out_of_sync, fmt.aprintf("%s: %s", "missing" if err != nil else "differs", rel))
				continue
			}
			if mk_err := os.make_directory_all(dst_dir); mk_err != nil && mk_err != .Exist {
				fail("cannot create %s: %v", dst_dir, mk_err)
			}
			if w_err := os.write_entire_file(path, out.content); w_err != nil {
				fail("cannot write %s: %v", path, w_err)
			}
			fmt.printfln("wrote %s", rel)
		}

		for name in existing {
			wanted := false
			for out in outputs {
				if out.name == name {
					wanted = true
					break
				}
			}
			if wanted {
				continue
			}
			rel := fmt.aprintf("vendored/odin/%s/%s", pkg.name, name)
			if check {
				append(&out_of_sync, fmt.aprintf("extra: %s", rel))
				continue
			}
			path, _ := filepath.join({dst_dir, name})
			if err := os.remove(path); err != nil {
				fail("cannot remove %s: %v", path, err)
			}
			fmt.printfln("removed %s", rel)
		}
	}

	if check {
		if len(out_of_sync) > 0 {
			fmt.eprintln("vendored/odin is out of sync with", odin_root)
			for line in out_of_sync {
				fmt.eprintln("  ", line)
			}
			fmt.eprintln("run: odin run tools/sync_odin_vendor")
			os.exit(1)
		}
		fmt.println("vendored/odin is in sync with", odin_root)
	}
}

generate :: proc(src_dir, rel_core, pkg_name: string) -> []Output {
	names := list_files(src_dir, allow_missing = false)
	outputs: [dynamic]Output
	patched_handler := false
	for name in names {
		if !strings.has_suffix(name, ".odin") || strings.has_suffix(name, "_test.odin") {
			continue
		}
		path, _ := filepath.join({src_dir, name})
		data, err := os.read_entire_file(path, context.allocator)
		if err != nil {
			fail("cannot read %s: %v", path, err)
		}
		text := string(data)
		if strings.contains(text, "\r") {
			fail("%s: unexpected CR line endings", path)
		}
		rel := fmt.aprintf("%s/%s", rel_core, name)

		text = rewrite_tokenizer_import(text, rel)
		if pkg_name == "tokenizer" && strings.contains(text, "default_error_handler ::") {
			text = replace_once(text, ERROR_HANDLER_OLD, ERROR_HANDLER_NEW, rel, "default_error_handler body")
			patched_handler = true
		}
		text = drop_unused_fmt_import(text)

		for bad in FORBIDDEN {
			if idx := strings.index(text, bad); idx >= 0 {
				line := strings.count(text[:idx], "\n") + 1
				fail("%s:%d: forbidden text %q remains after patching", rel, line, bad)
			}
		}

		header := fmt.aprintf(
			"// Generated by tools/sync_odin_vendor from %s. DO NOT EDIT.\n\n",
			rel,
		)
		append(&outputs, Output{name = name, content = strings.concatenate({header, text})})
	}
	if len(outputs) == 0 {
		fail("%s: no .odin files found", src_dir)
	}
	if pkg_name == "tokenizer" && !patched_handler {
		fail("%s: default_error_handler not found", rel_core)
	}
	return outputs[:]
}

// Rewrites `import [alias] "core:odin/tokenizer"` to the sibling vendored package.
rewrite_tokenizer_import :: proc(text, rel: string) -> string {
	b := strings.builder_make()
	rest := text
	for line in strings.split_lines_after_iterator(&rest) {
		trimmed := strings.trim_left_space(line)
		if strings.has_prefix(trimmed, "import") && strings.contains(line, TOKENIZER_IMPORT) {
			if strings.count(line, TOKENIZER_IMPORT) != 1 {
				fail("%s: unexpected tokenizer import line: %q", rel, line)
			}
			out, _ := strings.replace(line, TOKENIZER_IMPORT, TOKENIZER_IMPORT_LOCAL, 1)
			strings.write_string(&b, out)
		} else {
			strings.write_string(&b, line)
		}
	}
	return strings.to_string(b)
}

replace_once :: proc(text, old, new, rel, what: string) -> string {
	n := strings.count(text, old)
	if n != 1 {
		fail(
			"%s: expected exactly one occurrence of the %s pattern, found %d; upstream changed, update ERROR_HANDLER_OLD in tools/sync_odin_vendor",
			rel,
			what,
			n,
		)
	}
	out, _ := strings.replace(text, old, new, 1)
	return out
}

drop_unused_fmt_import :: proc(text: string) -> string {
	if strings.count(text, FMT_IMPORT_LINE) != 1 {
		return text
	}
	without, _ := strings.replace(text, FMT_IMPORT_LINE, "", 1)
	if strings.contains(without, "fmt.") {
		return text
	}
	return without
}

list_files :: proc(dir: string, allow_missing: bool) -> []string {
	if allow_missing && !os.exists(dir) {
		return nil
	}
	infos, err := os.read_all_directory_by_path(dir, context.allocator)
	if err != nil {
		fail("cannot list %s: %v", dir, err)
	}
	names: [dynamic]string
	for info in infos {
		if info.type == .Regular {
			append(&names, info.name)
		}
	}
	slice.sort(names[:])
	return names[:]
}

fail :: proc(format: string, args: ..any) -> ! {
	fmt.eprint("sync_odin_vendor: ")
	fmt.eprintfln(format, ..args)
	os.exit(1)
}
