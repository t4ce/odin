package backend

import "../host"
import "../vendored/odin-son/bac"
import "base:runtime"
import "core:fmt"
import "core:mem"
import "core:slice"

ELF_LIBCALL_BASE :: bac.RELOC_BIG_CONSTANT_BASE - 32
ELF_MEMMOVE_ID :: ELF_LIBCALL_BASE
ELF_MEMSET_ID :: ELF_LIBCALL_BASE + 1

Elf_Binding :: enum {
	Local,
	Global,
	Undefined,
}

Elf_Proc :: struct {
	name:    string,
	binding: Elf_Binding,
	out:     bac.Codegen_Output,
}

Elf_Data :: struct {
	name:         string,
	binding:      Elf_Binding,
	bytes:        []u8,
	align:        int,
	relocs:       []Elf_Data_Reloc,
	// Placed in .tdata or .tbss, addressed relative to the thread pointer.
	thread_local: bool,
}

Elf_Data_Reloc_Kind :: enum {
	Data,
	Proc,
}

Elf_Data_Reloc :: struct {
	offset: u32,
	id:     u32,
	kind:   Elf_Data_Reloc_Kind,
	addend: i64,
}

// Uses the arna thread-local scratch arenas. Output belongs to allocator.
// bac relocation IDs index procs for .Text and data for .Global and .Tls,
// except for the reserved library and constant IDs. Disable emit_got_imports.
emit_elf :: proc(
	procs: []Elf_Proc,
	data: []Elf_Data,
	allocator := context.allocator,
) -> []u8 {
	#assert(ODIN_ENDIAN == .Little)
	#assert(size_of(Elf64_Ehdr) == 64)
	#assert(size_of(Elf64_Shdr) == 64)
	#assert(size_of(Elf64_Sym) == 24)
	#assert(size_of(Elf64_Rela) == 24)

	assert(
		len(procs) <= int(ELF_LIBCALL_BASE) && len(data) <= int(ELF_LIBCALL_BASE),
	)
	scratch, _ := host.scratch_begin(allocator)
	// A failed append would truncate the object or spin in the padding loops.
	context.allocator = {checked_allocator_proc, &scratch}

	text, rodata: [dynamic]u8
	proc_off := make([]int, len(procs))
	const_off := make([]int, len(procs))
	rodata_align := 16
	for &prc, i in procs {
		if prc.binding == .Undefined {
			assert(
				len(prc.out.code) == 0 &&
				len(prc.out.constants) == 0 &&
				len(prc.out.relocs) == 0,
			)
			continue
		}

		pad(&text, 16)
		proc_off[i] = len(text)
		append(&text, ..prc.out.code)

		if len(prc.out.constants) > 0 {
			// A shared bac arena may start this blob at an unaligned position.
			// The strictest referenced constant fixes the blob's alignment bias.
			align, bias := 1, 0
			for rel in prc.out.relocs {
				if rel.kind != .Global || rel.id < bac.RELOC_BIG_CONSTANT_BASE do continue
				off := int(rel.id - bac.RELOC_BIG_CONSTANT_BASE)
				assert(2 <= off && off < len(prc.out.constants))
				const_align := int(prc.out.constants[off - 1])
				assert(const_align > 0 && const_align & (const_align - 1) == 0)
				if const_align > align {
					align = const_align
					bias = off % align
				}
			}
			rodata_align = max(rodata_align, align)
			for (len(rodata) + bias) % align != 0 do append(&rodata, 0)
			const_off[i] = len(rodata)
			append(&rodata, ..prc.out.constants)
		}
	}

	// Thread-local definitions get their own pair of sections, the template
	// each thread's block is copied from.
	data_bytes, tdata_bytes: [dynamic]u8
	data_off := make([]int, len(data))
	section_of := make([]Section, len(data))
	data_align, bss_align, bss_size := 1, 1, 0
	tdata_align, tbss_align, tbss_size := 1, 1, 0
	for &item, i in data {
		if item.binding == .Undefined {
			assert(len(item.bytes) == 0 && len(item.relocs) == 0)
			continue
		}

		assert(item.align > 0 && item.align & (item.align - 1) == 0)
		// Definitions that are still all zero and point nowhere occupy no file space.
		if len(item.relocs) == 0 && slice.all_of(item.bytes, 0) {
			align, size := &bss_align, &bss_size
			section_of[i] = .Bss
			if item.thread_local {
				align, size = &tbss_align, &tbss_size
				section_of[i] = .Tbss
			}
			align^ = max(align^, item.align)
			size^ = mem.align_forward_int(size^, item.align)
			data_off[i] = size^
			size^ += len(item.bytes)
			continue
		}

		bytes, align := &data_bytes, &data_align
		section_of[i] = .Data
		if item.thread_local {
			bytes, align = &tdata_bytes, &tdata_align
			section_of[i] = .Tdata
		}
		align^ = max(align^, item.align)
		pad(bytes, item.align)
		data_off[i] = len(bytes)
		append(bytes, ..item.bytes)
	}

	str: [dynamic]u8
	append(&str, 0)
	symtab: [dynamic]Elf64_Sym
	append(&symtab, Elf64_Sym{})
	rodata_sym := u32(len(symtab))
	append(
		&symtab,
		Elf64_Sym{st_info = {bind = .Local, type = .Section}, st_shndx = .Rodata},
	)

	proc_sym := make([]u32, len(procs))
	data_sym := make([]u32, len(data))
	first_global: u32

	for binding in Elf_Binding {
		if binding == .Global do first_global = u32(len(symtab))
		bind: Sym_Bind = .Local if binding == .Local else .Global

		for &prc, i in procs {
			if prc.binding != binding do continue
			assert(binding == .Local || prc.name != "")
			proc_sym[i] = u32(len(symtab))
			append(
				&symtab,
				Elf64_Sym {
					st_name = strtab_add(&str, prc.name),
					st_info = {bind = bind, type = .Func},
					st_shndx = .Null if binding == .Undefined else .Text,
					st_value = u64(proc_off[i]),
					st_size = u64(len(prc.out.code)),
				},
			)
		}

		for &item, i in data {
			if item.binding != binding do continue
			assert(binding == .Local || item.name != "")
			data_sym[i] = u32(len(symtab))
			append(
				&symtab,
				Elf64_Sym {
					st_name = strtab_add(&str, item.name),
					st_info = {
						bind = bind,
						type = .Tls if item.thread_local else .Object,
					},
					st_shndx = section_of[i],
					st_value = u64(data_off[i]),
					st_size = u64(len(item.bytes)),
				},
			)
		}
	}

	lib_names := [2]string{"memmove", "memset"}
	lib_sym: [len(lib_names)]u32
	rels: [dynamic]Elf64_Rela
	for &prc, i in procs {
		for rel in prc.out.relocs {
			assert(rel.size == .r32 && rel.scale_pow == 0)
			assert(4 <= rel.offset && int(rel.offset) <= len(prc.out.code))
			slot := proc_off[i] + int(rel.offset) - 4

			sym: u32
			type := Reloc_Type.X86_64_Pc32
			addend: i64
			switch rel.kind {
			case .Text:
				if rel.id >= ELF_LIBCALL_BASE {
					lib := rel.id - ELF_LIBCALL_BASE
					assert(lib < len(lib_names))
					if lib_sym[lib] == 0 {
						lib_sym[lib] = u32(len(symtab))
						append(
							&symtab,
							Elf64_Sym {
								st_name = strtab_add(&str, lib_names[lib]),
								st_info = {bind = .Global, type = .Func},
							},
						)
					}
					sym = lib_sym[lib]
					type = .X86_64_Plt32
				} else {
					sym = proc_sym[rel.id]
					if procs[rel.id].binding == .Undefined {
						type = .X86_64_Plt32
					}
				}
			case .Global:
				if rel.id >= bac.RELOC_BIG_CONSTANT_BASE {
					off := int(rel.id - bac.RELOC_BIG_CONSTANT_BASE)
					assert(off < len(prc.out.constants))
					sym = rodata_sym
					addend = i64(const_off[i] + off)
				} else {
					assert(!data[rel.id].thread_local)
					sym = data_sym[rel.id]
				}
			case .Tls:
				assert(data[rel.id].thread_local)
				sym = data_sym[rel.id]
				type = .X86_64_Tpoff32
			case .Got:
				panic("ELF emission requires direct bac imports")
			}

			// bac reports the end of the disp32; ELF uses its beginning. Only the
			// pc-relative kinds are relative to that end.
			cur: i32
			mem.copy(&cur, &text[slot], 4)
			addend += i64(cur) - (0 if rel.kind == .Tls else 4)
			mem.zero(&text[slot], 4)

			append(
				&rels,
				Elf64_Rela {
					r_offset = u64(slot),
					r_info = {sym = sym, type = type},
					r_addend = addend,
				},
			)
		}
	}

	data_rels, tdata_rels: [dynamic]Elf64_Rela
	for &item, i in data {
		bytes, rels := &data_bytes, &data_rels
		if item.thread_local do bytes, rels = &tdata_bytes, &tdata_rels
		for rel in item.relocs {
			assert(int(rel.offset) + 8 <= len(item.bytes))
			// The address of a thread-local is not a link-time constant; the
			// frontend initializes such pointers at runtime.
			assert(rel.kind == .Proc || !data[rel.id].thread_local)
			slot := data_off[i] + int(rel.offset)
			sym := proc_sym[rel.id] if rel.kind == .Proc else data_sym[rel.id]
			mem.zero(&bytes[slot], 8)
			append(
				rels,
				Elf64_Rela {
					r_offset = u64(slot),
					r_info = {sym = sym, type = .X86_64_Abs64},
					r_addend = rel.addend,
				},
			)
		}
	}

	shstr: [dynamic]u8
	append(&shstr, 0)
	name_text := strtab_add(&shstr, ".text")
	name_relatext := strtab_add(&shstr, ".rela.text")
	name_rodata := strtab_add(&shstr, ".rodata")
	name_data := strtab_add(&shstr, ".data")
	name_reladata := strtab_add(&shstr, ".rela.data")
	name_bss := strtab_add(&shstr, ".bss")
	name_tdata := strtab_add(&shstr, ".tdata")
	name_relatdata := strtab_add(&shstr, ".rela.tdata")
	name_tbss := strtab_add(&shstr, ".tbss")
	name_symtab := strtab_add(&shstr, ".symtab")
	name_strtab := strtab_add(&shstr, ".strtab")
	name_shstrtab := strtab_add(&shstr, ".shstrtab")
	name_gnu_stack := strtab_add(&shstr, ".note.GNU-stack")

	b: [dynamic]u8
	ehdr: Elf64_Ehdr
	append(&b, ..mem.ptr_to_bytes(&ehdr))

	pad(&b, 16)
	text_off := eb_bytes(&b, text[:])
	pad(&b, rodata_align)
	rodata_off := eb_bytes(&b, rodata[:])
	pad(&b, data_align)
	data_file_off := eb_bytes(&b, data_bytes[:])
	pad(&b, tdata_align)
	tdata_file_off := eb_bytes(&b, tdata_bytes[:])

	pad(&b, 8)
	rela_off := eb_bytes(&b, mem.slice_to_bytes(rels[:]))
	rela_data_off := eb_bytes(&b, mem.slice_to_bytes(data_rels[:]))
	rela_tdata_off := eb_bytes(&b, mem.slice_to_bytes(tdata_rels[:]))
	sym_off := eb_bytes(&b, mem.slice_to_bytes(symtab[:]))

	strtab_off := eb_bytes(&b, str[:])
	shstrtab_off := eb_bytes(&b, shstr[:])

	pad(&b, 8)
	shdrs := [Section]Elf64_Shdr {
		.Null = {},
		.Text = {
			sh_name = name_text,
			sh_type = .Progbits,
			sh_flags = {.Alloc, .Execinstr},
			sh_offset = u64(text_off),
			sh_size = u64(len(text)),
			sh_addralign = 16,
		},
		.Rela_Text = {
			sh_name = name_relatext,
			sh_type = .Rela,
			sh_flags = {.Info_Link},
			sh_offset = u64(rela_off),
			sh_size = u64(len(rels) * size_of(Elf64_Rela)),
			sh_link = u32(Section.Symtab),
			sh_info = u32(Section.Text),
			sh_addralign = 8,
			sh_entsize = size_of(Elf64_Rela),
		},
		.Rodata = {
			sh_name = name_rodata,
			sh_type = .Progbits,
			sh_flags = {.Alloc},
			sh_offset = u64(rodata_off),
			sh_size = u64(len(rodata)),
			sh_addralign = u64(rodata_align),
		},
		.Data = {
			sh_name = name_data,
			sh_type = .Progbits,
			sh_flags = {.Alloc, .Write},
			sh_offset = u64(data_file_off),
			sh_size = u64(len(data_bytes)),
			sh_addralign = u64(data_align),
		},
		.Rela_Data = {
			sh_name = name_reladata,
			sh_type = .Rela,
			sh_flags = {.Info_Link},
			sh_offset = u64(rela_data_off),
			sh_size = u64(len(data_rels) * size_of(Elf64_Rela)),
			sh_link = u32(Section.Symtab),
			sh_info = u32(Section.Data),
			sh_addralign = 8,
			sh_entsize = size_of(Elf64_Rela),
		},
		.Bss = {
			sh_name = name_bss,
			sh_type = .Nobits,
			sh_flags = {.Alloc, .Write},
			sh_offset = u64(len(b)),
			sh_size = u64(bss_size),
			sh_addralign = u64(bss_align),
		},
		.Tdata = {
			sh_name = name_tdata,
			sh_type = .Progbits,
			sh_flags = {.Alloc, .Write, .Tls},
			sh_offset = u64(tdata_file_off),
			sh_size = u64(len(tdata_bytes)),
			sh_addralign = u64(tdata_align),
		},
		.Rela_Tdata = {
			sh_name = name_relatdata,
			sh_type = .Rela,
			sh_flags = {.Info_Link},
			sh_offset = u64(rela_tdata_off),
			sh_size = u64(len(tdata_rels) * size_of(Elf64_Rela)),
			sh_link = u32(Section.Symtab),
			sh_info = u32(Section.Tdata),
			sh_addralign = 8,
			sh_entsize = size_of(Elf64_Rela),
		},
		.Tbss = {
			sh_name = name_tbss,
			sh_type = .Nobits,
			sh_flags = {.Alloc, .Write, .Tls},
			sh_offset = u64(len(b)),
			sh_size = u64(tbss_size),
			sh_addralign = u64(tbss_align),
		},
		.Symtab = {
			sh_name = name_symtab,
			sh_type = .Symtab,
			sh_offset = u64(sym_off),
			sh_size = u64(len(symtab) * size_of(Elf64_Sym)),
			sh_link = u32(Section.Strtab),
			sh_info = first_global,
			sh_addralign = 8,
			sh_entsize = size_of(Elf64_Sym),
		},
		.Strtab = {
			sh_name = name_strtab,
			sh_type = .Strtab,
			sh_offset = u64(strtab_off),
			sh_size = u64(len(str)),
			sh_addralign = 1,
		},
		.Shstrtab = {
			sh_name = name_shstrtab,
			sh_type = .Strtab,
			sh_offset = u64(shstrtab_off),
			sh_size = u64(len(shstr)),
			sh_addralign = 1,
		},
		.Gnu_Stack = {
			sh_name = name_gnu_stack,
			sh_type = .Progbits,
			sh_offset = u64(len(b)),
			sh_addralign = 1,
		},
	}
	sh_off := eb_bytes(&b, mem.ptr_to_bytes(&shdrs))

	ehdr = Elf64_Ehdr {
		e_ident = {
			magic = {0x7f, 'E', 'L', 'F'},
			class = 2,
			data = 1,
			version = 1,
		},
		e_type = 1, // ET_REL
		e_machine = 62, // EM_X86_64
		e_version = 1,
		e_shoff = u64(sh_off),
		e_ehsize = size_of(Elf64_Ehdr),
		e_shentsize = size_of(Elf64_Shdr),
		e_shnum = len(shdrs),
		e_shstrndx = .Shstrtab,
	}
	copy(b[:size_of(Elf64_Ehdr)], mem.ptr_to_bytes(&ehdr))

	return slice.clone(b[:], allocator)

	Elf64_Ehdr :: struct {
		e_ident:     Elf_Ident,
		e_type:      u16,
		e_machine:   u16,
		e_version:   u32,
		e_entry:     u64,
		e_phoff:     u64,
		e_shoff:     u64,
		e_flags:     u32,
		e_ehsize:    u16,
		e_phentsize: u16,
		e_phnum:     u16,
		e_shentsize: u16,
		e_shnum:     u16,
		e_shstrndx:  Section,
	}

	Elf_Ident :: struct {
		magic:      [4]u8,
		class:      u8,
		data:       u8,
		version:    u8,
		osabi:      u8,
		abiversion: u8,
		pad:        [7]u8,
	}

	Elf64_Shdr :: struct {
		sh_name:      u32,
		sh_type:      Sh_Type,
		sh_flags:     bit_set[Sh_Flag;u64],
		sh_addr:      u64,
		sh_offset:    u64,
		sh_size:      u64,
		sh_link:      u32,
		sh_info:      u32,
		sh_addralign: u64,
		sh_entsize:   u64,
	}

	Elf64_Sym :: struct {
		st_name:  u32,
		st_info:  Sym_Info,
		st_other: u8,
		st_shndx: Section,
		st_value: u64,
		st_size:  u64,
	}

	Elf64_Rela :: struct {
		r_offset: u64,
		r_info:   Rel_Info,
		r_addend: i64,
	}

	Sh_Type :: enum u32 {
		Progbits = 1,
		Symtab   = 2,
		Strtab   = 3,
		Rela     = 4,
		Nobits   = 8,
	}

	Sh_Flag :: enum u64 {
		Write,
		Alloc,
		Execinstr,
		Info_Link = 6,
		Tls = 10,
	}

	Sym_Bind :: enum u8 {
		Local,
		Global,
	}

	Sym_Type :: enum u8 {
		Object  = 1,
		Func    = 2,
		Section = 3,
		Tls     = 6,
	}

	Sym_Info :: bit_field u8 {
		type: Sym_Type | 4,
		bind: Sym_Bind | 4,
	}

	Reloc_Type :: enum u32 {
		X86_64_Abs64   = 1,
		X86_64_Pc32    = 2,
		X86_64_Plt32   = 4,
		X86_64_Tpoff32 = 23,
	}

	Rel_Info :: bit_field u64 {
		type: Reloc_Type | 32,
		sym:  u32        | 32,
	}

	Section :: enum u16 {
		Null,
		Text,
		Rela_Text,
		Rodata,
		Data,
		Rela_Data,
		Bss,
		Tdata,
		Rela_Tdata,
		Tbss,
		Symtab,
		Strtab,
		Shstrtab,
		Gnu_Stack,
	}

	pad :: proc(buf: ^[dynamic]u8, align: int) {
		for len(buf) % align != 0 do append(buf, 0)
	}

	checked_allocator_proc :: proc(
		data: rawptr,
		mode: runtime.Allocator_Mode,
		size, alignment: int,
		old_memory: rawptr,
		old_size: int,
		loc := #caller_location,
	) -> (
		[]byte,
		runtime.Allocator_Error,
	) {
		inner := (^runtime.Allocator)(data)
		bytes, err := inner.procedure(
			inner.data,
			mode,
			size,
			alignment,
			old_memory,
			old_size,
			loc,
		)
		fmt.assertf(
			err == nil || err == .Mode_Not_Implemented,
			"ELF emission ran out of scratch memory: %v",
			err,
			loc = loc,
		)
		return bytes, err
	}

	eb_bytes :: proc(buf: ^[dynamic]u8, data: []u8) -> int {
		off := len(buf)
		append(buf, ..data)
		return off
	}

	strtab_add :: proc(str: ^[dynamic]u8, name: string) -> u32 {
		if name == "" do return 0
		off := u32(len(str))
		append(str, name)
		append(str, 0)
		return off
	}
}
