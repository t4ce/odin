package backend

import "../host"
import "../checker"
import "../vendored/odin-son/bac"
import "core:reflect"
import "core:fmt"
import "core:slice"
import "core:strings"
import jobs "../pool"

lb_emit_c_scalar_call :: proc(
	p: ^lbProcedure,
	name: string,
	args: []lbValue,
	result: ^Type,
) -> lbValue {
	m := p.module
	lb_lock_symbols(m)
	if found, ok := lb_lookup_member(m, name); ok {
		assert(found.kind == .Proc)
		imported := m.elf_procs[found.id].binding == .Undefined
		lb_unlock_symbols(m)
		return lb_emit_call(
			p,
			found.id,
			args,
			result,
			imported,
		)
	}

	types: [3]^Type
	assert(len(args) <= len(types))
	for arg, i in args {
		types[i] = arg.type
	}
	type := checker.alloc_type_proc_from_types(
		&types[0],
		u32(len(args)),
		result,
		false,
		checker.ProcCC_CDecl,
	)
	id := u32(len(m.elf_procs))
	append(&m.elf_procs, Elf_Proc{name = name, binding = .Undefined})
	lb_add_member(m, name, {kind = .Proc, id = id, type = type})
	lb_unlock_symbols(m)
	return lb_emit_call(p, id, args, result, imported = true)
}

// Developer aid: lower procedures whose name contains one of these first, and
// with dev_only_procs stop once they are lowered.
dev_first_procs: []string
dev_only_procs: bool
dev_inline: bool
// Comma-separated bac pass names, or "none", replacing the default pass set.
dev_opt: string
show_stats: bool

lb_dev_first_matches :: proc(name: string) -> bool {
	for s in dev_first_procs do if strings.contains(name, s) do return true
	return false
}

build_object :: proc(
	c: ^checker.Checker,
	path: string,
	unsupported_error: bool,
	thread_count: int,
	odin_swiftself := false,
) -> bool {
	begin := host.tick_now()
	count := jobs.thread_count(thread_count) or_return

	gen := lbGenerator {
		unsupported_error = unsupported_error,
		odin_swiftself    = odin_swiftself,
	}
	if !lb_init_generator(&gen, c) {
		return false
	}
	m := &gen.default_module
	if dev_opt != "" {
		flags, ok := lb_parse_opt_flags(dev_opt)
		if !ok {
			host.eprintfln("odinc2: -dev-opt:%s is not a list of %v names or none", dev_opt, typeid_of(bac.Opt_Flag))
			return false
		}
		m.abi_opt_flags = flags
	}
	if dev_inline do m.abi_opt_flags |= {.Inline}
	if .Inline in m.abi_opt_flags do m.inline_procs.allocator = m.allocator
	pool: lbBackendPool
	_, pool.profile = host.api->getenv("ODINC2_BACKEND_STATS", context.allocator)
	_, pool.trace = host.api->getenv("ODINC2_BACKEND_TIMELINE", context.allocator)
	pool.profile = pool.profile || pool.trace
	pool.show_stats = show_stats
	m.backend_pool = &pool
	lb_backend_start(&pool, count)
	defer lb_backend_destroy(&pool)
	defer if pool.profile do lb_report_backend_timing(&pool, host.tick_since(begin))

	if !lb_generate_code(&gen) {
		return false
	}
	elf_begin: host.Tick
	if pool.profile do elf_begin = host.tick_now()
	defer if pool.profile do pool.timing.elf = host.tick_since(elf_begin)
	ok := lb_write_object(m, path)
	if pool.show_stats do lb_log_worker_stats(&pool)
	return ok
}

lb_log_worker_stats :: proc(pool: ^lbBackendPool) {
	total: bac.Stats
	bac.aggregate_effeciency_stats(&total, &pool.serial_worker.stats)
	for &worker in pool.workers do bac.aggregate_effeciency_stats(&total, &worker.stats)
	log_stats(&total)
}

// vendored/odin-son/odinc/main.odin:297-331
log_stats :: proc(ctx: ^bac.Stats) {
	padded :: proc(vl: string, width: int) -> string {
		return strings.concatenate(
			{
				vl,
				strings.repeat(" ", max(width - len(vl), 0), context.temp_allocator),
			},
			context.temp_allocator,
		)
	}

	max_name_len := 0
	for enm in reflect.enum_fields_zipped(bac.Efficiency_Stat_Kind) {
		max_name_len = max(max_name_len, len(enm.name))
	}

	host.eprintfln(
		"  %s %s %s %s",
		padded("name", max_name_len),
		padded("total", 8),
		padded("ideal", 8),
		padded("t/i", 8),
	)
	for eff, kind in ctx.efficiency {
		name := reflect.enum_field_names(bac.Efficiency_Stat_Kind)[kind]
		host.eprintfln(
			"  %s % -8d % -8d % -8f",
			padded(name, max_name_len),
			eff.total,
			eff.ideal,
			f64(eff.total) / f64(eff.ideal),
		)
	}
}

lb_report_backend_timing :: proc(pool: ^lbBackendPool, elapsed: host.Duration) {
	t := pool.timing
	idle: host.Duration
	bodies_created := pool.serial_worker.bodies_created
	for &worker in pool.workers {
		idle += t.lowering - worker.busy
		bodies_created += worker.bodies_created
	}
	ms :: host.duration_milliseconds
	host.eprintf(
		"odinc2 backend: total_ms=%.2f prelude_ms=%.2f lower_ms=%.2f serial_tail_ms=%.2f graph_ms=%.2f inline_ms=%.2f emit_ms=%.2f elf_ms=%.2f worker_idle_ms=%.2f bodies_created=%d largest_ready_ms=%.2f scc_done_ms=%.2f largest=%s\n",
		ms(elapsed), ms(t.prelude), ms(t.lowering), ms(t.serial_tail),
		ms(t.call_graph), ms(t.inline), ms(t.emission), ms(t.elf), ms(idle),
		bodies_created, ms(t.largest_ready), ms(t.scc_done), t.largest_name,
	)
	if pool.worklist.largest != nil {
		host.eprintf(
			"odinc2 backend worklist: largest_finish_ms=%.2f largest=%s\n",
			ms(t.work_largest_finish),
			pool.worklist.largest.name,
		)
		for &worker, i in pool.workers {
			host.eprintf("odinc2 backend worker %d: busy_ms=%.2f idle_ms=%.2f\n", i, ms(worker.busy), ms(t.lowering - worker.busy))
			for span in worker.spans {
				host.eprintf("odinc2 backend span %d %.3f %.3f\n", i, ms(span.begin), ms(span.end))
			}
		}
	}
	if t.emission_longest > 0 {
		host.eprintf(
			"odinc2 backend emission: worker_ms=%.2f longest_ms=%.2f longest=%s\n",
			ms(t.emission_worker_time), ms(t.emission_longest), t.emission_longest_name,
		)
	}
}

lb_parse_opt_flags :: proc(list: string) -> (flags: bac.Opt_Flags, ok: bool) {
	if list == "none" do return {}, true
	list := list
	for name in strings.split_iterator(&list, ",") {
		flags += {reflect.enum_from_name(bac.Opt_Flag, name) or_return}
	}
	return flags, true
}

lb_write_object :: proc(m: ^lbModule, path: string) -> bool {
	context.allocator, _ = host.scratch_begin(m.allocator)
	procs, data := lb_canonical_symbols(m.elf_procs[:], m.elf_data[:])
	object := emit_elf(procs, data)
	if err := host.api->write_file(path, object); err != .None {
		host.eprintf("Could not write %s: %v\n", path, err)
		return false
	}
	return true
}

// Lowering on several threads declares symbols in the order the threads reach
// them, so the object instead orders procedures and named data by name and
// anonymous data by first use from them. Anonymous data nothing uses is
// dropped: it is local, and nothing but that order would tell it apart.
lb_canonical_symbols :: proc(procs: []Elf_Proc, data: []Elf_Data) -> ([]Elf_Proc, []Elf_Data) {
	NONE :: max(u32)
	Symbols :: struct {
		procs: []Elf_Proc,
		data:  []Elf_Data,
	}

	Proc_Key :: struct {
		name:    string,
		binding: Elf_Binding,
		id:      u32,
	}
	proc_keys := make([]Proc_Key, len(procs))
	for prc, id in procs do proc_keys[id] = {prc.name, prc.binding, u32(id)}
	slice.sort_by(proc_keys, proc(a, b: Proc_Key) -> bool {
		if a.name != b.name do return a.name < b.name
		return a.binding < b.binding
	})
	proc_id := make([]u32, len(procs))
	for key, i in proc_keys {
		if i > 0 {
			prev := proc_keys[i - 1]
			assert(prev.name != key.name || prev.binding != key.binding, key.name)
		}
		proc_id[key.id] = u32(i)
	}

	data_id := make([]u32, len(data))
	slice.fill(data_id, NONE)
	order := make([dynamic]u32, 0, len(data))
	named := make([dynamic]u32, 0, len(data))
	for item, id in data do if item.name != "" do append(&named, u32(id))
	symbols := Symbols{procs, data}
	context.user_ptr = &symbols
	slice.sort_by(named[:], data_less)
	for id in named do visit(&order, data_id, id)

	for key in proc_keys {
		for rel in procs[key.id].out.relocs {
			if rel.kind == .Tls || (rel.kind == .Global && rel.id < bac.RELOC_BIG_CONSTANT_BASE) {
				visit(&order, data_id, rel.id)
			}
		}
	}
	for i := 0; i < len(order); i += 1 {
		for rel in data[order[i]].relocs do if rel.kind == .Data do visit(&order, data_id, rel.id)
	}

	out_procs := make([]Elf_Proc, len(procs))
	for key, i in proc_keys {
		prc := procs[key.id]
		prc.out.relocs = slice.clone(prc.out.relocs)
		for &rel in prc.out.relocs {
			switch rel.kind {
			case .Text:
				if rel.id < ELF_LIBCALL_BASE do rel.id = proc_id[rel.id]
			case .Global:
				if rel.id < bac.RELOC_BIG_CONSTANT_BASE do rel.id = data_id[rel.id]
			case .Tls:
				rel.id = data_id[rel.id]
			case .Got:
			}
		}
		out_procs[i] = prc
	}

	out_data := make([]Elf_Data, len(order))
	anonymous := 0
	for id, i in order {
		item := data[id]
		if item.name == "" {
			item.name = fmt.aprintf("__$data-%d", anonymous)
			anonymous += 1
		}
		relocs := slice.clone(item.relocs)
		for &rel in relocs {
			rel.id = proc_id[rel.id] if rel.kind == .Proc else data_id[rel.id]
			assert(rel.id != NONE)
		}
		item.relocs = relocs
		out_data[i] = item
	}
	return out_procs, out_data

	visit :: proc(order: ^[dynamic]u32, data_id: []u32, id: u32) {
		if data_id[id] != NONE do return
		data_id[id] = u32(len(order))
		append(order, id)
	}

	// Only caller locations share a name; their images differ (see
	// `lb_source_code_location_global_symbol`), at the latest in the strings
	// they point to.
	data_less :: proc(a, b: u32) -> bool {
		symbols := (^Symbols)(context.user_ptr)
		data := symbols.data
		x, y := data[a], data[b]
		if x.name != y.name do return x.name < y.name
		if xb, yb := string(x.bytes), string(y.bytes); xb != yb do return xb < yb
		if len(x.relocs) != len(y.relocs) do return len(x.relocs) < len(y.relocs)
		for xr, i in x.relocs {
			yr := y.relocs[i]
			if xr.offset != yr.offset do return xr.offset < yr.offset
			if xr.kind != yr.kind do return xr.kind < yr.kind
			if xr.addend != yr.addend do return xr.addend < yr.addend
			if xr.kind == .Proc {
				if xn, yn := symbols.procs[xr.id].name, symbols.procs[yr.id].name; xn != yn do return xn < yn
				continue
			}
			xt, yt := data[xr.id], data[yr.id]
			if xt.name != yt.name do return xt.name < yt.name
			if xb, yb := string(xt.bytes), string(yt.bytes); xb != yb do return xb < yb
		}
		return false
	}
}
