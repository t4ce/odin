package backend

import "../host"
import "../checker"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/bac/amd64"
import "../vendored/odin-son/bac/ssa"
import "../vendored/odin-son/utils/arna"
import "core:mem"
import "core:slice"
import jobs "../pool"
import "core:container/priority_queue"
import "core:sync"

lbInlineProc :: struct {
	stencil:    bac.Stencil,
	params:     []bac.Param_Spec,
	ccid:       u32,
	candidate:  bool,
	inlining:   checker.ProcInlining,
	call_hints: map[u32]checker.ProcInlining,
}

lb_inline_proc_metadata :: proc(p: ^lbProcedure) -> (saved: lbInlineProc) {
	saved.ccid = p.abi_function_type.ccid
	saved.call_hints = p.abi_body.inline_hints
	saved.candidate =
		saved.ccid == amd64.AMD64_SYSTEMV_CC && !checker.base_type(p.type).Proc.c_vararg
	if e := p.entity; e != nil {
		if sync.atomic_load(&e.flags) & checker.EntityFlag_Cold != 0 do saved.candidate = false
		// Implicit backend calls do not resolve hints through the call expression.
		if decl := e.decl_info; decl != nil && decl.proc_lit != nil {
			assert(decl.proc_lit.kind == checker.Ast_ProcLit)
			saved.inlining = decl.proc_lit.ProcLit.inlining
		}
	}
	return
}

lb_compact_stencil :: proc(ir: ^bac.Proc, allocator: mem.Allocator) -> bac.Stencil {
	bac.compact(ir)
	stencil := bac.get_stencil(ir)
	stencil.mem = slice.clone(stencil.mem, allocator)
	return stencil
}

lb_mount_writable_stencil :: proc(
	body: ^lbAbiBodyStorage,
	stencil: bac.Stencil,
	stats: ^bac.Stats,
) -> bac.Proc {
	ir := bac.Proc{node_spec = &ssa.SPEC, mem = &body.graph, temps = &body.temps}
	bac.mount_stencil(&ir, stencil)
	ir.stats = stats
	return ir
}

lb_inline_and_optimize :: proc(m: ^lbModule) {
	context.allocator, _ = host.scratch_begin(m.allocator)
	pool := m.backend_pool
	begin: host.Tick
	if pool.profile do begin = host.tick_now()

	Component :: struct {
		members: []u32,
		pending: int,
		left:    int,
	}
	Visit :: struct {
		index, lowlink: int,
		component:     int,
		on_stack:      bool,
	}
	Call_Graph :: struct {
		calls:       [][]bac.Sym_Ref,
		callers:     [][dynamic]u32,
		visits:      []Visit,
		components:  [dynamic]Component,
		stack:       [dynamic]u32,
		next_index:  int,
	}
	Inline_Stats :: struct {
		count, bytes_delta, peak_delta: int,
		emit_elapsed, emit_longest:     host.Duration,
		emit_longest_id:                int,
	}
	Inline_Work :: struct {
		m:                            ^lbModule,
		graph:                        Call_Graph,
		queue:                        lbReadyQueue,
		stats:                        []Inline_Stats,
		parallel:                     bool,
		count:                        int,
		stencil_count, stencil_bytes: int,
		largest_weight:               int,
		stage_begin:                  host.Tick,
	}
	work := Inline_Work{
		m        = m,
		stats    = make([]Inline_Stats, pool.threads),
		parallel = len(pool.workers) != 0,
	}
	build_graph(&work)
	if pool.profile {
		pool.timing.call_graph = host.tick_since(begin)
		begin = host.tick_now()
	}
	work.stage_begin = begin
	lb_backend_run_stage(pool, run_stage, &work)
	assert(work.queue.finished == work.count)
	if pool.profile {
		pool.timing.inline = host.tick_since(begin)
		begin = host.tick_now()
	}
	if !work.parallel do lb_emit_inline_procs(m)
	if pool.profile {
		pool.timing.emission = host.tick_since(begin)
		for stats in work.stats {
			pool.timing.emission_worker_time += stats.emit_elapsed
			if stats.emit_longest > pool.timing.emission_longest {
				pool.timing.emission_longest = stats.emit_longest
				pool.timing.emission_longest_name = m.elf_procs[stats.emit_longest_id].name
			}
		}
	}

	stencil_bytes := work.stencil_bytes
	peak_stencil_bytes := stencil_bytes
	inline_count := 0
	for stats in work.stats {
		inline_count += stats.count
		stencil_bytes += stats.bytes_delta
		peak_stencil_bytes += stats.peak_delta
	}
	peak_stencil_bytes = max(peak_stencil_bytes, stencil_bytes)
	if dev_inline {
		if _, enabled := host.api->getenv("ODINC2_INLINE_STATS", context.allocator); enabled {
			host.eprintf(
				"odinc2 inline: call sites inlined: %d; procedures with stencils: %d; procedures dropped: 0; peak stencil bytes: %d%s\n",
				inline_count,
				work.stencil_count,
				peak_stencil_bytes,
				" (approximate)" if work.parallel else "",
			)
		}
	}

	build_graph :: proc(work: ^Inline_Work) {
		m := work.m
		count := len(m.elf_procs)
		work.count = count
		resize(&m.inline_procs, count)
		graph := &work.graph
		graph^ = {
			calls      = make([][]bac.Sym_Ref, count),
			callers    = make([][dynamic]u32, count),
			visits     = make([]Visit, count),
			components = make([dynamic]Component, 0, count, context.allocator),
			stack      = make([dynamic]u32, 0, count, context.allocator),
		}

		for saved, id in m.inline_procs {
			if len(saved.stencil.mem) == 0 do continue
			work.stencil_count += 1
			work.stencil_bytes += len(saved.stencil.mem)

			slot: arna.Allocator
			ir := bac.Proc{node_spec = &ssa.SPEC, mem = &slot}
			bac.mount_stencil(&ir, saved.stencil)
			sym, sym_count := bac.get_sym_count(&ir)
			// Inlining mutates the symbol outputs, so save the original call sites.
			calls := make([]bac.Sym_Ref, sym_count)
			for i := sym_count; ref in bac.sym_iter_next(&ir, sym, &i) {
				assert(ref.type == .Func && int(ref.id) < count)
				calls[i] = ref
				graph.callers[ref.id].allocator = context.allocator
				append(&graph.callers[ref.id], u32(id))
			}
			// Symbol ids follow the order threads declared them in; the nodes come
			// from lowering one body and are the same in every build.
			slice.sort_by(calls, proc(a, b: bac.Sym_Ref) -> bool {
				return a.node < b.node
			})
			graph.calls[id] = calls
		}

		for visit, id in graph.visits {
			if visit.index == 0 do strong_connect(graph, u32(id))
		}

		// Members of one component never inline each other, so each is a separate item.
		work.queue.ids = make([]int, count)
		for &component, id in graph.components {
			for member in component.members {
				for caller in graph.callers[member] {
					caller_component := graph.visits[caller].component
					if caller_component != id do graph.components[caller_component].pending += 1
				}
			}
		}
		for &component in graph.components {
			component.left = len(component.members)
			if component.pending == 0 {
				for member in component.members do lb_ready_push(&work.queue, int(member))
			}
		}
		if work.parallel {
			work.queue.emit_left = work.stencil_count
			priority_queue.init(
				&work.queue.emit,
				proc(a, b: lbEmitTask) -> bool {
					if a.weight != b.weight do return a.weight > b.weight
					return a.id < b.id
				},
				priority_queue.default_swap_proc(lbEmitTask),
				work.stencil_count,
			)
		}
	}

	run_stage :: proc(data: rawptr) -> int {
		work := (^Inline_Work)(data)
		pool := work.m.backend_pool
		index := jobs.current_thread_index()
		if !work.parallel {
			run_components(work, work.m.allocator, &pool.emission, &work.stats[index])
			return 0
		}

		worker := &pool.workers[index]
		context.allocator, context.temp_allocator = lb_backend_worker_allocators(worker)
		defer lb_backend_worker = nil
		run_components(work, context.allocator, &worker.emission, &work.stats[index])
		return 0
	}

	run_components :: proc(
		work: ^Inline_Work,
		allocator: mem.Allocator,
		emission: ^lbAbiEmitStorage,
		stats: ^Inline_Stats,
	) {
		graph := &work.graph
		queue := &work.queue
		pool := work.m.backend_pool
		body := lb_backend_take_body(pool)
		defer lb_backend_release_body(pool, body)
		for {
			item, kind := lb_ready_pop(queue, work.parallel)
			if kind == .Done do break
			if kind == .Emit {
				begin := host.tick_now()
				emit_inline_proc(work.m, item, body, emission)
				lb_abi_reset_body_storage(body)
				elapsed := host.tick_since(begin)
				stats.emit_elapsed += elapsed
				if elapsed > stats.emit_longest {
					stats.emit_longest = elapsed
					stats.emit_longest_id = item
				}
				continue
			}

			id := u32(item)
			component := graph.visits[id].component
			if len(graph.calls[id]) != 0 {
				caller := &work.m.inline_procs[id]
				caller_weight := lb_inline_weight_category(caller.stencil.weight)
				ir := lb_mount_writable_stencil(body, caller.stencil, lb_worker_stats(pool))
				defer lb_abi_reset_body_storage(body)

				changed := false
				for ref in graph.calls[id] {
					callee := &work.m.inline_procs[ref.id]
					if !callee.candidate || graph.visits[ref.id].component == component do continue
					hint := caller.call_hints[ref.id]
					if hint == checker.ProcInlining_no_inline ||
					   callee.inlining == checker.ProcInlining_no_inline {
						continue
					}

					forced := hint == checker.ProcInlining_inline ||
					          callee.inlining == checker.ProcInlining_inline
					if !forced {
						if callee.stencil.weight > 1000 do continue
						// The call sites before any inlining: how many are left at a given
						// moment depends on which callers other threads got to first.
						count := len(graph.callers[ref.id])
						callee_weight := lb_inline_weight_category(callee.stencil.weight * count)
						if !lb_inline_weight_can_merge(caller_weight, callee_weight) && count > 1 {
							continue
						}
					}

					node := bac.get_node(&ir, ref.node)
					if node.rtype == bac.DEAD_NODE_KIND do continue
					// An earlier callee can leave subsequent calls without control.
					if bac.get_inputs(&ir, ref.node)[0] == 0 do continue
					assert(node.itype == .Call && len(callee.stencil.mem) != 0)
					ssa.inline_call(&ir, ref.node, callee.stencil)
					stats.count += 1
					changed = true
				}
				if changed {
					lb_optimize_graph(&ir)
					stats.bytes_delta -= len(caller.stencil.mem)
					// Individual stencils cannot be freed from their owning arenas.
					caller.stencil = lb_compact_stencil(&ir, allocator)
					stats.bytes_delta += len(caller.stencil.mem)
					stats.peak_delta = max(stats.peak_delta, stats.bytes_delta)
				}
			}

			// Publish stencils before releasing their dependent components.
			if work.parallel do sync.mutex_lock(&queue.mutex)
			old_tail := queue.tail
			left := &graph.components[component].left
			left^ -= 1
			if left^ == 0 {
				for member in graph.components[component].members {
					for caller in graph.callers[member] {
						caller_component := graph.visits[caller].component
						if caller_component == component do continue
						pending := &graph.components[caller_component].pending
						pending^ -= 1
						if pending^ != 0 do continue
						for ready in graph.components[caller_component].members {
							lb_ready_push(queue, int(ready))
						}
					}
				}
			}
			queue.finished += 1
			if work.parallel {
				// Callers only read this stencil from now on, so it can be emitted
				// while the rest of the call graph is still being inlined.
				saved := &work.m.inline_procs[id]
				pushed := len(saved.stencil.mem) != 0
				if pushed {
					priority_queue.push(&queue.emit, lbEmitTask{int(id), saved.stencil.weight})
					if pool.profile && saved.stencil.weight > work.largest_weight {
						work.largest_weight = saved.stencil.weight
						pool.timing.largest_ready = host.tick_since(work.stage_begin)
						pool.timing.largest_name = work.m.elf_procs[id].name
					}
				}
				if queue.finished == len(queue.ids) && pool.profile {
					pool.timing.scc_done = host.tick_since(work.stage_begin)
				}
				if pushed || queue.tail != old_tail || queue.finished == len(queue.ids) {
					sync.cond_broadcast(&queue.ready)
				}
				sync.mutex_unlock(&queue.mutex)
			}
		}
	}

	strong_connect :: proc(graph: ^Call_Graph, id: u32) {
		stack_mark := len(graph.stack)
		graph.next_index += 1
		visit := &graph.visits[id]
		visit.index = graph.next_index
		visit.lowlink = graph.next_index
		visit.on_stack = true
		append(&graph.stack, id)

		for ref in graph.calls[id] {
			callee := &graph.visits[ref.id]
			if callee.index == 0 {
				strong_connect(graph, ref.id)
				visit.lowlink = min(visit.lowlink, callee.lowlink)
			} else if callee.on_stack {
				visit.lowlink = min(visit.lowlink, callee.index)
			}
		}

		if visit.lowlink == visit.index {
			for member in graph.stack[stack_mark:] {
				graph.visits[member].component = len(graph.components)
				graph.visits[member].on_stack = false
			}
			append(&graph.components, Component{members = slice.clone(graph.stack[stack_mark:])})
			resize(&graph.stack, stack_mark)
		}
	}
}

lb_emit_inline_procs :: proc(m: ^lbModule) {
	pool := m.backend_pool
	assert(len(pool.workers) == 0)
	body := lb_backend_take_body(pool)
	defer lb_backend_release_body(pool, body)
	for &saved, id in m.inline_procs {
		if len(saved.stencil.mem) == 0 do continue
		emit_inline_proc(m, id, body, &pool.emission)
		lb_abi_reset_body_storage(body)
	}
}

emit_inline_proc :: proc(
	m: ^lbModule,
	id: int,
	body: ^lbAbiBodyStorage,
	emission: ^lbAbiEmitStorage,
) {
	saved := &m.inline_procs[id]
	ft := lbFunctionType{ccid = saved.ccid}
	p := lbProcedure{
		ir        = lb_mount_writable_stencil(body, saved.stencil, lb_worker_stats(m.backend_pool)),
		allocator = arna.allocator(&body.meta),
		params    = saved.params,
		finished  = true,
		metadata  = {abi_function_type = &ft},
	}
	m.elf_procs[id].out = lb_abi_emit_body(&p, m.abi_regalloc_mode, emission)
}

lbInlineWeightCategory :: enum {
	Light,
	Light_Medium,
	Medium,
	Medium_Heavy,
	Heavy,
}

lb_inline_weight_category :: proc(weight: int) -> lbInlineWeightCategory {
	switch weight {
	case 0 ..< 10:
		return .Light
	case 10 ..< 30:
		return .Light_Medium
	case 30 ..< 50:
		return .Medium
	case 50 ..< 100:
		return .Medium_Heavy
	case:
		return .Heavy
	}
}

lb_inline_weight_can_merge :: proc(caller, callee: lbInlineWeightCategory) -> bool {
	if caller < .Medium && callee > .Medium do return false
	return callee < .Medium || (caller == callee && caller == .Medium)
}
