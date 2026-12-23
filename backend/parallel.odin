package backend

import "../checker"
import "../host"
import jobs "../pool"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/utils/arna"
import "core:container/priority_queue"
import "core:mem"
import "core:sync"

/// The backend runs on the global thread pool. Serial work runs on the main
/// thread (thread 0); with `threads` above one a parallel stage is one task per
/// pool thread plus a wait, during which the main thread takes tasks too (see
/// `lb_backend_run_stage`). With one thread there is no other thread: each stage
/// runs on the main thread and the procedure tails run where lowering closes each
/// body, in the original order.
lbBackendPool :: struct {
	threads:     int,
	workers:     []lbBackendWorker,
	worklist:    lbProcedureWorklist,
	serial_worker: lbBackendWorker,
	// Belongs to the single-threaded pipeline.
	emission:    lbAbiEmitStorage,
	profile:     bool,
	trace:       bool,
	show_stats:  bool,
	work_begin:  host.Tick,
	timing:      lbBackendTiming,
}

lbBackendWorker :: struct {
	permanent:     arna.Allocator,
	temporary:     arna.Allocator,
	busy:          host.Duration,
	spans:         [dynamic]lbBackendSpan,
	emission:      lbAbiEmitStorage,
	free_bodies:   ^lbAbiBodyStorage,
	bodies_created: int,
	// bac counts into the stats of each Proc without synchronisation, so every worker has its own.
	stats:         bac.Stats,
}

@(private, thread_local) lb_backend_worker: ^lbBackendWorker
@(private, thread_local) lb_curr_procedure: ^lbProcedure
@(private, thread_local) lb_symbols_depth: int

lb_lock_symbols :: proc(m: ^lbModule) {
	sync.recursive_mutex_lock(&m.symbols_mutex)
	lb_symbols_depth += 1
}

lb_unlock_symbols :: proc(m: ^lbModule) {
	lb_symbols_depth -= 1
	sync.recursive_mutex_unlock(&m.symbols_mutex)
}

lbBackendTiming :: struct {
	prelude, lowering, serial_tail:                        host.Duration,
	call_graph, inline, emission, elf:                       host.Duration,
	emission_worker_time, emission_longest:                  host.Duration,
	largest_ready, scc_done:                                 host.Duration,
	emission_longest_name, largest_name:                     string,
	work_largest_finish:                                     host.Duration,
}

lbBackendSpan :: struct {
	begin, end: host.Duration,
}

lbProcedureWorklist :: struct {
	heap:       priority_queue.Priority_Queue(lbProcedureTask),
	mutex:      sync.Mutex,
	ready:      sync.Cond,
	in_flight:  int,
	next_index: int,
	only_first: bool,
	first_done: int,
	largest:    ^lbProcedure,
	awaiting_parent:  map[^checker.DeclInfo][dynamic]lbProcedureTask,
	first_parents:    map[^checker.DeclInfo]struct{},
	has_dependencies: bool,
}

lbProcedureTask :: struct {
	p:           ^lbProcedure,
	span, index: int,
	first:       bool,
	matches:     bool,
}

lbReadyQueue :: struct {
	ids:                  []int,
	head, tail, finished: int,
	// Procedures whose stencils are final; the heaviest is emitted first.
	emit:                 priority_queue.Priority_Queue(lbEmitTask),
	emit_left:            int,
	mutex:                sync.Mutex,
	ready:                sync.Cond,
}

lbEmitTask :: struct {
	id, weight: int,
}

lb_backend_start :: proc(pool: ^lbBackendPool, count: int) {
	assert(count == checker.thread_pool_thread_count(&checker.global_thread_pool))
	pool.threads = count
	if count == 1 do return
	heap := host.api.allocator
	pool.workers = make([]lbBackendWorker, count, heap)
	for &worker in pool.workers {
		worker.spans.allocator = heap
		err := host.arena_init(&worker.permanent, jobs.PERMANENT_ARENA_RESERVE)
		assert(err == nil)
		err = host.arena_init(&worker.temporary, 1 << 30)
		assert(err == nil)
	}
}

lb_backend_destroy :: proc(pool: ^lbBackendPool) {
	heap := host.api.allocator
	destroy_bodies(&pool.serial_worker, heap)
	lb_abi_destroy_emit_storage(&pool.emission)
	for &worker in pool.workers {
		delete(worker.spans)
		destroy_bodies(&worker, heap)
		lb_abi_destroy_emit_storage(&worker.emission)
		host.arena_destroy(&worker.temporary)
		host.arena_destroy(&worker.permanent)
	}
	priority_queue.destroy(&pool.worklist.heap)
	for _, pending in pool.worklist.awaiting_parent do delete(pending)
	delete(pool.worklist.awaiting_parent)
	delete(pool.worklist.first_parents)
	delete(pool.workers, heap)

	destroy_bodies :: proc(worker: ^lbBackendWorker, heap: mem.Allocator) {
		for body := worker.free_bodies; body != nil; body = worker.free_bodies {
			worker.free_bodies = body.next_free
			lb_abi_destroy_body_storage(body)
			free(body, heap)
		}
	}
}

lb_backend_worker_allocators :: proc(
	worker: ^lbBackendWorker,
) -> (
	permanent, temporary: mem.Allocator,
) {
	lb_backend_worker = worker
	return arna.allocator(&worker.permanent), arna.allocator(&worker.temporary)
}

lb_enqueue_procedure :: proc(m: ^lbModule, p: ^lbProcedure) {
	if m.backend_pool.threads == 1 || !m.prelude_done {
		append(&m.procedures_to_generate, p)
		return
	}

	assert(lb_symbols_depth > 0 && lb_curr_procedure != nil)
	if p.is_foreign || p.worklist_queued do return
	p.worklist_queued = true
	// Even a discovery made by an eager helper may depend on the outer body.
	outer := lb_curr_procedure
	for outer.abi_parent != nil do outer = outer.abi_parent
	append(&outer.abi_body.discovered, p)
}

lb_worklist_task :: proc(work: ^lbProcedureWorklist, p: ^lbProcedure) -> lbProcedureTask {
	matches := lb_dev_first_matches(p.name)
	decl := checker.decl_info_of_entity(p.entity)
	task := lbProcedureTask{
		p = p, index = work.next_index, matches = matches,
		first = matches || decl in work.first_parents,
	}
	work.next_index += 1
	if p.body != nil && p.body.kind == .Ast_BlockStmt {
		block := &p.body.BlockStmt
		task.span = int(block.close.pos.offset - block.open.pos.offset)
	}
	return task
}

lb_worklist_parent :: proc(p: ^lbProcedure) -> ^checker.DeclInfo {
	decl := checker.decl_info_of_entity(p.entity)
	if decl == nil do return nil
	// A top-level procedure literal can have a global initializer as its parent declaration.
	return lb_enclosing_proc_decl(decl)
}

lb_worklist_init :: proc(m: ^lbModule) {
	work := &m.backend_pool.worklist
	sync.mutex_lock(&work.mutex)
	defer sync.mutex_unlock(&work.mutex)
	heap := host.api.allocator
	tasks := make([dynamic]lbProcedureTask, 0, len(m.procedures_to_generate), heap)
	if len(dev_first_procs) != 0 {
		work.first_parents = make(map[^checker.DeclInfo]struct{}, heap)
		for p in m.procedures_to_generate {
			if p.is_done || p.is_foreign || !lb_dev_first_matches(p.name) do continue
			work.only_first = dev_only_procs
			for parent := lb_worklist_parent(p); parent != nil; parent = lb_enclosing_proc_decl(parent) {
				work.first_parents[parent] = {}
			}
		}
	}
	work.awaiting_parent = make(map[^checker.DeclInfo][dynamic]lbProcedureTask, heap)
	for p in m.procedures_to_generate {
		if p.is_done || p.is_foreign || p.worklist_queued do continue
		p.worklist_queued = true
		task := lb_worklist_task(work, p)
		if parent := lb_worklist_parent(p); parent != nil {
			// A local procedure passed to a $ parameter can appear in the initial list.
			if e := sync.atomic_load(&parent.entity); e != nil && sync.atomic_load(&e.code_gen_procedure) != nil {
				owner := (^lbProcedure)(sync.atomic_load(&e.code_gen_procedure))
				if owner.is_done {
					append(&tasks, task)
					continue
				}
			}
			pending := work.awaiting_parent[parent]
			pending.allocator = heap
			append(&pending, task)
			work.awaiting_parent[parent] = pending
		} else {
			append(&tasks, task)
		}
	}
	work.has_dependencies = len(work.awaiting_parent) != 0
	clear(&m.procedures_to_generate)
	priority_queue.init_from_dynamic_array(
		&work.heap, tasks,
		proc(a, b: lbProcedureTask) -> bool {
			if a.first != b.first do return a.first
			if a.span != b.span do return a.span > b.span
			return a.index < b.index
		},
		priority_queue.default_swap_proc(lbProcedureTask),
	)
	if first, ok := priority_queue.peek_safe(work.heap); ok {
		work.largest = first.p
	}
}

lb_worklist_publish :: proc(work: ^lbProcedureWorklist, parent: ^lbProcedure, discovered: []^lbProcedure) {
	if !work.has_dependencies && len(discovered) == 0 do return
	sync.mutex_lock(&work.mutex)
	defer sync.mutex_unlock(&work.mutex)
	decl := checker.decl_info_of_entity(parent.entity)
	if pending, ok := work.awaiting_parent[decl]; ok {
		for task in pending {
			err := priority_queue.push(&work.heap, task)
			assert(err == .None)
			sync.cond_signal(&work.ready)
		}
		delete_key(&work.awaiting_parent, decl)
		delete(pending)
	}
	for p in discovered {
		err := priority_queue.push(&work.heap, lb_worklist_task(work, p))
		assert(err == .None)
		sync.cond_signal(&work.ready)
	}
}

lb_worklist_pop :: proc(work: ^lbProcedureWorklist) -> (lbProcedureTask, bool) {
	sync.mutex_lock(&work.mutex)
	defer sync.mutex_unlock(&work.mutex)
	for {
		task, ok := priority_queue.peek_safe(work.heap)
		if ok && (!work.only_first || task.first) {
			task = priority_queue.pop(&work.heap)
			work.in_flight += 1
			return task, true
		}
		if work.in_flight == 0 do return {}, false
		sync.cond_wait(&work.ready, &work.mutex)
	}
}

lb_worklist_finish :: proc(work: ^lbProcedureWorklist, task: lbProcedureTask) {
	sync.mutex_lock(&work.mutex)
	defer sync.mutex_unlock(&work.mutex)
	if work.only_first && task.matches do work.first_done += 1
	work.in_flight -= 1
	if work.in_flight == 0 do sync.cond_broadcast(&work.ready)
}

// thread_pool.cpp:218-289 (`thread_pool_add_task` and `thread_pool_wait`).
// `stage` drains a queue shared by its tasks, so one task per pool thread keeps
// every thread busy; a thread that picks up a second task finds the queue
// drained and returns at once. Per-thread state is indexed by
// `current_thread_index()`, which only one thread at a time has.
lb_backend_run_stage :: proc(pool: ^lbBackendPool, stage: checker.WorkerTaskProc, data: rawptr) {
	for _ in 0 ..< pool.threads do checker.thread_pool_add_task(stage, data)
	checker.thread_pool_wait()
}

lb_backend_run_worklist :: proc(data: rawptr) -> int {
	m := (^lbModule)(data)
	pool := m.backend_pool
	work := &pool.worklist
	worker := &pool.workers[checker.current_thread_index()]
	_, context.temp_allocator = lb_backend_worker_allocators(worker)
	defer lb_backend_worker = nil
	context.allocator = m.allocator
	for {
		task, ok := lb_worklist_pop(work)
		if !ok do return 0
		begin: host.Tick
		largest := pool.profile && task.p == work.largest
		if pool.profile do begin = host.tick_now()
		lb_generate_procedure(m, task.p)
		host.arena_reset(&worker.temporary, false)
		if pool.profile {
			end := host.tick_now()
			worker.busy += host.tick_diff(begin, end)
			if largest {
				pool.timing.work_largest_finish = host.tick_diff(pool.work_begin, end)
			}
			if pool.trace {
				append(&worker.spans, lbBackendSpan{
					host.tick_diff(pool.work_begin, begin), host.tick_diff(pool.work_begin, end),
				})
			}
		}
		lb_worklist_finish(work, task)
	}
}

lb_worker_stats :: proc(pool: ^lbBackendPool) -> ^bac.Stats {
	if !pool.show_stats do return nil
	worker := lb_backend_worker
	if worker == nil do worker = &pool.serial_worker
	return &worker.stats
}

lb_clear_worker_stats :: proc(pool: ^lbBackendPool) {
	pool.serial_worker.stats = {}
	for &worker in pool.workers do worker.stats = {}
}

lb_backend_take_body :: proc(pool: ^lbBackendPool) -> ^lbAbiBodyStorage {
	worker := lb_backend_worker
	if worker == nil do worker = &pool.serial_worker
	body := worker.free_bodies
	if body != nil {
		worker.free_bodies = body.next_free
		body.next_free = nil
	} else if pool.profile {
		worker.bodies_created += 1
	}

	if body == nil {
		body = new(lbAbiBodyStorage, host.api.allocator)
		lb_abi_init_body_storage(body)
	}
	return body
}

lb_backend_release_body :: proc(pool: ^lbBackendPool, body: ^lbAbiBodyStorage) {
	lb_abi_reset_body_storage(body)
	body.task = {}
	body.saved = {}
	body.inline_hints = nil
	body.discovered = {}
	worker := lb_backend_worker
	if worker == nil do worker = &pool.serial_worker
	body.next_free = worker.free_bodies
	worker.free_bodies = body
}

lb_ready_push :: proc(queue: ^lbReadyQueue, id: int) {
	queue.ids[queue.tail] = id
	queue.tail += 1
}

lbReadyItem :: enum {
	Done,
	Inline,
	Emit,
}

/// Inline items unlock further work, so they go before emission; emission tasks
/// only exist when the stage overlaps the two (more than one thread).
lb_ready_pop :: proc(queue: ^lbReadyQueue, parallel: bool) -> (int, lbReadyItem) {
	if parallel {
		sync.mutex_lock(&queue.mutex)
		for queue.head == queue.tail &&
		    priority_queue.len(queue.emit) == 0 &&
		    (queue.finished < len(queue.ids) || queue.emit_left > 0) {
			sync.cond_wait(&queue.ready, &queue.mutex)
		}
	}
	defer if parallel do sync.mutex_unlock(&queue.mutex)
	if queue.head != queue.tail {
		id := queue.ids[queue.head]
		queue.head += 1
		return id, .Inline
	}
	if parallel && priority_queue.len(queue.emit) != 0 {
		queue.emit_left -= 1
		return priority_queue.pop(&queue.emit).id, .Emit
	}
	assert(queue.finished == len(queue.ids) && queue.emit_left == 0)
	return 0, .Done
}
