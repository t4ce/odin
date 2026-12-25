package pool

import "../host"
import "../vendored/odin-son/utils/arna"
import "base:runtime"
import "core:mem"
import "core:sync"

DEFAULT_THREAD_COUNT :: 1

thread_count :: proc(requested: int) -> (count: int, ok: bool) {
	count = requested if requested > 0 else DEFAULT_THREAD_COUNT
	return count, true
}

GB_CACHE_LINE_SIZE :: 64

// common_memory.cpp:93-102,515-523. Each pool worker allocates from its own
// arenas (`Thread.permanent_arena`, `Thread.temporary_arena`); the main thread
// (index 0) keeps the arenas `bind_main_arenas` binds.
@(private, thread_local) permanent_arena: ^arna.Allocator
@(private, thread_local) temporary_arena: ^arna.Allocator

// Address space each thread's arenas reserve; only what is used gets committed.
when size_of(uintptr) == 8 {
	PERMANENT_ARENA_RESERVE :: 64 << 30
	TEMPORARY_ARENA_RESERVE :: 16 << 30
} else {
	PERMANENT_ARENA_RESERVE :: 1 << 30
	TEMPORARY_ARENA_RESERVE :: 256 << 20
}
// Each thread's scratch arenas (`host.scratch`), for the checker and bac.
SCRATCH_RESERVE :: 1 << 30

bind_main_arenas :: proc(permanent, temporary: ^arna.Allocator) {
	permanent_arena = permanent
	temporary_arena = temporary
}

// common_memory.cpp:93-102
@(private)
thread_init_arenas :: proc(t: ^Thread) {
	heap := host.api.allocator
	t.permanent_arena = new(arna.Allocator, heap)
	t.temporary_arena = new(arna.Allocator, heap)
	err := host.arena_init(t.permanent_arena, PERMANENT_ARENA_RESERVE)
	assert(err == nil)
	err = host.arena_init(t.temporary_arena, TEMPORARY_ARENA_RESERVE)
	assert(err == nil)
}

@(private)
thread_destroy_arenas :: proc(t: ^Thread) {
	heap := host.api.allocator
	host.arena_destroy(t.temporary_arena)
	host.arena_destroy(t.permanent_arena)
	free(t.temporary_arena, heap)
	free(t.permanent_arena, heap)
	t.temporary_arena, t.permanent_arena = nil, nil
}

// common_memory.cpp:573-611. Resolve the arena on each call: an allocator
// stored in a shared container can be used by a worker other than its creator.
// arna frees and resizes in place only at its own tail, so memory from another
// thread's arena is never touched.
@(private)
thread_arena_allocator_proc :: proc(
	data: rawptr, mode: mem.Allocator_Mode, size, alignment: int,
	old_memory: rawptr, old_size: int, loc := #caller_location,
) -> ([]byte, mem.Allocator_Error) {
	arena := permanent_arena if data == nil else temporary_arena
	if arena == nil {
		heap := host.api.allocator
		return heap.procedure(heap.data, mode, size, alignment, old_memory, old_size, loc)
	}
	switch mode {
	case .Alloc, .Alloc_Non_Zeroed, .Free, .Resize, .Resize_Non_Zeroed:
		return arna.allocator_proc(arena, mode, size, alignment, old_memory, old_size, loc)
	case .Free_All:
		panic("use arena_free_all directly")
	case .Query_Features:
		if old_memory != nil {
			(^mem.Allocator_Mode_Set)(old_memory)^ = {
				.Alloc, .Alloc_Non_Zeroed, .Free, .Resize, .Resize_Non_Zeroed, .Query_Features,
			}
		}
		return nil, nil
	case .Query_Info:
		return nil, .Mode_Not_Implemented
	}
	unreachable()
}

permanent_allocator :: proc() -> mem.Allocator {
	return {thread_arena_allocator_proc, nil}
}

temporary_allocator :: proc() -> mem.Allocator {
	return {thread_arena_allocator_proc, rawptr(uintptr(1))}
}

// threading.cpp:41-83
WorkerTaskProc :: proc(data: rawptr) -> int
WorkerTask :: struct {
	do_work: WorkerTaskProc,
	data:    rawptr,
	group:   ^TaskGroup, // or none
}
TaskRingBuffer :: struct {
	size:   int,
	buffer: []WorkerTask,
}
// NOTE(bill, 2026-10-02): each on cache lines of its own as "thieves" take from `top` whilst the owner works at `bottom`
TaskQueue :: struct #align(2 * GB_CACHE_LINE_SIZE) {
	top:    int,
	_:      [2 * GB_CACHE_LINE_SIZE - size_of(int)]byte,
	bottom: int,
	_:      [2 * GB_CACHE_LINE_SIZE - size_of(int)]byte,
	ring:   ^TaskRingBuffer,
}
Thread :: struct {
	idx:             int,
	queue:           TaskQueue,
	pool:            ^ThreadPool,
	handle:          host.Thread, // posix_handle; 0 for the main thread
	permanent_arena: ^arna.Allocator,
	temporary_arena: ^arna.Allocator,
	using _: struct #align(2 * GB_CACHE_LINE_SIZE) {
		waiting_futex: ^i32,
		waiting_value: i32,
		waiting_for:   i32,
	},
}

// thread_pool.cpp:16-19
@(private, thread_local)
current_thread: ^Thread

// thread_pool.cpp:26-49
GrabState :: enum {
	Grab_Success = 0,
	Grab_Empty   = 1,
	Grab_Failed  = 2,
}
ThreadPool :: struct {
	threads_allocator: mem.Allocator,
	// Only the threads that started; fixed once `thread_pool_init` returns.
	threads:           []Thread,
	// What was allocated for `threads`, which may be longer.
	threads_storage:   []Thread,
	running:           bool,
	// Set once `threads` is final; workers wait for it before reading `threads`.
	workers_released:  i32,
	// NOTE: on separate cache lines, as every task changes `tasks_left`
	using _: struct #align(2 * GB_CACHE_LINE_SIZE) {
		tasks_available: i32, // bumped to wake a sleeping worker
		sleeping:        i32, // workers asleep on `tasks_available`, or about to be
	},
	using _: struct #align(2 * GB_CACHE_LINE_SIZE) {
		tasks_left: i32,
	},
	thread_context:    runtime.Context,
}
// NOTE(bill): how many times an idle worker looks for a task before sleeping, so one adding small tasks
// one after another keeps the workers busy rather than waking one for each
THREAD_POOL_SPIN_COUNT :: 64
TaskGroup :: struct #align(GB_CACHE_LINE_SIZE) {
	tasks_left: i32,
}

// thread_pool.cpp:51-60
@(private)
thread_pool_task_done :: proc(pool: ^ThreadPool, task: WorkerTask) {
	if task.group != nil &&
	   sync.atomic_sub_explicit(&task.group.tasks_left, 1, .Acq_Rel) == 1 {
		sync.futex_broadcast((^sync.Futex)(&task.group.tasks_left))
	}
	sync.atomic_sub_explicit(&pool.tasks_left, 1, .Release)
}

current_thread_index :: proc() -> int {
	return current_thread.idx if current_thread != nil else 0
}

// thread_pool.cpp:62-90. The calling thread becomes thread 0 and runs tasks
// whenever it waits; only threads 1 and up are OS threads. They live until
// `thread_pool_destroy`, so every compile stage reuses them.
//
// A worker count of zero starts no thread: everything runs on the caller, in
// order. If the host cannot start a thread, the pool keeps the ones that did
// start (possibly none) and says so once; `thread_pool_thread_count` is the
// count actually available.
thread_pool_init :: proc(pool: ^ThreadPool, worker_count: int, worker_name: string) {
	pool.threads_allocator = permanent_allocator()
	pool.threads_storage = make([]Thread, worker_count + 1, pool.threads_allocator)
	pool.threads = pool.threads_storage
	pool.thread_context = context

	// NOTE: this needs to be initialized before any thread starts
	sync.atomic_store_explicit(&pool.running, true, .Seq_Cst)
	sync.atomic_store_explicit(&pool.workers_released, 0, .Seq_Cst)

	// setup the main thread
	thread_init(pool, &pool.threads[0], 0)
	current_thread = &pool.threads[0]

	started := 0
	for i in 1 ..< len(pool.threads) {
		if !thread_init_and_start(pool, &pool.threads[i], i) do break
		started += 1
	}
	// NOTE: no worker has read `threads` yet, as each waits for
	// `workers_released`; the release store publishes the final slice to them.
	pool.threads = pool.threads_storage[:started + 1]
	if started < worker_count {
		host.eprintfln(
			"warning: could not start worker threads; continuing with %d thread(s)",
			started + 1,
		)
	}
	sync.atomic_store_explicit(&pool.workers_released, 1, .Release)
	sync.futex_broadcast((^sync.Futex)(&pool.workers_released))
}

thread_pool_destroy :: proc(pool: ^ThreadPool) {
	sync.atomic_store_explicit(&pool.running, false, .Seq_Cst)

	for i in 1 ..< len(pool.threads) {
		t := &pool.threads[i]
		sync.atomic_add(&pool.tasks_available, 1)
		sync.futex_broadcast((^sync.Futex)(&pool.tasks_available))
		thread_join_and_destroy(t)
	}
	thread_queue_destroy(&pool.threads[0].queue)
	current_thread = nil

	delete(pool.threads_storage, pool.threads_allocator)
	pool.threads, pool.threads_storage = nil, nil
}

thread_pool_thread_count :: proc(pool: ^ThreadPool) -> int {
	return len(pool.threads)
}

// thread_pool.cpp:92-126
@(private)
task_ring_grow :: proc(ring: ^TaskRingBuffer, bottom, top: int) -> ^TaskRingBuffer {
	new_ring := task_ring_init(ring.size * 2)
	for i in top ..< bottom {
		new_ring.buffer[i % new_ring.size] = ring.buffer[i % ring.size]
	}
	return new_ring
}

@(private)
thread_pool_queue_push :: proc(t: ^Thread, task: WorkerTask) {
	bot := sync.atomic_load_explicit(&t.queue.bottom, .Relaxed)
	top := sync.atomic_load_explicit(&t.queue.top, .Acquire)
	cur_ring := sync.atomic_load_explicit(&t.queue.ring, .Relaxed)

	size := bot - top
	if size > cur_ring.size - 1 {
		// Queue is full
		new_ring := task_ring_grow(sync.atomic_load(&t.queue.ring), bot, top)
		sync.atomic_store(&t.queue.ring, new_ring)
		cur_ring = sync.atomic_load_explicit(&t.queue.ring, .Relaxed)
	}

	cur_ring.buffer[bot % cur_ring.size] = task
	sync.atomic_thread_fence(.Release)
	sync.atomic_add_explicit(&t.pool.tasks_left, 1, .Release)
	sync.atomic_store_explicit(&t.queue.bottom, bot + 1, .Relaxed)

	// NOTE(bill): one sleeping worker per task; waking them all made a loop adding small tasks mostly
	// wake-ups, as they were back asleep before the next. The fence pairs with the one in the worker loop.
	sync.atomic_thread_fence(.Seq_Cst)
	if sync.atomic_load_explicit(&t.pool.sleeping, .Relaxed) > 0 {
		sync.atomic_add(&t.pool.tasks_available, 1)
		sync.futex_signal((^sync.Futex)(&t.pool.tasks_available))
	}
}

// thread_pool.cpp:128-159
@(private)
thread_pool_queue_take :: proc(t: ^Thread, task: ^WorkerTask) -> GrabState {
	bot := sync.atomic_load_explicit(&t.queue.bottom, .Relaxed) - 1
	cur_ring := sync.atomic_load_explicit(&t.queue.ring, .Relaxed)
	sync.atomic_store_explicit(&t.queue.bottom, bot, .Relaxed)
	sync.atomic_thread_fence(.Seq_Cst)

	top := sync.atomic_load_explicit(&t.queue.top, .Relaxed)
	if top <= bot {
		// Queue is not empty
		task^ = cur_ring.buffer[bot % cur_ring.size]
		if top == bot {
			// Only one entry left in queue
			_, ok := sync.atomic_compare_exchange_strong_explicit(&t.queue.top, top, top + 1, .Seq_Cst, .Relaxed)
			if !ok {
				// Race failed
				sync.atomic_store_explicit(&t.queue.bottom, bot + 1, .Relaxed)
				return .Grab_Empty
			}
			sync.atomic_store_explicit(&t.queue.bottom, bot + 1, .Relaxed)
			return .Grab_Success
		}

		// We got a task without hitting a race
		return .Grab_Success
	} else {
		// Queue is empty
		sync.atomic_store_explicit(&t.queue.bottom, bot + 1, .Relaxed)
		return .Grab_Empty
	}
}

// thread_pool.cpp:161-215
@(private)
thread_pool_queue_steal :: proc(t: ^Thread, task: ^WorkerTask) -> GrabState {
	top := sync.atomic_load_explicit(&t.queue.top, .Acquire)
	sync.atomic_thread_fence(.Seq_Cst)
	bot := sync.atomic_load_explicit(&t.queue.bottom, .Acquire)

	ret := GrabState.Grab_Empty
	if top < bot {
		// Queue is not empty. Odin's Consume maps to LLVM monotonic, not C++ consume.
		cur_ring := sync.atomic_load_explicit(&t.queue.ring, .Acquire)
		task^ = cur_ring.buffer[top % cur_ring.size]
		_, ok := sync.atomic_compare_exchange_strong_explicit(&t.queue.top, top, top + 1, .Seq_Cst, .Relaxed)
		if !ok {
			ret = .Grab_Failed
		} else {
			ret = .Grab_Success
		}
	}
	return ret
}

@(private)
thread_pool_queue_has_tasks :: proc(t: ^Thread) -> bool {
	return sync.atomic_load_explicit(&t.queue.top, .Acquire) <
	       sync.atomic_load_explicit(&t.queue.bottom, .Acquire)
}

// Runs a task from another thread's queue; false if none had one
@(private)
thread_pool_steal :: proc(pool: ^ThreadPool) -> bool {
	idx := current_thread.idx
	for _ in pool.threads {
		idx = (idx + 1) % len(pool.threads)
		t := &pool.threads[idx]
		if !thread_pool_queue_has_tasks(t) do continue

		task: WorkerTask
		switch thread_pool_queue_steal(t, &task) {
		case .Grab_Empty:
			continue
		case .Grab_Success:
			task.do_work(task.data)
			thread_pool_task_done(pool, task)
			if sync.atomic_load_explicit(&pool.tasks_left, .Acquire) == 0 {
				sync.futex_signal((^sync.Futex)(&pool.tasks_left))
			}
			return true
		case .Grab_Failed:
			// NOTE: another thread took it, so there may be more
			return true
		}
	}
	return false
}

// thread_pool.cpp:218-225
thread_pool_add_task_pool :: proc(pool: ^ThreadPool, work: WorkerTaskProc, data: rawptr) -> bool {
	task := WorkerTask{do_work = work, data = data}
	thread_pool_queue_push(current_thread, task)
	return true
}

// thread_pool.cpp:227-265
thread_wait_for_owner :: proc(futex: ^i32, value, owner: i32) -> bool {
	if sync.atomic_load(futex) != value do return true
	self := current_thread
	if self != nil && owner > 0 {
		me := i32(self.idx) + 1
		if owner == me do return false
		sync.atomic_store(&self.waiting_futex, futex)
		sync.atomic_store(&self.waiting_value, value)
		sync.atomic_store(&self.waiting_for, owner)

		// NOTE(bill): a thread counts as waiting only while what it waits on is unchanged
		// when it clears its own `waiting_for` only once it has woken
		threads := self.pool.threads
		t := owner
		for i := 0; i <= len(threads); i += 1 {
			if t == me {
				sync.atomic_store(&self.waiting_for, 0)
				return false
			}
			other := &threads[t - 1]
			next := sync.atomic_load(&other.waiting_for)
			f := sync.atomic_load(&other.waiting_futex)
			if next == 0 || f == nil || sync.atomic_load(f) != sync.atomic_load(&other.waiting_value) {
				break
			}
			t = next
		}
	}
	for sync.atomic_load(futex) == value {
		sync.futex_wait((^sync.Futex)(futex), u32(value))
	}
	if self != nil do sync.atomic_store(&self.waiting_for, 0)
	return true
}

// thread_pool.cpp:268-289
thread_pool_wait_pool :: proc(pool: ^ThreadPool) {
	task: WorkerTask
	for sync.atomic_load_explicit(&pool.tasks_left, .Acquire) != 0 {
		// if we've got tasks on our queue, run them
		for thread_pool_queue_take(current_thread, &task) == .Grab_Success {
			task.do_work(task.data)
			thread_pool_task_done(pool, task)
		}
		// This must follow the take, so a change to rem_tasks cannot strand the wait.
		rem_tasks := sync.atomic_load_explicit(&pool.tasks_left, .Acquire)
		if rem_tasks == 0 do return
		sync.futex_wait((^sync.Futex)(&pool.tasks_left), u32(rem_tasks))
	}
}

// thread_pool.cpp:291-319
thread_pool_add_task_group :: proc(group: ^TaskGroup, work: WorkerTaskProc, data: rawptr) -> bool {
	sync.atomic_add_explicit(&group.tasks_left, 1, .Relaxed)
	task := WorkerTask{work, data, group}
	thread_pool_queue_push(current_thread, task)
	return true
}

thread_pool_wait_group :: proc(group: ^TaskGroup) {
	pool := current_thread.pool
	task: WorkerTask
	for {
		left := sync.atomic_load_explicit(&group.tasks_left, .Acquire)
		if left == 0 do return
		if thread_pool_queue_take(current_thread, &task) == .Grab_Success {
			task.do_work(task.data)
			thread_pool_task_done(pool, task)
			if sync.atomic_load_explicit(&pool.tasks_left, .Acquire) == 0 {
				sync.futex_signal((^sync.Futex)(&pool.tasks_left))
			}
			continue
		}
		if thread_pool_steal(pool) do continue
		sync.futex_wait((^sync.Futex)(&group.tasks_left), u32(left))
	}
}

// thread_pool.cpp:321-370
@(private)
thread_pool_thread_proc :: proc(t: ^Thread) {
	task: WorkerTask
	current_thread = t
	defer current_thread = nil
	pool := current_thread.pool

	worker_loop: for sync.atomic_load_explicit(&pool.running, .Seq_Cst) {
		// If we've got tasks to process, work through them
		finished_tasks := 0
		for thread_pool_queue_take(current_thread, &task) == .Grab_Success {
			task.do_work(task.data)
			thread_pool_task_done(pool, task)
			finished_tasks += 1
		}
		if finished_tasks > 0 && sync.atomic_load_explicit(&pool.tasks_left, .Acquire) == 0 {
			sync.futex_signal((^sync.Futex)(&pool.tasks_left))
		}

		// If there's still work somewhere and we don't have it, steal it
		for _ in 0 ..< THREAD_POOL_SPIN_COUNT {
			if thread_pool_steal(pool) do continue worker_loop
			sync.cpu_relax()
		}

		// If we've done all our work, and there's nothing to steal, go to sleep
		epoch := sync.atomic_load(&pool.tasks_available)
		sync.atomic_add_explicit(&pool.sleeping, 1, .Relaxed)
		sync.atomic_thread_fence(.Seq_Cst)
		// NOTE: a task added before `sleeping` was raised woke nobody, so look again
		has_tasks := false
		for &other in pool.threads do has_tasks |= thread_pool_queue_has_tasks(&other)
		if !has_tasks && sync.atomic_load(&pool.running) {
			sync.futex_wait((^sync.Futex)(&pool.tasks_available), u32(epoch))
		}
		sync.atomic_sub_explicit(&pool.sleeping, 1, .Relaxed)
	}
}

// threading.cpp:605-615. The thread's one-time setup: the pool's context, its
// own arenas and bac scratch space, which last until the pool is destroyed.
@(private)
internal_thread_proc :: proc(data: rawptr) {
	t := (^Thread)(data)
	context = t.pool.thread_context
	// `thread_pool_init` may still shrink `pool.threads` until it releases us.
	for sync.atomic_load_explicit(&t.pool.workers_released, .Acquire) == 0 {
		sync.futex_wait((^sync.Futex)(&t.pool.workers_released), 0)
	}
	permanent_arena = t.permanent_arena
	temporary_arena = t.temporary_arena
	defer permanent_arena, temporary_arena = nil, nil
	host.scratch_init(SCRATCH_RESERVE)
	defer host.scratch_deinit()
	thread_pool_thread_proc(t)
}

// threading.cpp:619-647
@(private)
task_ring_init :: proc(size: int) -> ^TaskRingBuffer {
	heap := host.api.allocator
	ring := new(TaskRingBuffer, heap)
	ring.size = size
	ring.buffer = make([]WorkerTask, size, heap)
	return ring
}

@(private)
thread_queue_destroy :: proc(q: ^TaskQueue) {
	heap := host.api.allocator
	delete(q.ring.buffer, heap)
	free(q.ring, heap)
}

@(private)
thread_init :: proc(pool: ^ThreadPool, t: ^Thread, idx: int) {
	t^ = {}
	// Size must be a power of 2
	t.queue.ring = task_ring_init(1 << 14)
	t.pool = pool
	t.idx = idx
}

// threading.cpp:649-668. False if the host could not start the thread; its
// setup is undone then.
@(private)
thread_init_and_start :: proc(pool: ^ThreadPool, t: ^Thread, idx: int) -> bool {
	thread_init(pool, t, idx)
	ok: bool
	t.handle, ok = host.api->thread_start(internal_thread_proc, t)
	if !ok {
		thread_queue_destroy(&t.queue)
		t^ = {}
		return false
	}
	// The worker waits on `workers_released`, so allocate its arenas only
	// after the integration has accepted the thread. A host without thread
	// support therefore costs no worker memory.
	thread_init_arenas(t)
	return true
}

// threading.cpp:670-681
@(private)
thread_join_and_destroy :: proc(t: ^Thread) {
	host.api->thread_join(t.handle)
	t.handle = 0

	thread_queue_destroy(&t.queue)
	thread_destroy_arenas(t)
}
