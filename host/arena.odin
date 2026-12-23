// Arenas over the Api's virtual memory. arna supplies the allocator; reserving,
// committing and releasing its memory goes through `api`, so the arenas work on
// any host.
package host

import "../vendored/odin-son/utils/arna"
import "base:runtime"

// Reserves `reserve` bytes for `slot`; nothing is committed until used.
arena_init :: proc(slot: ^arna.Allocator, reserve: uint) -> runtime.Allocator_Error {
	data := api->reserve(reserve) or_return
	slot^ = {
		ptr      = raw_data(data),
		reserved = uint(len(data)),
		asoc     = api,
		commit   = arena_commit,
	}
	return nil
}

// arna's commit callback; `asoc` is the Api the arena came from.
arena_commit :: proc(asoc: rawptr, ptr: rawptr, size: uint) -> runtime.Allocator_Error {
	a := (^Api)(asoc)
	return a->commit(ptr, size)
}

// Frees everything allocated; `decommit` also returns the memory to the host.
arena_reset :: proc(slot: ^arna.Allocator, decommit := true) {
	if decommit && slot.commited > 0 {
		a := (^Api)(slot.asoc)
		a->decommit(slot.ptr, slot.commited)
		slot.commited = 0
	}
	slot.pos = 0
}

// Decommits everything past `keep` bytes, which must be page aligned and not
// below the arena's position.
arena_trim :: proc(slot: ^arna.Allocator, keep: uint) {
	assert(slot.pos <= keep)
	if slot.commited <= keep do return
	a := (^Api)(slot.asoc)
	a->decommit(slot.ptr[keep:], slot.commited - keep)
	slot.commited = keep
}

arena_destroy :: proc(slot: ^arna.Allocator) {
	if slot.ptr != nil {
		a := (^Api)(slot.asoc)
		a->release(slot.ptr, slot.reserved)
	}
	slot^ = {}
}

// Per-thread scratch space: two arenas, so a scope can always take one that is
// not the allocator its results go to. Each thread that uses `scratch_begin`
// calls `scratch_init` once, before its first scope.
@(thread_local)
scratch: arna.Temps

scratch_init :: proc(size: uint) {
	for &s in scratch {
		assert(s.ptr == nil, "scratch is already initialized on this thread")
		err := arena_init(&s, size)
		assert(err == nil)
	}
}

scratch_deinit :: proc() {
	for &s in scratch do arena_destroy(&s)
}

// Opens a scratch scope: returns a scratch arena other than `clobber` and its
// position, which the scope's end restores. Scopes nest LIFO on one thread.
@(deferred_out = scratch_end)
scratch_begin :: proc(clobber: runtime.Allocator = {}) -> (runtime.Allocator, uint) {
	return scratch_get(clobber)
}

// `scratch_begin` without the deferred end; pair it with `scratch_end`.
scratch_get :: proc(clobber: runtime.Allocator = {}) -> (runtime.Allocator, uint) {
	s := &scratch[1] if clobber.data == &scratch[0] else &scratch[0]
	assert(s.ptr != nil, "scratch is not initialized on this thread")
	return arna.allocator(s), s.pos
}

scratch_end :: proc "contextless" (a: runtime.Allocator, pos: uint) {
	(^arna.Allocator)(a.data).pos = pos
}
