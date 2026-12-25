package checker

import jobs "../pool"
import "core:math/big"
import "core:mem"
import "core:strings"
import "core:sync"

BigInt :: big.Int
BigRat :: big.Rat
Allocator :: mem.Allocator
gbString :: strings.Builder

BlockingMutex :: sync.Mutex
RecursiveMutex :: sync.Recursive_Mutex
RwMutex :: sync.RW_Mutex
RWSpinLock :: sync.RW_Mutex
Futex :: i32

GB_CACHE_LINE_SIZE :: 64

Wait_Signal :: struct {
	futex: Futex,
}

// queue.cpp:1-17
MPSCNode :: struct($T: typeid) {
	next:  ^MPSCNode(T),
	value: T,
}

// Multiple Producer Single Consumer Lockless Queue
// URL: https://www.1024cores.net
MPSCQueue :: struct($T: typeid) {
	sentinel: MPSCNode(T),
	head:     ^MPSCNode(T),
	tail:     ^MPSCNode(T),
	count:    int,
}

// queue.cpp:85-105
MPMC_CACHE_LINE_SIZE :: 64
MPMCQueueAtomicIdx :: i32
MPMC_PAD0_OFFSET :: size_of(rawptr) * 2 + size_of(Allocator) + size_of(BlockingMutex) + size_of(i32) * 2
// Multiple Producer Multiple Consumer Queue
MPMCQueue :: struct($T: typeid) {
	nodes:    []T,
	indices:  []MPMCQueueAtomicIdx,
	mutex:    BlockingMutex,
	count:    MPMCQueueAtomicIdx,
	mask:     i32, // capacity-1, because capacity must be a power of 2
	pad0:     [(2 * MPMC_CACHE_LINE_SIZE - MPMC_PAD0_OFFSET) % MPMC_CACHE_LINE_SIZE]byte,
	head_idx: MPMCQueueAtomicIdx,
	pad1:     [MPMC_CACHE_LINE_SIZE - size_of(i32)]byte,
	tail_idx: MPMCQueueAtomicIdx,
}

WorkerTaskProc :: jobs.WorkerTaskProc
WorkerTask :: jobs.WorkerTask
TaskGroup :: jobs.TaskGroup
ThreadPool :: jobs.ThreadPool

ThreadPoolChunk :: struct($T: typeid) {
	items: [^]T,
	count: int,
	proc_: proc(items: [^]T, count: int),
}

ThreadPoolChunks :: struct($T: typeid) {
	group:  TaskGroup,
	chunks: [dynamic]ThreadPoolChunk(T),
}

PerThreadArraySlot :: struct($T: typeid) #align (2 * GB_CACHE_LINE_SIZE) {
	array:   [dynamic]T,
	padding: [2 * GB_CACHE_LINE_SIZE - size_of([dynamic]T)]u8,
}

PerThreadArray :: struct($T: typeid) {
	slots: []PerThreadArraySlot(T),
}

PtrMapEntry :: struct($K, $V: typeid) {
	key:   K,
	value: V,
}

// Keep iteration order stable across hash-map growth.
PtrMap :: struct($K, $V: typeid) {
	indices: map[K]int,
	entries: [dynamic]PtrMapEntry(K, V),
}

StringMap :: struct($V: typeid) {
	using _: PtrMap(string, V),
}

StringHashKey :: struct {
	string: string,
	hash:   u32,
}

PtrSet :: struct($T: typeid) {
	indices: map[T]int,
	entries: [dynamic]T,
}

StringSet :: PtrSet(string)

MultiMapEntry :: struct($K, $V: typeid) {
	using _: PtrMapEntry(K, V),
	next:    int,
}

MultiMap :: struct($K, $V: typeid) {
	first:   map[K]int, // Indices are one-based so an absent head or link is zero.
	entries: [dynamic]MultiMapEntry(K, V),
}

InternedString :: struct {
	value: u32,
}

String16 :: struct {
	text: [^]u16,
	len:  int,
}

Path :: struct {
	basename: string,
	name:     string,
	ext:      string,
}

FileInfo :: struct {
	name:     string,
	fullpath: string,
	size:     i64,
	is_dir:   bool,
	origin:   u64,
	bytes:    []u8,
}

ReadDirectoryError :: enum i32 {
	ReadDirectory_None,
	ReadDirectory_InvalidPath,
	ReadDirectory_NotExists,
	ReadDirectory_Permission,
	ReadDirectory_NotDir,
	ReadDirectory_Empty,
	ReadDirectory_Unknown,
	ReadDirectory_Outside,
	ReadDirectory_COUNT,
}

ReadDirectory_None :: ReadDirectoryError.ReadDirectory_None
ReadDirectory_InvalidPath :: ReadDirectoryError.ReadDirectory_InvalidPath
ReadDirectory_NotExists :: ReadDirectoryError.ReadDirectory_NotExists
ReadDirectory_Permission :: ReadDirectoryError.ReadDirectory_Permission
ReadDirectory_NotDir :: ReadDirectoryError.ReadDirectory_NotDir
ReadDirectory_Empty :: ReadDirectoryError.ReadDirectory_Empty
ReadDirectory_Unknown :: ReadDirectoryError.ReadDirectory_Unknown
ReadDirectory_Outside :: ReadDirectoryError.ReadDirectory_Outside
ReadDirectory_COUNT :: ReadDirectoryError.ReadDirectory_COUNT

LoadedFile :: struct {
	handle: rawptr,
	data:   rawptr,
	size:   i32,
}

LoadedFileError :: enum i32 {
	LoadedFile_None,
	LoadedFile_Empty,
	LoadedFile_FileTooLarge,
	LoadedFile_Invalid,
	LoadedFile_NotExists,
	LoadedFile_Permission,
	LoadedFile_Outside,
	LoadedFile_COUNT,
}

LoadedFile_None :: LoadedFileError.LoadedFile_None
LoadedFile_Empty :: LoadedFileError.LoadedFile_Empty
LoadedFile_FileTooLarge :: LoadedFileError.LoadedFile_FileTooLarge
LoadedFile_Invalid :: LoadedFileError.LoadedFile_Invalid
LoadedFile_NotExists :: LoadedFileError.LoadedFile_NotExists
LoadedFile_Permission :: LoadedFileError.LoadedFile_Permission
LoadedFile_Outside :: LoadedFileError.LoadedFile_Outside
LoadedFile_COUNT :: LoadedFileError.LoadedFile_COUNT

ConfineResult :: enum i32 {
	Confine_Ok,
	Confine_NotExists,
	Confine_Outside,
	Confine_Permission,
	Confine_Invalid,
}

Confine_Ok :: ConfineResult.Confine_Ok
Confine_NotExists :: ConfineResult.Confine_NotExists
Confine_Outside :: ConfineResult.Confine_Outside
Confine_Permission :: ConfineResult.Confine_Permission
Confine_Invalid :: ConfineResult.Confine_Invalid

ConfineKind :: enum i32 {
	ConfineKind_File,
	ConfineKind_Dir,
	ConfineKind_Link,
}

ConfineKind_File :: ConfineKind.ConfineKind_File
ConfineKind_Dir :: ConfineKind.ConfineKind_Dir
ConfineKind_Link :: ConfineKind.ConfineKind_Link

gbFileError :: enum i32 {
	gbFileError_None,
	gbFileError_Invalid,
	gbFileError_InvalidFilename,
	gbFileError_Exists,
	gbFileError_NotExists,
	gbFileError_Permission,
	gbFileError_TruncationFailure,
}

gbFileError_None :: gbFileError.gbFileError_None
gbFileError_Invalid :: gbFileError.gbFileError_Invalid
gbFileError_InvalidFilename :: gbFileError.gbFileError_InvalidFilename
gbFileError_Exists :: gbFileError.gbFileError_Exists
gbFileError_NotExists :: gbFileError.gbFileError_NotExists
gbFileError_Permission :: gbFileError.gbFileError_Permission
gbFileError_TruncationFailure :: gbFileError.gbFileError_TruncationFailure

when ODIN_OS == .Windows {
	gbAffinity :: struct {
		is_accurate:  b32,
		core_count:   int,
		thread_count: int,
		core_masks:   [8 * size_of(uint)]uint,
	}
} else {
	gbAffinity :: struct {
		is_accurate:      b32,
		core_count:       int,
		thread_count:     int,
		threads_per_core: int,
	}
}

LLVMOpaqueMetadata :: struct {}
lbModule :: struct {}
lbProcedure :: struct {}
