#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
OUT=${OUT:-.scratch/selfhost}
T=${TIMEOUT:-900}
D=-define:REGALLOC_QUADRATIC_CHECKS=false
mkdir -p "$OUT"

compile() {
	timeout -k 5s "$T" "$1" build . -build-mode:obj $D \
		-thread-count:16 -disable-assert -dev-inline -no-bounds-check -out:"$2" 2>"$2.log" || {
		tail -n 20 "$2.log" >&2
		return 1
	}
}

link() {
	cc -no-pie -o "$2" "$1" -lm
}

step() {
	echo "== $*" >&2
}

step "stage1: odin (LLVM, -debug) -> $OUT/stage1"
timeout -k 5s "$T" odin build . -debug $D -out:"$OUT/stage1"

step "stage1 compiles the repo -> stage2"
time compile "$OUT/stage1" "$OUT/stage2.o"
link "$OUT/stage2.o" "$OUT/stage2"

step "stage2 compiles the repo -> stage3"
time compile "$OUT/stage2" "$OUT/stage3.o"
link "$OUT/stage3.o" "$OUT/stage3"

md5sum "$OUT"/stage{2,3}.o
if cmp -s "$OUT/stage2.o" "$OUT/stage3.o"; then
	echo "OK: self-hosting fixpoint holds"
else
	echo "FAIL: stage objects differ" >&2
	exit 1
fi
