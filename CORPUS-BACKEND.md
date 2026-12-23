# B0 backend corpus

The reference is the installed `odin` at `709b1cf` (LLVM 20.1.8) and the
matching `Odin/` checkout. Run from the enclosing `jit/` repository. The
corpus targets Linux amd64 and compares the program's exit status, stdout
and stderr after independently building and linking both sides.

## Prepare the corpus

```bash
scratch=$(mktemp -d /tmp/opencode/odinc2-b0.XXXXXX)
timeout -k 5s 300s odin build odinc2/tools/prepare_b0 "-out:$scratch/prepare_b0"
timeout -k 5s 300s "$scratch/prepare_b0" "$PWD" "$scratch/corpus"
timeout -k 5s 300s odin build odinc2/tools/build-diff "-out:$scratch/build-diff"
```

The output directory must be new. `$scratch/corpus/cases.tsv` is the ordered
invocation list. Skip the header; the first three tab-separated fields are
kind, case ID and absolute input path. Each subsequent field is one extra
compiler argument for both sides. `package` rows take a directory; `file`
rows take a single file with `-file`. The other kinds are retained in the
manifest and accounted for below. Keep the staged sources through the entire
comparison so both sides use the same source paths.

Run the oracle self-comparison in manifest order:

```bash
export LC_ALL=C TZ=UTC TERM=dumb TMPDIR=/tmp/opencode
timeout -k 5s 300s bash -ec '
  while IFS=$'\''\t'\'' read -r -a fields; do
    [[ ${fields[0]} = package || ${fields[0]} = file ]] || continue
    args=()
    for flag in "${fields[@]:3}"; do args+=("-build-flag:$flag"); done
    "$1/build-diff" "${fields[2]}" \
      -build-flag:-thread-count:1 \
      -build-flag:-no-escape-analysis -build-flag:-no-atomic-analysis \
      "${args[@]}"
  done < "$1/corpus/cases.tsv"
' bash "$scratch"
```

For port comparisons, add `-port:<built-odinc2>` to the runner invocation.
Add `-port-flag:-odin-swiftself` to test the port's optional R13 context
convention. The runner builds and links the oracle and
port separately; its comparisons do not test mixed-object ABI compatibility.

Build the oracle with `odin build <input> -target:linux_amd64 -build-mode:obj
-use-single-module -thread-count:1 -no-escape-analysis -no-atomic-analysis
-out:<absolute-object-path>` plus the row's arguments. `-use-single-module`
is oracle-only: at the default optimization level the oracle otherwise emits
many objects. The port uses `odinc2 build <input> -target:linux_amd64
-build-mode:obj -no-escape-analysis -no-atomic-analysis
-out:<absolute-object-path>` plus the row's arguments. Both compilers use real
thread-local storage; the port lowers every thread-local model as local-exec.

The runner links both objects with `cc -no-pie -o <executable> <object> -lm`.
The oracle verification used GNU/Linux with glibc. No extra linker arguments,
command-line arguments, fixture downloads, or asset generation are needed
for the execution rows.

Run with `timeout -k 5s 300s`, no terminal on the child's standard streams, and
empty stdin. Both sides use the same working directory and environment
(`LC_ALL=C`, `TZ=UTC`, `TERM=dumb` for the verification). Compare raw output
bytes and the child exit status or terminating signal. Keep timeout or shell
diagnostics separate from the child's stderr; `program/trap` intentionally
raises SIGILL. The Markdown cases `mixed_width_shift_counts` and
`distinct_scalar_types` normally exit 124 and 137 respectively. Confirm that
the watchdog actually fired before treating those numeric statuses as timeouts
(GNU `timeout --verbose` reports signals it sends).

## Ordered execution cases

The pinned oracle matched itself on all 358 execution rows after two
independent object builds, links, and runs per row. The verification
reported no build failures, link failures, timeouts, or output mismatches.
The smoke cases from `bit_counts` through `small_array_simd` were added
later and matched the oracle against itself in the same way.

| Case | Expected oracle result (stdout and stderr sizes in bytes) |
|---|---|
| `empty` — `odinc2/corpus/empty` | Exit 0; both streams empty |
| `runtime_print_string` — `odinc2/corpus/runtime_print_string` | Exit 0; writes `Hello from runtime.print_string!\n` to stderr |
| `hello` — `odinc2/corpus/hello` | Exit 0; writes `Hello, world!\n` to stdout |
| `byte_lanes_and_powers_of_two` — `odinc2/corpus/byte_lanes_and_powers_of_two` | Exit 0; stderr 2,902 bytes |
| `zero_stores` — `odinc2/corpus/zero_stores` | Exit 0; stderr 50 bytes |
| `rebuild_from_own_fields` — `odinc2/corpus/rebuild_from_own_fields` | Exit 0; writes `9 12 11315\n` to stderr |
| `bit_counts` — `odinc2/corpus/bit_counts` | Exit 0; stdout 9,539 bytes. Also matches with `-microarch:x86-64` (no POPCNT). |
| `shift_widths` — `odinc2/corpus/shift_widths` | Exit 0; stdout 371,340 bytes |
| `overflow_extrema` — `odinc2/corpus/overflow_extrema` | Exit 0; stdout 306,898 bytes |
| `switch_trees` — `odinc2/corpus/switch_trees` | Exit 0; stdout 6,188 bytes |
| `zero_globals` — `odinc2/corpus/zero_globals` | Exit 0; stdout 139 bytes |
| `sret_locals` — `odinc2/corpus/sret_locals` | Exit 0; stdout 283 bytes |
| `location_dedup` — `odinc2/corpus/location_dedup` | Exit 0; stdout 169 bytes |
| `small_array_simd` — `odinc2/corpus/small_array_simd` | Exit 0; stdout 2,934 bytes |
| `program/arithmetic` | Exit 45; both streams empty |
| `program/big-gen` | Exit 247; both streams empty |
| `program/boids` | Exit 127; stdout 260,090 bytes. Redirect stdio: a terminal on stdout selects the interactive infinite loop. |
| `program/debug-info` | Exit 219; both streams empty. Compare execution; debug information is outside M2. |
| `program/int128` | Exit 61; both streams empty |
| `program/lua` | Exit 132; stdout 9,567 bytes. Lua snippets are embedded. |
| `program/module-imports` | Exit 165; stdout 173 bytes. Pass `-define:MODULE_IMPORTS_BASE=0x20`, `-define:MODULE_IMPORTS_ENABLED=true`, and `-define:MODULE_IMPORTS_LABEL=constants`. |
| `program/regalloc-stress` | Exit 150; both streams empty. Use the existing `main.odin` without regenerating it. |
| `program/struct-copy` | Exit 10; both streams empty |
| `program/trap` | SIGILL (typically shell status 132); both child streams empty |
| `program/wasm` | Exit 207; stdout 32,872 bytes. Runs the checked-in interpreter natively with its existing embedded blobs. |
| `markdown/*` | 341 active non-`fail` fences, in document order; compare individual executable results. |
| `upstream/core/bytes` | Exit 0; both streams empty. Calls `test_index_byte_sanity` and `test_split_multi_mixed_lengths`. |
| `upstream/core/encoding/hex` | Exit 0; both streams empty. Calls `hex_encode`, `hex_decode`, and `hex_decode_into_buffer`. |
| `upstream/internal/aggregates` | Exit 0; both streams empty. Calls `test_small_parameter_copy`, `test_soa_fixed_equal`, `test_soa_fixed_equal_padding`, and `test_use_imported_proc_group_as_argument`. |

`test-programs` is staged using the native-reference entry-point adapter in
`script/script.odin`: keep the whole package tree and relative imports, rename
the integer-returning `main` and exit with its value from a void Odin `main`.
The same adapter applies to each standalone Markdown file. The Markdown
preparer also supplies `base:intrinsics` where the snippet relies on the
generated test package's import, and removes redundant file-scope `@(static)`
attributes using source positions from `core:odin/parser`, including globals
under file-scope `when`. Local statics are preserved. In particular, keep the
default `TEST_NATIVE_GLOBAL_REFERENCE=true`: the authored native reference
branch initializes self-referential globals at runtime. The `opt_level`
constants in the snippets remain source data; B0 does not run the old JIT's
optimization matrix.

The upstream inputs are scratch packages with a generated ordinary `main`.
They retain the selected checked-in test source and its relative imports,
call the listed procedures with `testing.T{seed = 1}`, and assert that no
test recorded an error. These procedures require neither test-runner
services nor test assets. This uses the same object build path as every
other B0 executable.

## Inputs tracked outside executable parity

- **`legacy-negative` (46):** The legacy `fail` naming convention describes
  rejection by `odinc` (see `tests/test_utils.odin`), not necessarily by this
  Odin version. Preserve these source fences unmodified for inspection. For
  the oracle probe, `odin check -file -no-entry-point -target:linux_amd64
  -thread-count:1 -no-escape-analysis -no-atomic-analysis` with referenced
  `TEST_CONFIG_*` arguments from `tests/test_utils.odin` rejected 42 of them.
  The oracle accepted `fail_switch_fallthrough_is_unsupported`,
  `fail_global_dangling_pointer_read`, `fail_global_relocatable_pointer_to_integer`,
  and `fail_anonymous_structs_are_distinct`. These rows are checker cases
  rather than B0 executable comparisons.
- **`disabled` (3):** `simd_u16_reduction_includes_every_lane`,
  `simd_word_mask_extracts_one_bit_per_lane`, and
  `multiply_add_preserves_intermediate_rounding` are explicitly marked
  `!odin` in `tests/TESTS.md`. Their emitted source is unmodified.
- **`generated-suite`:** `test-programs/wasm-control-flow` is a template and
  README, with no checked-in standalone `main.odin`. The separate
  `script/script.odin` generator produces 512 native stress programs by
  default under `.tmp/build/generated/wasm-control-flow/`, with checksums
  from its evaluator. Running `odin run script -- run-programs wasm-control-flow`
  to generate and compare them requires the legacy JIT and a writable scratch
  copy of the checkout: the script writes `.tmp/build` and can regenerate
  `test-programs/regalloc-stress/main.odin`. Select a reproducible subset
  with `wasm-control-flow/<seed>` or `STRESS_START` and `STRESS_COUNT` as
  described in its README. This generated family is tracked separately
  from the checked-in standalone program corpus.
