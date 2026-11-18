# SIMD layer handoff

Branch `rebuild/simd-layer` starts from SDK main at `eaa84bddbf`.
The crate uses fixed byte arrays and supports sixteen lanes in hardware.
The plain implementations cover all widths admitted by each operation.

## Plain operations

- `cargo xtask aeneas simd` generated `FictionetSimd` with zero opaque
  declarations. `cargo xtask aeneas --check simd`, the translation's
  `lake build --wfail`, and the SIMD crate's Cargo checks passed.
- Charon gets `fictionet_model` through Cargo so consumers translate against
  the same plain bodies. The SDK facade exposes the crate. The pinned main
  predates the workspace lint table on `rebuild/lints`, so the crate declares
  the same strict lints locally.
- `leading_zeros` reduced in the pinned Lean kernel for a 64-bit input
  with bit 15 set. `SimdSpec.lowest_spec` proves the result for every nonzero
  64-bit mask using the first-set-bit semantics of `BitVec.ctz`.
- The full `SimdSpec` package and its thirteen translated witnesses passed
  `lake build --wfail`. All fifteen registered refinement theorems depend
  on `propext`, `Classical.choice` and `Quot.sound` only.
- The crate's plain paths allocate no heap memory. Each byte loop takes
  at most `N` iterations and each word loop at most `N / 4`. The transfer
  functions make one bounded slice copy.

| Lean theorem | Statement |
| --- | --- |
| `SimdSpec.splat_spec` | Every output lane contains the supplied byte. |
| `SimdSpec.add_spec`, `sub_spec`, `subs_spec` | Each lane has the wrapping sum, wrapping difference or saturating difference. |
| `SimdSpec.and_spec`, `or_spec`, `eq_spec`, `lt_spec` | Each lane has the bitwise result or the all-ones comparison marker. |
| `SimdSpec.shuffle_spec` | At widths divisible by 16, each lane takes the low-nibble selection in its own table block. |
| `SimdSpec.mask_spec` | At widths up to 64, bit `i` receives the high bit of lane `i`. |
| `SimdSpec.shl32_spec`, `shr32_spec` | At widths divisible by four, each little-endian word is shifted independently. Counts at least 32 yield zero. |
| `SimdSpec.load_spec`, `store_spec` | In-range transfers read or replace the exact interval. Stores preserve the original buffer on refusal. |
| `SimdSpec.lowest_spec` | The result is the index of the first set bit for every nonzero 64-bit mask. |

`SimdExamples.lean` checks zero-width broadcast, wrapping addition,
saturating subtraction, low-nibble selection across two blocks, partial
block rejection, exact-end load and out-of-range load, interior store and
out-of-range store, independent word shifts, a full-width shift, packed
high bits and first-set-bit selection.

## Instruction bodies

- `shuffle16_spec` and `mask16_spec` connect the translated sixteen-lane
  entry points to the width-generic lane specifications.
- `SimdSpec.Published.pshufb_shuffle` and `tbl_shuffle` show that masking the
  indices before the vendor operation gives the same shuffle.
  `pmovmskb_mask` and `armMask_mask` show that the vendor bit extraction
  and the Arm shift-and-reduce composition give the same mask.
- The [trust ledger](simd/TRUSTED.md) records four substitutions and the
  compile-time `FAST` choice. The reference translation emits zero opaque
  declarations.
- The integrated registry and differential tests passed on Ryzen 9 9900X
  with x86-64-v3, native and the plain model build. Baseline, hardware,
  model and Arm cross-target Clippy passed. The Apple M4 hardware runs
  are pending with the coordinator.
- A split-crate code-generation probe using the implemented wrappers emitted
  a seven-vector-instruction x86 string-scan loop. The Arm cross-build
  emitted `TBL`, `USHR`, `USHL` and `ADDV`. The classifier with the shared
  `shr32` still emits extra packing instructions.

## Open, in order

1. Gate the SIMD commit and obtain Apple M4 test results.
2. Merge the JSON lane tip and do base64url equivalence and benchmarks.
3. Profile JSON, optimize parser and string paths, and redo the proofs.

The existing checksum worktree owns its plain Rust optimization and proofs.
