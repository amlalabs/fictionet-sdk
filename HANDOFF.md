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
- The [trust ledger](simd/TRUSTED.md) records six substitutions and the
  compile-time `FAST` choice. The reference translation emits zero opaque
  declarations.
- `SimdSpec.shl32_16_spec` and `shr32_16_spec` connect the fixed-width
  word shifts to their generic definitions. `SimdSpec.Published.pslld_shl32`
  and `psrld_shr32` connect Intel's shift semantics to the same definitions.
  The proof package and the four theorem axiom audits passed. The normal
  Ryzen differential tests exercised single-bit words and random vectors.
  The complete 32-bit sweeps are available as ignored long tests.
- The integrated registry and differential tests passed on Ryzen 9 9900X
  with x86-64-v3, native and the plain model build. Baseline, hardware,
  model and Arm cross-target Clippy passed. The Apple M4 hardware runs
  are pending with the coordinator.
- A split-crate code-generation probe using the implemented wrappers emitted
  a seven-vector-instruction x86 string-scan loop. The Arm cross-build
  emitted `TBL`, `USHR`, `USHL` and `ADDV`. The classifier with the shared
  `shr32` still emits extra packing instructions.

## Base64url

Merged JSON lane tip `0aa04649b7` at `991fb214a6`. The merge was clean.
The overlap is confined to base64 Rust and the base64 refinement modules.
The JSON lane's parser and number proofs came in with the merge.

The implementation passes the JSON crate's baseline, x86-64-v3, native,
and model tests, including the scalar comparison for every input byte in
every decode lane. The larger decoder speedup is concentrated on full
blocks. The implementation removes the Rust `const` qualifier from `base64::encode`
because the instruction path executes at runtime. The SDK has no in-tree
constant calls to it.

| Lean theorem | Statement |
| --- | --- |
| `JsonProtoSpec.Base64.Simd.symbolLane_refines`, `classLane_refines`, `candidateLane_refines` | The lane circuits map sextets to RFC symbols and identify and decode all alphabet bytes. Each byte property was enumerated over 256 candidates. |
| `JsonProtoSpec.Base64.Simd.encodeWord_bytes`, `decodeWord_bytes` | The packed word fields equal the scalar division and remainder equations. |
| `JsonProtoSpec.Base64.encode_block_refines`, `decode_block_refines` | A complete translated block agrees with the RFC model for twelve raw bytes or sixteen encoded bytes. An invalid decode block produces no bytes. |
| `encode_blocks_loop_refines`, `decode_blocks_loop_refines` | The translated loop writes a scalar-equivalent prefix in multiples of four groups and preserves the rest of the buffer. The number of groups remaining decreases at each iteration. |
| `encode_buffer_refines`, `decode_buffer_refines`, `encode_decode_roundtrip` | The entry points have the original result and full-buffer contract, including refusal and tail handling. |

All 15 public base64 theorem statements from the merged code compare
identically. The final JSON spec build passed `--wfail`. The two block
refinements, the two buffer refinements and the round trip depend only on
`propext`, `Classical.choice` and `Quot.sound`. The proofs cover RFC 4648
§§3.3, 3.5 and 5 and the unpadded form in RFC 7515 §2. The SIMD path uses
the same grammar and canonical tail policy.

Fastest Divan samples on Ryzen 9 9900X, in ns, with x86-64-v3 and CPU 23.
These are the original codec, the current implementation with Intel word
shifts in the encoder, and the `base64` crate from the same run.

| Input | Encode original | Encode SIMD | Encode base64 crate | Decode original | Decode SIMD | Decode base64 crate |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 B | 25.87 | 15.86 | 16.48 | 20.07 | 29.73 | 19.62 |
| 70 B | 46.69 | 29.73 | 27.58 | 40.10 | 39.73 | 27.92 |
| 82 B | 43.54 | 24.31 | 25.70 | 38.54 | 29.80 | 34.48 |
| 1,024 B | 359.7 | 139.7 | 214.9 | 485.7 | 350.4 | 260.7 |

The 1,024-byte instruction counts moved from 9,688 to 3,572 on encode
and from 17,851 to 8,419 on decode. Encoding with shuffle and mask alone
took 357.7 ns. The isolated experiments confirmed the encoding gain from
the pair of word shifts and a decoder regression when applying the same
pair there. The decoder uses the width-generic shifts. Its fastest sample
is still above the external codec at 1,024 bytes. The pinned bench-support
exposes `Bench::run` and reports allocation measurements. It predates
`Bench::steady_state`.

## JSON baseline profile

The probe used 100 node slots at both sizes and sampled user-space cycles
on Ryzen 9 9900X at x86-64-v3. It collected 21,970 samples for 70 bytes and
19,728 for 1,024 bytes without lost samples.

| Sampled code | 70 B | 1,024 B |
| --- | ---: | ---: |
| Four loads and moves around parent, parse result and push node copies | 24.3% | 43.1% |
| `scalar_at` | 12.2% | 20.5% |
| Initialization of the 8,000-byte node array | 12.9% | 1.5% |
| Bulk copies in libc | 27.8% | 3.6% |

The probe's slot count matches the large public benchmark. The small
public benchmark uses 16 slots.

## Plain JSON

Merged `b1a78e6d67` at `a20b282345` for the protocol lane's added member,
decimal and string proofs. The merge had no file conflicts. The open
overlap is with the protocol lane's raw parser continuations and value
progress work. This branch preserves the old result and state equations
for callers of those proofs.

The parser reads only the parent fields needed across a child insertion
and writes parsed fields into the reserved slot. It uses a scalar inner
loop for plain string bytes and retains a translated scalar reference.
The owned `[Node; VALUES]` still requires full initialization in safe
Rust. The initial-state theorem names that exact empty array. Removing
the eager array fill requires a representation or caller-buffer change.

Fastest Divan samples on Ryzen at x86-64-v3, in ns. The reference library
columns are from the plain-candidate run.

| Input | SDK baseline | SDK plain | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 199.7 | 129.7 | 215.4 | 159.7 |
| 82 B | 207.5 | 137.4 | 193.4 | 148.4 |
| 1,024 B | 2,423 | 1,401 | 3,621 | 1,785 |

The 1,024-byte median was 2,313 ns for the candidate and 2,187 ns for
`simd-json`. SDK instructions per 1,024-byte decode dropped from 71,598
to 46,497. Baseline and release Rust tests and strict Clippy passed.

`JsonProtoSpec.scan_string_loop_eq_reference` proves exact equality to the
old scanner at every translated state, including its errors and spelling.
`scan_plain_run_loop_prefix` proves the count and interval of a successful
plain run. `JsonProtoSpec.Runtime.child_stages` still states the original
sequence of operations. The slot-write and parent-field proofs discharge
that statement, including aliased synthetic cursors. The full JSON
`lake build --wfail` and selected parser and scanner axiom audits passed.

## Open, in order

1. The Mac gate for `736a8a8e97` exited 2 before compilation. Its reused
   checkout has a stale `protocols/httpsig` directory without a manifest,
   which Cargo picks up through the workspace glob. A retry of
   `88f8b851d5` is queued with the runner's stale-directory fix. The Apple
   M4 hardware tests are assigned to the coordinator.
2. Verify the base64url commit on the Mac and collect the Apple M4 numbers.
3. Add the sixteen-byte string scan and measure it against the plain run.

The existing checksum worktree owns its plain Rust optimization and proofs.
