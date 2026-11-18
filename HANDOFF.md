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
  The exhaustive 32-bit word sweeps passed at x86-64-v3 and native in
  649 and 662 seconds, respectively. Each sweep exercised every word
  position and the encoder's shift counts.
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
These are the original codec, the first SIMD implementation with Intel word
shifts in the encoder, and the `base64` crate from the SIMD run.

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
was above the external codec at 1,024 bytes in that run. The pinned bench-support
exposes `Bench::run` and reports allocation measurements. It predates
`Bench::steady_state`.

The decoder's class check now adds `0x7f` before extracting the mask.
Each class byte is below `0x80`, so its adjusted high bit marks a nonzero
class. In the emitted loop this uses `VPADDB` and `VPMOVMSKB` in place of
the expanded equality check. The Lean proof connects this mask to the
same alphabet decision, retaining the existing theorem statements.
At 1,024 bytes decode instructions fell from 8,419 to 7,655. Using the
x86 shift wrappers throughout decode raised this to 9,100. A 16-byte
store that preserves the four trailing output bytes matched the 7,655
count. The decoder keeps the twelve-byte store and width-generic shifts.
Decode still misses the 137 ns isolated probe target.

Final Ryzen x86-64-v3 run, in ns. Each cell gives the fastest sample and
median. The encoder's 1,024-byte instruction count stayed at 3,572.

| Input | SDK encode | base64 crate encode | SDK decode | base64 crate decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 12.87 / 13.03 | 15.38 / 15.54 | 13.50 / 13.73 | 17.33 / 17.65 |
| 70 B | 16.55 / 16.72 | 24.22 / 24.54 | 23.90 / 24.07 | 27.97 / 28.15 |
| 82 B | 18.27 / 18.43 | 26.26 / 26.57 | 26.74 / 27.05 | 30.16 / 30.65 |
| 1,024 B | 120.6 / 121.8 | 217.6 / 220.1 | 270.3 / 272.8 | 262.8 / 265.3 |

`Base64Examples.lean` proves the empty input and `A-z_4ME` round trip,
and rejects `A`, explicit padding, CRLF and nonzero unused tail bits.
`Base64TranslatedExamples.lean` proves the RFC 7515 appendix C decode
into a caller buffer. These examples passed again with the SIMD codec.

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
for callers of those proofs. A dry-run merge with the later JSON tip
`8368ec14a2` reports textual conflicts in `ParserMembers.lean` and
`ValueProgress.lean`. The former needs the `parse.enter_parts` unfold
in the lane's extended cursor proofs. The latter needs the lane's
value-end dispatch facts carried through `parse.value_parts`.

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

## SIMD JSON string scan

The scan skips complete sixteen-byte blocks of plain ASCII and hands the
first special byte or partial tail to the scalar path. Quotes, backslashes,
controls and non-ASCII bytes are special. If the skip would exceed the
decoded-byte budget, scalar processing resumes from the original position.
This preserves the scanner's error order, spelling and handling of
synthetic cursors. The scanner uses the existing grammar from RFC 8259 §7
and the Unicode restrictions already modeled from RFC 7493 §2.1. No RFC
ambiguity or deviation required a change to either protocol grammar.

| Lean theorem | Statement |
| --- | --- |
| `JsonProtoSpec.StringSimd.special_mask_spec` | Bit `i` is set exactly when byte `i` is special. |
| `JsonProtoSpec.StringSimd.first_special_spec` | Bytes up to the returned position form a plain prefix. The position is the first marked byte in a full block or the start of the partial tail. |
| `JsonProtoSpec.StringSimd.vector_plain_prefix_spec` | The prefix advances position and decoded count by the same number of plain bytes within the remaining budget. |
| `JsonProtoSpec.reference_advance_plain` | The translated reference takes exactly the same continuation after a legal plain run, with its decoded count increased by the run length. |
| `JsonProtoSpec.scan_plain_run_eq_loop`, `scan_string_loop_eq_reference` | The translated paths agree with their scalar references at every state, including errors and spelling. |
| `JsonProtoSpec.scan_string_spec`, `scan_string_iff`, `StringBody.unique`, `StringBody.work` | The existing string grammar, acceptance, uniqueness and work statements continue to hold. |

The final JSON `lake build --wfail` passed all 3,962 jobs. The nine
scanner declarations audited depend only on `propext`, `Classical.choice`
and `Quot.sound`. The Cargo tests compare every byte value at every
SIMD lane with the scalar result and spelling, including truncated strings,
invalid UTF-8 and byte-budget failures. The JSON conformance fixtures and
the hardware and model release tests passed.

Divan results on Ryzen at x86-64-v3, in ns. Each cell gives the fastest
sample and median from the same run.

| Input | SDK SIMD | serde_json | simd-json |
| ---: | ---: | ---: | ---: |
| 70 B | 121.1 / 126.3 | 168.3 / 178.8 | 144.6 / 147.1 |
| 82 B | 140.0 / 157.6 | 177.1 / 187.6 | 148.5 / 151.0 |
| 1,024 B | 1,382 / 1,462 | 2,672 / 2,802 | 1,760 / 1,791 |

SDK instructions for 70, 82 and 1,024 bytes fell from 3,532, 4,163 and
46,497 with the plain optimization to 3,377, 4,058 and 43,290 with the
sixteen-byte scan. The 82-byte fastest sample regressed slightly against
the plain candidate. The follow-up profile collected 4,823 and 4,413
samples without loss at 70 and 1,024 bytes. Punctuation and whitespace
together accounted for 1.22% and 2.18% of samples, respectively. The
optional structural pass was omitted based on that profile.
The final branch rerun measured 1,442 ns median at 1,024 bytes, compared
with 2,923 ns for `serde_json` and 1,800 ns for `simd-json` in the same run.

## Commits

| Commit | Change |
| --- | --- |
| `607c0de94e` | Plain lane operations and Aeneas refinement |
| `736a8a8e97` | Target-specific shuffle and mask |
| `991fb214a6` | JSON protocol merge before base64url work |
| `88f8b851d5` | Intel word shifts for base64url encoding |
| `969ca7b2a7` | Base64url block integration and refinement |
| `a20b282345` | JSON parser, number and string proof merge |
| `b0c1fa9248` | Plain JSON parser and string scanning |
| `448683e758` | SIMD JSON string scan and refinement |
| `b38c401469` | Base64url decode mask optimization |
| Branch tip | Final verification and benchmark record |

## Open, in order

1. The Mac gate for `736a8a8e97` exited 2 before compilation because the
   reused checkout had a stale `protocols/httpsig` directory without a
   manifest. A retry of `88f8b851d5` ended with status 143 and an empty
   log while waiting for a Mac slot. The integrated gates for `448683e758` and
   `b38c401469` returned 75 because the Mac is reserved for a main
   candidate. The branch still needs a gate over both SIMD and JSON
   translations and specs.
2. The coordinator owns the Apple M4 hardware tests and benchmark runs.
   Both Arm instruction ledger rows await an M4 result. The Arm Linux
   cross-build verified compilation and instruction selection only.

## Plain checksum measurements

The checksum lane owns the kernel and its proofs at `52fd3afb8c`. This branch
adds no checksum model or instruction bodies. These Ryzen Divan results
use an isolated snapshot of its committed tip `b6083caf7f`, with the
benchmark pinned to CPU 23. Each cell gives the aligned median in ns.

| Input | Baseline | x86-64-v3 | Native |
| ---: | ---: | ---: | ---: |
| 20 B | 4.54 | 4.52 | 2.99 |
| 40 B | 3.92 | 3.91 | 4.19 |
| 64 B | 3.88 | 3.72 | 3.84 |
| 576 B | 14.52 | 7.40 | 10.17 |
| 1,460 B | 20.80 | 12.63 | 15.69 |
| 9,000 B | 130.0 | 49.19 | 27.35 |
| 65,536 B | 921.3 | 342.7 | 325.4 |

The 64-byte regression from the probe did not reproduce on this commit.
At 64 bytes the AVX2 build bypasses the 128-byte vector loop and uses
its remainder path. Extending the scalar carry chain from 32 to 72 bytes
in the scratch snapshot increased the 64-byte median from 3.72 to 4.15 ns.
The checkout retained its 32-byte threshold. These runs leave the checksum
lane's active source and proof changes to its owner.
