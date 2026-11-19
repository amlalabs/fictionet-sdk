# SIMD layer handoff

Branch `rebuild/simd-layer` starts from SDK main at `eaa84bddbf`.
The crate uses fixed byte arrays and supports sixteen lanes in hardware.
The plain implementations cover all widths admitted by each operation.

## On main (candidate 8s)

`4903d3283d` merges main at `f1fecf0200`. The xtask conflict keeps main's
`charon_command` and sets the model Rust flags inside it. The generated
codec groups and `Cargo.lock` came from main and were regenerated.
`cargo xtask aeneas` regenerated codec, JOSE and the link, UDP, IP and
MPTCP groups that import codec checksum groups. `cargo xtask aeneas --check`
passes. No proof imports a removed codec group.

Candidate 8s left this branch out because the SIMD prefixes and the
optimized parser broke JOSE proofs on main. Two commits port them, and no
existing theorem, definition or inductive changes its statement. A script
compared every declaration in the touched files against main.

| Commit | JOSE proof | What changed |
| --- | --- | --- |
| `7a439ac4be` | `JoseSharedBase64Encode` | `shared_encode` goes through the new `JsonProtoSpec.Base64.encode_start_continues`, then the existing `shared_encode_loop` from group 0. |
| `7a439ac4be` | `JoseSharedBase64Decode` | `shared_decode` and `shared_decode_work` go through the new `decode_start_continues`, then the existing group-loop proofs from group 0. |
| `7a439ac4be` | `JoseJsonWorkLexemes` | `string_rounds` rewrites with `scan_string_loop_eq_reference` and inducts on the scalar reference loop. |
| `7a439ac4be` | `JoseJsonLexemes` | `value_initial` follows from `value_progress` and `value_end_read`. The private `value_case` helper for the old `parse.value` shape is gone. |
| `7a439ac4be` | `JoseJsonWorkValue` | `value_rounds` lifts the new public `value_parts_rounds` through `parse.value`, using `partsNode` for the node built from the parts. |
| `81b5d6cb5c` | `JoseJsonWorkStep` | The private `child_rounds` follows `value_parts`, `push_parts` and the parent snapshot, via the JSON lane's `push_parts_matches` and `predecessor_snapshot`. `ChildRounds` and `step_rounds` are unchanged. |
| `81b5d6cb5c` | `JoseJwkRoundtrip` | The private JWK examples unfold `value_parts` and `enter_parts`. `step_child` derives the parts, slot write and predecessor from its unchanged hypotheses. |

`decode_start_continues` and `encode_start_continues` state that resuming
the scalar group loop where the vector start stopped returns exactly what
the scalar loop returns from group 0. For decode that includes the status,
the first refusal and the bytes written before it. Both follow from the
existing `DecodePrefix` and `EncodePrefix` models, the scalar loop
refinements and `decodeFullGroups_append` or `encodeFullGroups_append`.

Work bounds. `DecodeWork` counts complete-group checks and one tail.
Each completed vector block of sixteen symbols counts as the four group
checks whose writes it reproduces. The trace in `shared_decode_work` is the
scalar run that the vector prefix and the remaining loop return together.
`string_rounds` counts entries of the scalar reference loop. Each plain byte
the vector prefix skips counts as the reference entry that would have read
it. Both bounds stay per quartet or per byte, at `len / 4 + 2` and
`len - position + 1`. The vector probes themselves are bounded separately
by `JsonProtoSpec.StringSimd.first_special_probe_bound`, at one full block
per sixteen available bytes. No statement needed a decision.

Every package passed `lake build --wfail`: SIMD 3,647 and spec 3,667,
codec 4,232 and meaning 4,356, JSON 3,822 and spec 4,140, JOSE spec 3,607
and JOSE 4,514, HTTP signatures 4,035 and spec 35, and AAuth 32 jobs.
The two new JSON theorems and the 15 audited JOSE theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`. Formatting, the SIMD, JSON
and JOSE tests in debug and x86-64-v3 release builds, and Clippy with
`-D warnings` in both builds passed. Logs and the audit are in
`../simd-layer-scratch/port-jose/`.

The Mac gate for `81b5d6cb5c` against `f1fecf0200` passed in 2,132 s on
slot 2 with record `1795070740047474000.json`. It rebuilt codec and its
meaning, JSON and its spec, JOSE and its spec, HTTP signatures and its
spec, AAuth, and the link, UDP, IP and MPTCP packages over the regenerated
checksum groups. The SIMD packages were unchanged since the Mac last built
them. See `../force-all/mac-gate-logs/81b5d6cb5c3a96169364e8d95136b2f31d8d089d.log`.
This answers open item 1: the integrated candidate's downstream
translations are regenerated and gated.

### Benchmarks on main

Ryzen 9 9900X, x86-64-v3, CPU 23, five passes of the in-tree `codec`
benchmark. Other lanes' Lean builds held the load average near 24 on 24
cores. Some passes ran 1.5 to 2 times slower than others, so the fastest
sample is the steadier figure. Medians of the five Divan medians are in
parentheses, in ns.

| Input | SDK encode | `base64` encode | SDK decode | `base64` decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 13.01 (19.69) | 15.60 (22.58) | 10.68 (18.02) | 18.03 (26.63) |
| 70 B | 16.78 (26.57) | 24.61 (25.16) | 13.96 (23.19) | 28.19 (43.02) |
| 82 B | 18.01 (18.44) | 26.10 (26.62) | 16.77 (27.19) | 31.08 (49.80) |
| 1,024 B | 122.4 (141.4) | 218.8 (222.0) | 140.0 (142.4) | 265.3 (275.2) |

| Input | SDK JSON decode | serde_json | simd-json |
| ---: | ---: | ---: | ---: |
| 70 B | 119.9 (124.9) | 173.9 (264.2) | 157.4 (191.1) |
| 82 B | 139.9 (146.3) | 187.0 (298.3) | 151.8 (157.5) |
| 1,024 B | 1,431 (1,472) | 2,841 (4,858) | 1,800 (2,157) |

On the fastest samples, the SDK leads the `base64` crate, serde_json and
simd-json at every measured size. The SDK times match this lane's earlier
quiet runs: 122 ns encode and 140 ns decode at 1,024 bytes, against 120.6
and 136.2. The 70-byte encode is the one exception. In passes 1 to 3 the
SDK median led within the pass (17.10 ns against 24.77). In passes 4 and 5
it trailed (26.72 against 25.47, and 26.57 against 25.16) while the
`base64` crate stayed at its fast time. The lane's quiet runs measured
16.72 ns for this case. The bimodal SDK time at 70 bytes under load is
not yet explained and needs a run on an idle machine with instruction
counts. serde_json and simd-json build allocated
trees, while the SDK fills a fixed caller index. A rerun on an idle machine
would tighten the medians. Raw runs are in `../simd-layer-scratch/port-jose/bench/`.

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
  model and Arm cross-target Clippy passed. The coordinator ran the
  Apple M2 Max differential tests on baseline Arm with Rust 1.99.0.
  All four ordinary tests passed and the exhaustive x86 shift sweep
  was skipped. Arm uses hardware shuffle and mask and plain word shifts.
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

All 23 public base64 theorem statements from the merged code, including
the wire spec, compare identically. The final JSON spec build passed
`--wfail`. The two block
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
This version missed the 137 ns isolated probe target.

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

### Paired decoder packing

The decoder now packs two sextets at a time into each halfword and then
joins the two halfwords into the original packed word. The updated
`JsonProtoSpec.Base64.Simd.decodePacked_word` proves that both circuits
produce the same result for every 32-bit word, including words with
non-sextet bytes. The translated block, buffer and round-trip theorems
retain their statements. The decoder still rejects an invalid block before
writing and defers error handling within that block to the scalar loop.
The new code uses the existing `PSLLD` and `PSRLD` bodies at counts 6 and
12 for left shifts and 8 and 16 for right shifts. Arm uses the plain word
shifts. The trust ledger has the same instruction bodies. Differential
tests compared every 32-bit input in each of the four word slots at each
new count and passed on Ryzen x86-64-v3 in 704 seconds and on native in
717 seconds.

Ryzen x86-64-v3, CPU 23, median of ten interleaved Divan medians in ns.
The `base64` crate column is from the paired decoder executable.

| Input | Previous SDK decode | Paired SDK decode | base64 crate decode |
| ---: | ---: | ---: | ---: |
| 32 B | 13.77 | 11.26 | 18.04 |
| 70 B | 24.07 | 19.53 | 28.44 |
| 82 B | 27.27 | 21.79 | 30.87 |
| 1,024 B | 272.8 | 217.6 | 265.3 |

At 1,024 bytes the instruction count dropped from 7,655 to 5,445. The
vector path contains the four 32-bit shifts, with additional packing and
lane extraction instructions around the 12-byte store. It remains above
the isolated probe's 137 ns decode time. The encoder still uses 3,572
instructions and measured 121.9 ns median at 1,024 bytes in the full
base64 benchmark. Raw timings and checks are in
`../simd-layer-scratch/decode-perf/`.

A 12-byte slice copy directly from the 16-byte gather result raised the
1,024-byte decode instruction count to 5,956 in the same source bundle
and release configuration. The paired decoder stays at 5,445. The
comparison logs are in `../simd-layer-scratch/prefix-store-probe/`.

The follow-up store probes used the same Rust 1.95.0 source bundle on
Ryzen at x86-64-v3. A 16-byte store preserving the last four bytes took
7,144 instructions at 1,024 bytes. Two exact stores of eight and four
bytes took 5,446. Advancing fixed-size slice chunks took 5,104 and
210.1 ns in a single Divan run, compared with 5,445 and 215.1 ns for the
existing paired path. The chunk probe uses `split_first_chunk` and
`split_first_chunk_mut`, whose translation was outside the experiment.
Expressing AND and OR over two `u64` halves took 12,764 instructions.
A range-based alphabet classifier took 6,039.
The paired path remains in the SDK and the MacBook bundle. Logs are in
`../simd-layer-scratch/store-layout/`.

The JSON, SIMD and codec meaning `lake build --wfail` runs passed. The
word, block and buffer refinements and round trip depend on `propext`,
`Classical.choice` and `Quot.sound`. The translation check, release
model tests, baseline and hardware tests, strict Clippy, formatting and
rustdoc passed. This packing change exposed no new wire-spec ambiguity.
The canonical decoder's rejection of nonzero unused bits is the option
allowed by RFC 4648 §3.5.

### x86 bitwise OR for decoder packing

The two ORs in the paired decoder use the sixteen-lane entry point.
The x86 body uses Intel's POR semantics via `_mm_or_si128`. The Aeneas
translation and baseline Arm use the same plain byte-loop definition as
before. [The trust ledger](simd/TRUSTED.md) records the new substitution.
The Ryzen v3 and native tests covered all 65,536 pairs in each lane and
one million random whole-vector pairs.

| Lean theorem | Statement |
| --- | --- |
| `SimdSpec.or_16_spec` | The translated operation returns the bitwise OR in every corresponding lane. |
| `SimdSpec.Published.por_or` | Taking the byte lanes of the documented 128-bit POR result agrees with computing the OR in each lane. |

The existing block, buffer and round-trip theorem statements are
unchanged. Those three theorems and the new SIMD theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`. This change has no wire
or RFC effect. The SIMD, JSON and codec meaning `lake build --wfail` runs
passed 3,667, 4,098 and 4,334 jobs. The forced Aeneas check, baseline and
release Rust checks, model tests, strict SIMD and JSON Clippy, formatting
and rustdoc passed.

Ryzen 9 9900X, x86-64-v3, CPU 23, Rust 1.95.0. Values are medians of
ten interleaved Divan medians in ns. The external codec column comes
from the same executable as the new path.

| Raw bytes | Previous SDK decode | SDK decode with POR | `base64` crate decode |
| ---: | ---: | ---: | ---: |
| 32 | 10.57 | 10.76 | 16.79 |
| 70 | 19.38 | 17.10 | 27.51 |
| 82 | 21.57 | 19.37 | 29.39 |
| 1,024 | 222.6 | 189.5 | 260.3 |

Instructions per 1,024-byte decode fell from 5,446 to 5,106. The
generated packing sequence uses `VPOR` twice and still needs
byte shuffles and extraction for the twelve-byte store. The wide
AND body and masks before shifts increased instruction counts.
The integrated decoder remains above the 137 ns isolated target.
Raw runs, disassembly and proof logs are in
`../simd-layer-scratch/lane-op-codegen/`.

### Uniform mask for validated digits

At `19eb92d5dd`, the decoder uses the same six-bit mask for both
trailing sextets in each word. The class check guarantees each sextet
fits in six bits before packing begins.
`JsonProtoSpec.Base64.Simd.decodeTrail_masks_eq` proves the two masks
give equal results whenever all sixteen sextets fit. The translated
`decode_block_reduces` derives that precondition from the class check.
The packing reference and `decodePacked_word` still cover arbitrary
32-bit inputs. All twenty existing public theorem declarations in the
affected modules have identical statements. The new theorem, the block
reduction and refinement, the buffer refinement, and the round trip
depend only on `propext`, `Classical.choice` and `Quot.sound`.
The wire grammar, refusal order and SIMD trust ledger are unchanged.

Ryzen 9 9900X, CPU 23, Rust 1.95.0, x86-64-v3. Values are medians of ten
interleaved Divan medians, in ns. The external codec column is from the
same executable as the uniform-mask path.

| Raw bytes | Previous SDK decode | Uniform-mask SDK decode | `base64` crate decode |
| ---: | ---: | ---: | ---: |
| 32 | 10.45 | 10.23 | 16.95 |
| 70 | 16.84 | 14.29 | 27.51 |
| 82 | 19.41 | 17.18 | 29.44 |
| 1,024 | 177.6 | 138.8 | 262.8 |

At 1,024 bytes the fastest sample was 136.2 ns, against the isolated
probe's 137.0 ns target. Retired instructions fell from 5,106 to 4,511.
The trailing mask now stays in vector registers without the byte
extraction, insertion and blend sequence that the original mask induced.
The existing differential test exercises every byte in every decode
lane, and the RFC examples and canonical-tail refusals passed again.
Logs and disassembly are in `../simd-layer-scratch/continuation-perf/`.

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
decimal and string proofs. The merge had no file conflicts.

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
| `JsonProtoSpec.StringSimd.first_special_spec` | Bytes up to the returned position form a plain prefix, and any advance stays inside the input. |
| `JsonProtoSpec.StringSimd.first_special_exact` | The translated scan returns that plain prefix and stops at its first marked byte in a full block or at the boundary before a partial tail. |
| `JsonProtoSpec.StringSimd.first_special_probe_bound` | The scan checks at most one full block per sixteen available bytes. A short tail needs one additional load attempt and no mask. |
| `JsonProtoSpec.StringSimd.vector_plain_prefix_spec` | The prefix advances position and decoded count by the same number of plain bytes within the remaining budget. |
| `JsonProtoSpec.reference_advance_plain` | The translated reference takes exactly the same continuation after a legal plain run, with its decoded count increased by the run length. |
| `JsonProtoSpec.scan_plain_run_eq_loop`, `scan_string_loop_eq_reference` | The translated paths agree with their scalar references at every state, including errors and spelling. |
| `JsonProtoSpec.scan_string_spec`, `scan_string_iff`, `StringBody.unique`, `StringBody.work` | The existing string grammar, acceptance, uniqueness and work statements continue to hold. |

The final JSON `lake build --wfail` passed all 3,962 jobs. The nine
scanner declarations audited depend only on `propext`, `Classical.choice`
and `Quot.sound`. All 183 public theorem statements outside base64 compare
identically to the JSON proof merge before the parser and scanner changes.
The Cargo tests compare every byte value at every
SIMD lane with the scalar result and spelling, including truncated strings,
invalid UTF-8 and byte-budget failures. The JSON conformance fixtures and
the hardware and model release tests passed.

The exact stop proof carries the number of skipped full blocks through the
translated loop. The existing step theorem is its plain-prefix corollary.
The full JSON build passed all 4,096 jobs after the proof change. Both
theorems use only `propext`, `Classical.choice` and `Quot.sound`.
The full-block probe bound passed the combined 4,140-job JSON build and
uses the same foundations. It derives its count from the exact stopping
condition of each translated scan.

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

## JSON proof integration

Merged JSON lane tip `6d2d2136bf` at `dbebfe73ce`. The conflicts in
`ParserMembers.lean` and `ValueProgress.lean` involved the cursor and
value proofs. The merge recovers the selected reader and the source bounds
from the same translated `parse.value_parts` result. The totality,
refusal and wire proofs now follow `parse.enter_parts`, `parse.value_parts`
and the translated slot writes.

| Lean theorem in `JsonProtoSpec.Runtime` | Statement |
| --- | --- |
| `value_end_read`, `value_progress` | An accepted node carries the selected reader's end and its nonempty in-bounds source span. |
| `value_parts_total`, `child_total`, `decode_total` | Field reads, child insertion under its invariants, and the public decoder return typed results. |
| `document_refusal_name_work_bound` | A Rust refusal has a trace with member-name work bounded by capacity and the configured limits. |
| `canonical_decode_wire_grammar`, `general_decode_wire_grammar` | A successful public decode provides the independent grammar for its input bytes in the selected mode. |
| `indexed_root_fits` | The indexed root satisfies the recursive depth, string, member and node bounds. |

The merge preserves the incoming theorem statements. The JSON lane's
revised invariants change the existing signatures of `IndexMembers.after_frame`,
`IndexMembers.after_link`, `IndexMembers.after_push`, `SameContainer.refl`,
`ObjectMembers.after_link`, `ParserSteps.members` and `step_members`.
The SIMD, base64url and string-scan statements from the prior SIMD tip
compare identically. The merge changes no Rust or generated translation.
The JSON `lake build --wfail` passed 4,086 jobs, including the translated
empty-array round trip, unmatched opener refusal and scalar wire examples.
The SIMD and codec meaning builds passed 3,665 and 4,332 jobs.
Formatting, strict SIMD and JSON Clippy, baseline and x86-64-v3
differential tests, rustdoc and the translation check passed.
The axiom audit covered the base64 round trip, string scanner equality,
and the value-end, child totality, decoder totality, refusal work, wire
and index bounds theorems. Each depends on `propext`, `Classical.choice`
and `Quot.sound`. The build and audit logs are in `../simd-layer-scratch/`.

Merged JSON lane tip `cf729801b7` at `37647db2e1`. The container
agreement proofs merged cleanly against the optimized parser and scanner.
This was a Lean and documentation merge. The pinned Lean 4.36.0-rc2
package build passed all 4,096 jobs. The following
theorems use `propext`, `Classical.choice` and `Quot.sound` only.

| Lean theorem in `JsonProtoSpec.Runtime` | Statement |
| --- | --- |
| `canonical_decode_index_agreement` | A successful canonical decode yields the independent wire grammar value in its returned index. |
| `general_decode_index_agreement` | A successful general decode yields the independent wire grammar value up to recursive object-member permutations. |
| `canonical_decode_accepts`, `general_decode_accepts` | A successful decoder run satisfies the independent bounded grammar and its index describes the accepted value. |
| `canonical_acceptance_unambiguous` | Every independent acceptance of canonical bytes and every valid reading of the returned index agree exactly. |

The translated `[]` example establishes canonical bounded acceptance and
the empty-array meaning of the returned index. The matching encoder
emits the original two bytes. The unmatched `[` example is rejected.
The merge proves decoder soundness against the existing independent
grammar. General completeness and a nested canonical round trip
remain open in the JSON lane.

Formatting, strict SIMD and JSON Clippy, the baseline tests for all three
crates, the SIMD and JSON release and model tests, the forced translation
check and rustdoc passed again. The SIMD and codec meaning Lean packages
passed 3,665 and 4,332 jobs. See the `container-*` logs and
`lean-json-container-pinned.log` in `../simd-layer-scratch/`.

The merge of JSON lane tip `e4e014518d` ports readiness and refusal
proofs to the optimized parser's translated field reads and slot writes.
The scalar scanner trace now follows `scan_string_loop_eq_reference`.
It counts scalar reference visits, including the terminal probe on
refusal. The hardware scan reads full blocks and can look beyond the
decoded-byte budget before handing control to the scalar path. The
trace's decoded-byte budget is a bound on those reference visits.

| Lean theorem in `JsonProtoSpec.Runtime` | Statement |
| --- | --- |
| `canonical_decode_iff` | The bounded canonical grammar accepts the bytes with a given value exactly when the translated decoder succeeds and assigns that value to the root. |
| `general_decode_iff` | Some value satisfies the bounded general grammar exactly when the translated general decoder succeeds. |
| `encode_decode_roundtrip` | A canonical decoded document emits the canonical rendering into a sufficiently large caller buffer, preserves the suffix and decodes back to the same indexed value. |
| `document_string_work`, `document_refusal_string_work` | Accepted and refused document traces bound the string scanner's scalar reference visits. |
| `document_number_work`, `document_refusal_number_work` | Accepted and refused document traces bound the number scanner's loop visits and byte reads. |

The nested `{"a":[null]}` example decodes at three nodes, depth two and
exact byte and member limits. It encodes into a 13-byte buffer, preserves
the thirteenth byte and decodes to the same value. No public theorem
statement or RFC grammar changed in the integration. The JSON spec
passed all 4,140 jobs with `lake build --wfail`. The eight declarations
in `../simd-layer-scratch/lean-json-complete-axioms.log` use only
`propext`, `Classical.choice` and `Quot.sound`. Format, baseline Rust
tests, strict SIMD and JSON Clippy, rustdoc and the Aeneas translation
check passed. The gate's required theorems include the new JSON
acceptance and round trip, exact SIMD scan stop, shared-layer checksum
refinement and work partition, and bitwise OR refinement.
The x86-64-v3 hardware and model release tests passed again. Strict
codec Clippy with `--no-deps` reports 17 pre-existing diagnostics in
the older codec modules. The log is
`../simd-layer-scratch/complete-integration-codec-clippy.log`.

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
| `8f22c64315` | SIMD, base64url and JSON verification and benchmarks |
| `a94c7c9582` | Shared-layer Internet checksum and refinement |
| `f2f19a59d4` | Shared-layer checksum measurements and checks |
| `3dc198cabb` | M2 checksum results and the first Rust 1.95 bundle |
| `331c66c274` | Paired base64url packing and proof of word equality |
| `3828857455` | Paired decoder measurements and the updated MacBook bundle |
| `dbebfe73ce` | JSON wire and bounds proof integration |
| `37647db2e1` | JSON container wire agreement and bounded acceptance |
| `9f5f883039` | Exact stop condition for the translated SIMD scan |
| `af8607628a` | Bitwise OR for x86 base64url decoder packing |
| `b61e4d562f` | JSON grammar equivalence, recursive round trip and scanner accounting on the optimized parser |
| `0681bb2828` | Bound the translated scanner's full-block probes by the available input |
| `820efc4be3` | Document which string work measures count scalar visits and full-block probes |
| `8cecc8941f` | Record verification checks and the combined Mac gate failure |
| `19eb92d5dd` | Use a uniform six-bit trailing mask for validated base64url digits |
| `989dee2642` | Record the final packing measurements and refresh the Rust 1.95.0 bundle |

## Plain checksum measurements

The checksum lane owns the default kernel and its proofs at `52fd3afb8c`.
The parallel path reuses the existing shuffle model. These Ryzen Divan
results use an isolated snapshot of the default kernel at `b6083caf7f`,
with the benchmark pinned to CPU 23. Each cell gives the aligned median
in ns.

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

## Shared-layer checksum

Commit `a94c7c9582` adds `fictionet_codec::checksum::internet_simd`.
Its kernel is in `codec/src/checksum/vector.rs` and its refinement is in
`CodecMeaning/ChecksumSimd.lean`. The parent module re-exports the new
entry point. The default and incremental checksum functions are owned by
the checksum lane. Its per-architecture build at `165e46bfdd` has the same
benchmark sources and kernel as `b6ce787ca8` after the lane consolidated
its commits.

The SIMD checksum shuffles each 16-byte vector to put its 16-bit words
in little-endian registers and accumulates their values along four
independent 32-bit chains. Each full batch contains 65,536 bytes. The
largest batch sum is 2,147,450,880. It folds once per batch and uses the
existing checksum state for the last 0–15 bytes. Storage is fixed
and the kernel allocates no memory. The only hardware substitution is
the existing shuffle in [the trust ledger](simd/TRUSTED.md).

| Lean theorem in `CodecMeaning.ChecksumSimd` | Statement |
| --- | --- |
| `internet_simd_spec` | The translated entry point returns `Wire.internetChecksum bytes.val` for every machine slice. |
| `batch_spec` | A batch of at most 65,536 bytes returns the exact 16-bit word sum of its complete vectors and a suffix shorter than 16 bytes. |
| `chunk_work` | The number of complete chunks times the chunk width, plus the shorter remainder length, equals the input length. |
| `work_partition` | Across all batches, the kernel has one iteration per complete 16-byte vector, one fold per full batch, and at most fifteen scalar tail bytes. |

The vector path implements the pairing and odd-byte padding in
[RFC 1071 §1](https://www.rfc-editor.org/rfc/rfc1071.html#section-1)
and the parallel summation and deferred carries in
[§2](https://www.rfc-editor.org/rfc/rfc1071.html#section-2). There were
no ambiguities that required a change to the reference. The first
[RFC 1071 §3 example](https://www.rfc-editor.org/rfc/rfc1071.html#section-3)
returns `0x220d`. The Rust example repeats it into a full vector and
gets `0x441a`. The Lean example appends an odd byte of value 1 and proves
that the translated entry point returns `0x431a`. Rust compares the
vector entry point with the bytewise state across vector and batch
boundaries, including empty, all-zero and all-ones inputs, odd starts and
messages spanning two full batches.

The codec meaning, JSON spec and SIMD spec builds passed `lake build --wfail`
with 4,332, 3,962 and 3,665 jobs respectively. The four checksum theorems depend only
on `propext`, `Classical.choice` and `Quot.sound`. The software proof uses
the translated plain shuffle. The trust ledger describes how the published
instruction semantics and hardware tests support the substitution.
`cargo xtask aeneas --check codec simd proto-json`, Cargo tests, fmt,
rustdoc and an Arm cross-target test build passed. Strict Clippy passed
on the combined checksum-lane benchmark snapshot. Strict Clippy on this
branch reports existing lints in the older core and codec sources.
The in-tree Divan benchmark uses `Bench::run` on the pinned branch.
The checksum lane snapshot also has `Bench::steady_state`.

### Checksum comparison

Ryzen 9 9900X on CPU 23. Both paths ran in the same `against` executable
using the checksum lane's fixture and publication method. Each cell gives
the median of 10 Divan medians, with the least and greatest in parentheses,
all in ns. Each timed result was checked against the RFC reference.
The snapshot is in `../simd-layer-checksum-bench` and the raw runs are
in its `results-v3-final` and `results-native` directories.

| Bytes | Start | Plain x86-64-v3 | Shared layer x86-64-v3 | Plain native | Shared layer native |
| ---: | --- | ---: | ---: | ---: | ---: |
| 20 | aligned | 2.88 (2.81–3.07) | 3.47 (3.45–5.75) | 4.01 (2.88–19.80) | 3.52 (3.44–20.80) |
| 40 | aligned | 3.92 (3.84–4.07) | 3.52 (3.46–3.80) | 5.03 (4.03–19.80) | 3.90 (3.85–7.26) |
| 64 | aligned | 3.51 (3.48–5.73) | 3.84 (3.80–7.48) | 3.66 (3.59–7.13) | 4.07 (4.00–29.80) |
| 576 | aligned | 7.13 (7.08–29.73) | 27.83 (27.59–33.93) | 6.63 (6.54–29.80) | 24.54 (24.31–49.73) |
| 1,460 | aligned | 11.93 (11.86–12.40) | 78.74 (77.49–99.37) | 10.38 (10.10–29.73) | 68.05 (67.36–94.73) |
| 9,000 | aligned | 48.65 (48.64–49.27) | 635.8 (625.8–656.3) | 27.19 (26.65–49.73) | 535.8 (530.8–550.8) |
| 65,536 | aligned | 340.5 (340.4–350.5) | 4658 (4608–4929) | 296.6 (240.2–327.8) | 3892 (3866–11270) |
| 20 | odd | 2.90 (2.88–4.87) | 3.46 (3.40–3.70) | 2.91 (2.81–5.25) | 3.53 (3.50–6.99) |
| 40 | odd | 3.97 (3.84–6.82) | 3.53 (3.40–3.84) | 4.13 (3.96–19.73) | 3.90 (3.81–19.80) |
| 64 | odd | 3.65 (3.54–3.88) | 3.84 (3.77–8.57) | 3.76 (3.61–29.73) | 4.07 (4.04–8.35) |
| 576 | odd | 7.34 (7.28–11.62) | 27.80 (27.66–35.80) | 9.47 (6.89–29.80) | 24.50 (24.38–49.80) |
| 1,460 | odd | 12.95 (12.64–20.72) | 78.74 (77.49–81.24) | 12.09 (11.70–18.68) | 68.97 (67.36–109.8) |
| 9,000 | odd | 49.12 (48.64–79.73) | 630.8 (626.3–660.8) | 35.34 (34.48–59.80) | 535.8 (530.7–550.8) |
| 65,536 | odd | 356.8 (355.3–485.7) | 4648 (4608–4789) | 281.6 (255.3–339.0) | 3922 (3877–12140) |

At x86-64-v3, the shared-layer median leads at 40 bytes. The plain median
leads at every other measured size at both alignments. With native flags,
the shared-layer median leads at 20 bytes aligned and 40 bytes at both
alignments, with overlap across the ten runs. At 576 bytes and above the
plain median leads across both builds.
The shared-layer loop uses two byte shuffles, masks and shifts per
16-byte vector on x86-64-v3. The plain path uses wider loads and defers
byte swapping to the final fold.

The coordinator ran the source bundle `../simd-layer-checksum-bench.tar.gz`
on the M2 Max at baseline Arm with Rust 1.99.0. Both checksum differential
tests passed. These are the medians of 10 Divan medians, in ns. The raw
logs and per-case ranges are in `../simd-layer-scratch/mbp-results/`.

| Bytes | Plain aligned | Shared layer aligned | Plain odd | Shared layer odd |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 2.37 | 4.79 | 2.37 | 4.79 |
| 40 | 3.25 | 7.02 | 3.23 | 7.00 |
| 64 | 3.53 | 11.43 | 3.53 | 11.46 |
| 576 | 8.09 | 62.52 | 8.13 | 62.20 |
| 1,460 | 16.96 | 153.95 | 32.59 | 153.30 |
| 9,000 | 90.20 | 952.80 | 90.20 | 942.30 |
| 65,536 | 609.00 | 6,833.00 | 614.30 | 6,833.00 |

The plain checksum wins every Arm case and remains the default. The
shared-layer path is 2.0× slower at 20 bytes and 11.2× slower at 64 KiB
with aligned input.

## MBP bundle

`../simd-layer-mbp-rust-1.95-final.tar.gz` is the source-only workspace
for the coordinator's M2 Max run. Extract it and run `bash run.sh` from
the extracted `simd-layer-mbp-rust-1.95-final` directory. The command
selects Rust 1.95.0, tests the instruction bodies and JSON codec, and
records the base64url and JSON comparisons in `results/`. The same
fixtures run on the SIMD branch at `19eb92d5dd` and the SDK baseline
`991fb214a6`. The dependencies provide the `base64`, `serde_json` and
`simd-json` comparison cases.
Both runs use the checksum lane's benchmark support and check the SDK
JSON and base64url benchmarks with `Bench::steady_state()`.
`bash run.sh --checksum` also runs the checksum differential tests and
repeats the prior publication comparison ten times.
The archive SHA-256 is
`a2dc092a64e43dffd5634404ea85d03fae259f47f61c0987906b7cd8b6df530c`.
The archive includes source, the locked manifest and the benchmark
runner. On Arm the OR and word shifts use the plain definitions. Earlier
decoder revisions remain available in
`../simd-layer-mbp-rust-1.95-por.tar.gz` and
`../simd-layer-mbp-rust-1.95-paired.tar.gz`.

The extracted archive passed `bash run.sh --checksum` in a fresh Cargo
target at x86-64-v3 with Rust 1.95.0. The locked workspace also passed
`cargo check --workspace --all-targets --target aarch64-apple-darwin`.
At 1,024 bytes, the x86 bundle run measured median JSON decode times of
1,322 ns for the SDK, 2,424 ns for the earlier SDK, 2,753 ns for
`serde_json` and 1,761 ns for `simd-json`. Base64url encode measured
120.6 ns for the SDK and 217.6 ns for the `base64` crate. The interleaved
base64url decode measurements are above. See
`../simd-layer-scratch/continuation-perf/bundle-fresh-linux.log` and
`../simd-layer-scratch/continuation-perf/bundle-fresh-arm.log`.

## Open, in order

1. Gate the integrated candidate after regenerating the affected
   translations. The Mac slot 2 gate for `b61e4d562f` exited 1. It built
   both SIMD and JSON translations and spec packages. The codec
   translation check passed, but the combined Lean build followed two
   removed checksum group imports. The verification log identifies the
   checkout as `/Users/souvik/fictionet-build2/workspace/sdk` at
   `b61e4d562f` and gives record `1795048359841267000.json`.
   See `../force-all/mac-gate-logs/b61e4d562f7d1e5f278e7b09f715eda3a4a55861.log`.

   A forced local Aeneas check at `820efc4be3` confirmed that the SIMD,
   JSON and codec translations match. It reproduced drift in link's
   `ndp_checksum.lean` and UDP's `add_word.lean`. UDP's `add_word.lean`
   and `checksum.lean` still import the removed codec groups for
   `Bytewise.byte` and `Bytewise.run_loop0`. Regenerate `codec`,
   `proto-link` and `engine-udp` together against the final Rust sources.
   The downstream files belong to their respective lanes.
   See `../simd-layer-scratch/continuation-translation.log`.

   The `9f5f883039` gate failed on the same generated imports. The
   checksum lane's `e7a19779b8` gate passed on its own branch with
   record `1795048138215987000.json`.
2. The launchers for `af8607628a` and `19eb92d5dd` exited without a
   terminal status or verification record in their logs. The first
   started its Mac invocation and the second waited for the slot.
   The Mac wrapper passes `--since`, which adds affected targets to
   the explicitly requested JSON package. The next meaningful gate
   is the integrated candidate after downstream regeneration.
3. The Rust 1.95.0 bundle for base64url and JSON is ready for the
   coordinator. The Arm checksum and instruction runs above used Rust
   1.99.0. The new Apple measurements are pending.
4. Candidates 8q, 8r and 8s skipped the SIMD merge. This branch now
   contains main at `f1fecf0200` with the JOSE proofs ported; see "On main
   (candidate 8s)" above.

### Candidate integration

An isolated checkout at `../simd-layer-scratch/candidate-integration`
contains the staged merge of candidate 8r (`5a98eb194c`) and
`989dee2642`, plus the benchmark fixes below. Git merged the Rust
checksum source cleanly. The merge
keeps the candidate's `charon_command` helper and sets the model Rust
flags there. It keeps the candidate's removal of the retired JSON handoff.
Cargo rebuilt the lockfile against the merged manifests. Forced Aeneas
regeneration and `--check` passed for `simd`, `codec` and `proto-json`.

The shared checksum theorem and translated RFC example passed against
8r's plain checksum in a 4,291-job `lake build --wfail`. All four shared
checksum theorems use only `propext`, `Classical.choice` and `Quot.sound`.
Rust tests passed for SIMD, JSON, codec, JOSE and HTTP signatures. The
x86-64-v3 release benchmark tests passed after using explicit `Bencher`
lifetimes for `whole_simd` and enabling `Bench::steady_state()` in the
integrated JSON, base64url and SIMD checksum benchmarks. Formatting,
strict `--no-deps` Clippy for the three crates and xtask, and the xtask
model flags test passed. Clippy with dependencies reports eight existing
diagnostics in `core/src/deque.rs`. The scratch index tree is
`fcd2765d45841e96253b689c1419b9137bb17a4e`.

On the integrated sources, `cargo xtask aeneas --force --check proto-link
engine-udp` still reports drift in link's `ndp_checksum.lean` and UDP's
`add_word.lean`. UDP's `checksum.lean` also imports the old byte group.
The translated byte definition now lives in `checksum_Internet.lean`.
The same check reports drift in JOSE's `FictionetProtoJose.lean` against
the merged JSON dependency. The HTTP signatures translation matches.
The link, UDP and JOSE owners need to regenerate their translations
against the same merged sources before the candidate gate. Logs are in
`../simd-layer-scratch/candidate-integration-*.log`.

## Latest local checks

At `19eb92d5dd`, the private-library `lake build --wfail` runs passed
3,667 SIMD, 4,140 JSON and 4,334 codec meaning jobs. The forced Aeneas
check passed for `codec`, `simd` and `proto-json`. SIMD and JSON passed
formatting, all-feature baseline and x86-64-v3 release tests, release
model tests, strict baseline and x86-64-v3 Clippy, and rustdoc with
warnings denied. See `../simd-layer-scratch/continuation-perf/`.
The codec's strict Clippy run has 17 existing diagnostics in unrelated
modules. The in-tree benchmarks still use the pinned `Bench::run` API.
The Rust 1.95.0 bundle uses `Bench::steady_state()` from the checksum
lane's bench-support revision.

After the explicit benchmark lifetimes were added, the lane's checksum
benchmark passed its x86-64-v3 release test and formatting check. A fresh
forced Aeneas check matched the SIMD, codec and JSON translations. See
`../simd-layer-scratch/continuation-bench-check.log`.
