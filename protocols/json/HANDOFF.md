# JSON codec handoff

## Implemented

- `fictionet-proto-json` provides `decode`, `decode_canonical` and
  `Document::encode`. It borrows the caller's bytes and uses a fixed array of
  owned spans and links. The parser and encoder walk nested values without
  recursive Rust calls or per-value allocation. Object traversal follows
  decoded Unicode scalar name order. Both decoders refuse duplicate names.
  The string scanner carries the named `Spelling` enum through its loop and
  returns the accumulated case at the closing quote.
- The base64url encoder and strict unpadded decoder use caller-owned output
  buffers. A full group reads four reverse-alphabet entries and checks them
  together before writing any output for that group. The decoder also checks
  final group size and unused tail bits.
- [SPEC.md](SPEC.md) maps the RFC requirements to the profile. The Lean package
  contains the RFC 8259 grammar and mandatory RFC 7493 rules, the bounded
  canonical interface, a shared structural recognizer, a canonical serializer,
  examples, and proofs over translated operations.
  Charon and Aeneas generated the full crate without opaque declarations.
- Rust verification passed nine crate tests, strict Clippy, rustfmt, Cargo doc
  and a forced Aeneas regeneration check. A differential check ran 4,000
  round trips across 2,000 deterministic JSON values. It compared exact
  decimal meaning and verified that different permitted object orders and
  string spellings produce identical canonical bytes.
- The first commit built with Lean 4.36.0-rc2 and Aeneas
  `0d21a9ec7bbbb110110cacc14464a47fd71c8705`. The continuation uses the pinned
  Aeneas checkout at `6a57732d7c974a91de600b952cc8747c474fccc0` and the lane's
  private Lean library. The old local Lake manifests still named the shared
  Aeneas checkout after sourcing the new environment. Both worktree manifests
  were corrected to name the private library.
- The pinned `lake build --wfail` passed for both the specification and full
  translation. Cargo test, strict Clippy, formatting and Cargo doc also
  passed, as did pinned Aeneas regeneration and the translation check.
- `cargo xtask verify protocols/json/verification/spec` passed. Record
  `proto-json-target/verify-runs/1795021096254938661.json` names this worktree
  and its private Aeneas library for the previous handoff. It reports zero
  translation axioms.
- The continuation passed `cargo test --all-features --all-targets`, strict
  Clippy, `cargo fmt --check`, Cargo doc, Aeneas regeneration and the forced
  translation check. The private `lake build --wfail` runs passed for both
  the full translation and specification.
- The continuation gate record is
  `proto-json-target/verify-runs/1795025251124427395.json`. It names this
  worktree, verified code commit `2b4d453be0`, and the private Aeneas Lean
  library. It reports zero translation axioms and zero theorem axioms.
- This continuation passed all nine Rust tests, all benchmark smoke cases,
  strict Clippy, rustfmt, Cargo doc, pinned Aeneas generation and the forced
  translation check. The specification and translated crate both passed
  `lake build --wfail` with the private Aeneas library. The translated
  crate reported a package-directory manifest warning and completed.
- The latest gate record,
  `proto-json-target/verify-runs/1795028092997000509.json`, names this worktree,
  proof commit `0b027dfc3e` and the private Aeneas library. It reports zero
  translation axioms and zero theorem axioms.

## Theorems

| Theorem | Statement |
| --- | --- |
| `reads_unique`, `document_unique`, `accepts_unique`, `canonical_unique` | A grammar production has a unique result and suffix. A complete token sequence and a bounded accepted byte sequence each have one semantic value under the specified grammar. |
| `ordered_names_distinct`, `canonical_object_names_distinct`, `canonical_object_names_ordered` | Strict scalar ordering implies distinct names. Every canonically accepted root object has distinct decoded names in that order. `Fits` requires the object rule recursively. |
| `ordered_names_unique`, `equivalent_canonical_object_order` | Strictly sorted permutations have identical name order, including the names of two semantically equivalent canonical objects. |
| `Rfc.ijson_is_json`, `Rfc.ijson_names_distinct`, `generalNumber_refines_rfc` | An RFC 7493 text is an RFC 8259 text. Every RFC 7493 object has distinct names after unescaping. An accepted general-interface number has the same decimal meaning under the RFC grammar. |
| `accepts_refines_ijson`, `document_refines_ijson`, `generalTokens_refines_rfc`, `canonicalTokens_refines_rfc`, `canonicalNumber_refines_rfc` | In either mode, a bounded accepted document satisfies mandatory I-JSON rules on the same bytes. The bridge preserves exact decimals, decoded strings and member names, and source order. |
| `within_array_bound`, `within_object_bounds` | Every container child charges a node. A root container's children leave room for the root, and object membership respects its configured cap. |
| `Runtime.decode_node_bound`, `Runtime.document_node_bound`, `Runtime.step_node_progress` | A successful translated decode in either mode occupies between one slot and the configured node capacity. A successful step keeps the node count or adds one within capacity. |
| `Runtime.child_prefix_at_member_limit`, `Runtime.container_at_depth_limit`, `Runtime.close_progress` | Creating a child or opening a container at its configured limit is refused. Closing a container advances the byte position by one and preserves the node count. |
| `Runtime.copy_exact` | The translated writer's span copy terminates for in-bounds input and output, copies exactly the requested bytes, advances by the span length, and preserves the output outside that range. |
| `reads_work`, `reads_progress` | A structural derivation consumes a nonempty token prefix, with at most twice its length minus one production firings. |
| `recognize_complete`, `readDocument_iff`, `readDocument_refuses` | Sufficient fuel finds every grammar derivation. The total token recognizer accepts exactly complete structural documents and rejects precisely when there is no complete derivation. |
| `Base64.decode_encode`, `Base64.decode_sound`, `Base64.encode_length`, `Base64.decode_length` | The independent base64url codec round-trips in both directions, validates octet range, and has exact size formulas. |
| `Base64.sextet_refines`, `Base64.alphabet_refines`, `Base64.decode_alphabet_refines` | The translated encoding alphabet and both decoding lookups agree with the RFC. The reverse table contains the invalid sentinel for every other octet. |
| `Base64.decode_buffer_refines`, `Base64.decode_payload_refines` | The translated decoder is total and has the exact return status and buffer effects. With valid framing and enough capacity, success agrees with the independent decoder and writes its exact payload. |
| `Base64.encode_groups_loop_refines`, `Base64.encode_full_groups_payload`, `Base64.encode_buffer_refines`, `Base64.encode_payload_refines` | The translated full groups and both tails write exactly the independent RFC encoding. The public encoder returns the exact length or refuses capacity without writing. |
| `Base64.encode_decode_roundtrip` | Decoding the translated encoder's returned prefix in sufficiently sized buffers recovers every input octet and preserves the recovery buffer beyond the payload. |
| `Base64.decode_invalid_length`, `Base64.decode_output_too_small`, `Base64.encode_output_too_small`, `Base64.decode_two_symbol_tail_rejects` | The translated checks refuse those cases without changing the output. The tail theorem assumes exactly two remaining alphabet symbols and nonzero unused bits. |
| `lexerByteInBounds`, `lexerByteOutOfBounds`, `lexerDecimalDigit`, `lexerScalarAccepted`, `lexerScalarInteroperable`, `lexerUtf8Width` | The translated lexer has the specified read, digit, Unicode scalar validity, interoperability, and UTF-8 width behavior. |
| `lexerExponentInRange`, `lexerExponentOutOfRange`, `lexerExponentDigit`, `lexerBinary64MinDigits`, `lexerBinary64MaxDigits` | Translated exponent checks accept the interior and reject the exterior, checked decimal accumulation agrees with the arithmetic, and the threshold digit arrays equal the exact binary64 endpoints. |
| `exponent_digits_loop_spec`, `exponent_cutoff_agrees` | The translated exponent loop consumes the consecutive digits and computes their capped fold. The cap preserves exact arithmetic until crossing it, and a capped and exact exponent both remain outside the binary64 envelope after a bounded adjustment. |
| `lexerStringClosingQuote`, `lexerStringMissingClosingQuote` | The translated string loop consumes a closing quote with the accumulated spelling or reports syntax at end of input. |
| `scalar_at_progress`, `scan_string_spec`, `scan_string_iff`, `StringBody.unique`, `StringBody.work` | Translated scalar and string reads terminate. A complete body fits the source and decoded-byte bounds and has one scalar sequence, byte size, end, and spelling. Each body transition consumes at least one source byte. |
| `scan_string_name`, `parse_canonical_string_iff` | Successful scans produce the interoperable characters used by translated name comparison. The parser's canonical string entry point requires the body to have canonical spelling. |
| `Runtime.parser_byte_spec`, `Runtime.skip_spec` | The translated byte read returns the indexed byte or the zero sentinel. Skipping terminates at the first non-whitespace byte, advances at most the remaining source length, and refuses whitespace in canonical mode. |
| `Runtime.push_full`, `Runtime.push_room`, `Runtime.put_room`, `Runtime.decode_input_limit`, `Runtime.canonical_source`, `Runtime.indexed_storage_length` | The translated index and writer enforce their local capacity contracts. The canonical decoder preserves input and limits on success. Node storage has the fixed configured length. |
| `Runtime.finish_requires_end`, `Runtime.duplicate_at_last_member` | The translated finish stage checks complete consumption. A new name that the translated comparator reports equal to the object's last name is refused. |
| `compareNames`, `translated_names_equal`, `translated_names_before`, `translated_quoted_names` | Given scalar decoder derivations for both names, the translated comparator terminates and compares their decoded Unicode scalar sequences. Its equality and strict ordering agree with the interface definitions. |
| `Runtime.canonical_predecessor_iff`, `append_ordered_name` | With a decoded last name and candidate, the translated predecessor check accepts the last node as predecessor exactly when its name precedes the candidate's. Appending that candidate preserves pairwise order and hence distinctness for an already ordered prefix. |
| `Runtime.insert_before_loop_refines`, `Runtime.insert_before_rejects_duplicate` | The translated fallback search terminates on a finite child chain and takes the same branches as scalar-order search. Given an ordered chain, it refuses any existing name, including a duplicate before the last member. |
| `Runtime.literal_spec` | The translated literal reader at an in-bounds start terminates. Success is exactly an in-bounds byte-for-byte match and returns the next position. Failure is a syntax refusal. |
| `scan_digits_spec`, `scan_mantissa_spec`, `MantissaScanResult.progress` | The translated mantissa consumes the RFC integer and optional fraction runs, records the exact first and last nonzero offsets, and refuses a missing run. A successful mantissa advances and stays inside the source. |
| `exponent_digits_spec`, `scan_exponent_spec`, `ExponentResult.end_bound` | The translated exponent reads the optional marker and sign and the required digit run, records the capped signed value, and distinguishes canonical spelling. An absent exponent contributes zero without consuming input. |
| `SignificandDigits.of_span`, `MantissaScanResult.significant_digits`, `compare_significands_refines`, `check_range_refines` | A successful nonzero mantissa supplies a finite significant-octet run that skips the point. The translated range check compares that run lexicographically with the relevant binary64 endpoint array and refuses exponents outside the envelope. |
| `scan_number_progress`, `Runtime.string_progress`, `Runtime.value_progress` | Successful translated reads consume a nonempty span within the source. The string proof includes the quoted-body derivation and spelling. The value proof characterizes the fields of the fresh node. |
| `Runtime.MemberChain.lookup`, `Runtime.child_predecessor_rejects_duplicate` | In an ordered linked member chain with a recorded last member, any candidate equal after unescaping to a stored name is refused. General mode returns `DuplicateName`. Canonical mode returns `DuplicateName` for a repeat of the last name and `NonCanonical` for a repeat of an earlier name. |
| `Runtime.child_stages`, `Runtime.decode_initial_stages`, `Runtime.document_parse_result` | A successful child step exposes its prefix and value reads, reservation, predecessor search, link and cursor transition. The decoder exposes the root installation before starting the loop and returns the original source, configuration and parsed index. |
| `Runtime.step_position_progress`, `Runtime.ParserSteps.bounded`, `Runtime.step_well_founded`, `Runtime.decode_loop_trace`, `Runtime.document_step_bound` | Each successful outer step consumes input. The number of consecutive successful steps is bounded by unread bytes, so there is no infinite chain of such steps. A returning loop has a finite trace ending in a finish or refusal. A successfully decoded document has strictly fewer outer steps than input bytes. |
| `NameScalars.unique`, `Runtime.MemberChain.unique`, `Runtime.MemberChain.distinct_slots`, `Runtime.MemberChain.capacity_bound` | A name body has one decoded scalar sequence and an indexed member link has one finite name chain. A finite chain never repeats a slot and has length at most the configured node capacity. |
| `Runtime.link_refines`, `Runtime.MemberChain.after_push`, `Runtime.child_cannot_add_duplicate` | The translated splice changes the specified first, last, next and count fields. Reserving a slot preserves the chain of occupied names. A successful translated child step cannot commit a duplicate under those chain premises. |
| `nameComparisonRounds_bound`, `Runtime.insert_before_loop_work_bound`, `Runtime.insert_before_scan_work_bound` | The logical scalar comparison cost follows the translated search order. A scan of a candidate with a configured byte budget gives a total fallback comparison bound of node capacity times one plus that budget. |
| `Runtime.memberSearch_split`, `Runtime.child_predecessor_split`, `Runtime.ordered_member_insertion` | A successful predecessor lookup chooses the end of a prefix whose names precede the candidate. Every remaining name follows the candidate. Canonical insertion puts the candidate at the end. |
| `Runtime.link_reads`, `Runtime.MemberChain.splice`, `Runtime.ObjectMembers.after_link` | The translated splice changes exactly the parent, child and optional predecessor rows. Applied at the selected position, it preserves the finite, ordered chain of occupied children, last slot and member count. |
| `Runtime.step_members`, `Runtime.document_members`, `Runtime.document_object_names_distinct` | The outer translated parser preserves the member invariant from root installation onward. Every occupied object of a returned document has distinct decoded member names, and its linked chain length equals its recorded member count and stays within the configured limit. |

The independent spec examples cover a nested canonical object, escaped and
literal Unicode, disallowed scalar values, duplicate names, exponent
boundaries, canonical and alternate spellings, and syntax rejection. The
serializer examples exercise string escapes, actual scalar order across
planes, and parse/render idempotence for a nested example. Base64url examples
include RFC 7515 Appendix C's `A-z_4ME`, the empty string and refusals for
padding, whitespace, one-symbol tails and nonzero unused bits.
The RFC examples exercise `1e400` and an unpaired escape allowed by the JSON
grammar, surrogate pairing, and equality of escaped and literal spellings of
one member name. The I-JSON rule refuses those duplicate names. The bounded
examples include `9.007199254740993e15`, whose exact value is proven in Lean.
`TranslatedExamples.lean` proves that the translated literal reader consumes
`null` and returns position four, refuses truncated `nul`, and consumes a
canonical short escape within a one-byte decoded budget.
`Base64TranslatedExamples.lean` proves that the translated decoder returns
the five expected bytes for `A-z_4ME` and preserves the extra output byte.
`NumberTranslatedExamples.lean` checks the mantissa bounds and significant
digit offsets of `10.020e-03`, its alternate-spelling exponent of minus three,
and rejection of `1.` by the translated mantissa reader. The translated range
check accepts the significant digits and adjusted exponent of `1e308` and
refuses those of `2e308`.

## Profile decisions

- RFC 8259 §§6 and 9 permit implementation range and precision limits.
  RFC 7493 §2.2 advises binary64 interoperability. The profile bounds exact
  nonzero magnitudes by the smallest positive subnormal and largest finite
  binary64, inclusive. It preserves decimal precision and maps signed zero to
  zero.
- Canonical acceptance gives one exact decimal meaning under this interface.
  Generic RFC parsers can differ in precision. The accepted canonical token
  `9.007199254740993e15` represents `9007199254740993` here and rounds to
  `9007199254740992` under binary64 round-to-nearest. RFC 7493 §2.2 and
  RFC 8259 §6 permit this difference in parser capabilities. AAuth consumers
  need a shared interpretation for numeric claims.
- RFC 8259 §8.1 permits a parser to ignore a leading BOM. The decoder refuses
  it. RFC 7493 §2.1 forbids noncharacters and surrogates in object names and
  strings in arrays and objects. The decoder applies the same scalar rules to
  a root string.
- RFC 7493 §2.3 specifies post-unescape equality. The profile also requires
  scalar key order, a minimal string spelling and normalized decimal spelling
  in canonical mode. RFC 8785 §3.2 supplies the string escape choices. Its
  UTF-16 sorting and ECMAScript number formatting differ from this profile.
- RFC 4648 §3.5 permits the decoder to refuse nonzero unused bits. This
  implementation requires that refusal alongside RFC 7515 §2's unpadded
  alphabet.

## Benchmark

Divan medians on a Ryzen 9 9900X, pinned to logical CPU 23 with a 100-sample
minimum and 0.1-second minimum. Other lanes were active on the machine. JSON
uses the 70-byte canonical object, its 82-byte alternate form and a 1,024-byte
array of approval records. The 1,024-byte Fictionet run uses 100 node slots.
`serde_json` 1.0.154 builds a `Value`. `simd-json` 0.19.0 builds a
`BorrowedValue` with reusable parsing buffers and a fresh mutable input
prepared outside the timed parse. These return different value representations.
Divan reported no allocations for the Fictionet calls. The pinned bench-support
exposes `Bench::run` and has no `Bench::steady_state` method.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 305.4 ns | 292.7 ns | 264.9 ns | 196.5 ns |
| 82 B | 327.9 ns | — | 293.5 ns | 209.0 ns |
| 1,024 B | 3.776 µs | 3.927 µs | 4.193 µs | 2.341 µs |

Canonical JSON encode for the 70-byte output took 96.78 ns. Base64url
uses the same JSON documents as raw bytes and an additional 32-byte input.
Both libraries write to caller-owned buffers. The reference is `base64`
0.23.1 with `URL_SAFE_NO_PAD`.

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 26.64 ns | 20.39 ns | 49.72 ns | 25.71 ns |
| 70 B | 49.19 ns | 35.10 ns | 57.66 ns | 42.63 ns |
| 82 B | 53.88 ns | 36.97 ns | 63.60 ns | 44.78 ns |
| 1,024 B | 590.7 ns | 302.7 ns | 701.2 ns | 433.2 ns |

On the same 1,024-byte fixture the prior decoder took 791.7 ns and 20,711
instructions per call. The first table run took 671.2 ns and 17,851
instructions. The final run measured 701.2 ns with the same instruction
count. Optimized assembly shows scalar lookup loops on x86-64 and aarch64.
Both artifacts were generated on Linux. Logs and assembly are under
`proto-json-target` as `bench-comparison-baseline.log`, `bench-comparison-table.log`,
`bench-comparison-final.log`, `json-codec-x86_64.s` and `json-codec-aarch64.s`.
The x86-64 artifact used the pinned Rust 1.99.0. The installed aarch64 Linux
target used Rust 1.99.1.

The rerun used the same release executable, CPU and Divan settings.
Median results are below. Divan again reported zero allocations for the
Fictionet workloads. The 1,024-byte Base64url decoder again took 17,851
instructions. Canonical JSON encode of the 70-byte document took 104.9 ns.
The raw log is `proto-json-target/bench-comparison-continuation.log`.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 310.4 ns | 305.4 ns | 283.6 ns | 210.7 ns |
| 82 B | 330.4 ns | — | 292.5 ns | 224.3 ns |
| 1,024 B | 3.917 µs | 3.786 µs | 4.424 µs | 2.340 µs |

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 27.43 ns | 20.71 ns | 31.35 ns | 28.21 ns |
| 70 B | 48.57 ns | 34.79 ns | 59.19 ns | 47.63 ns |
| 82 B | 52.94 ns | 35.74 ns | 64.85 ns | 45.13 ns |
| 1,024 B | 591.2 ns | 330.4 ns | 725.7 ns | 407.9 ns |

## Continuation commits

| Commit | Change |
| --- | --- |
| `bf2bf6e313` | Prove RFC wire refinement, translated node capacity and exact span copying. |
| `13e4a3adee` | Prove translated string scanning and decoded-name agreement. |
| `4561de805a` | Optimize translated base64url group decoding and prove exact decoder refinement. |
| `0b0e7c290e` | Benchmark the same JSON documents and base64url buffers against reference libraries. |
| `9822e97019` | Prove translated base64url encoding and the end-to-end round trip. |
| `7952a28288` | Prove translated whitespace, exponent and member search behavior. |
| `2b4d453be0` | Put the RFC requirements in the Lean modules and check the RFC member-name recommendation. |
| `4c7dd4917c` | Prove mantissa and exponent scanning, outer parser progress, and concrete translated number examples. |
| `2af05d4de3` | Verify member splicing, duplicate refusal under the occupied-chain invariant, and local fallback search bounds. |
| `0b027dfc3e` | Verify the binary64 endpoint comparison against the translated digit arrays and check upper-edge examples. |

## Open

1. Connect the normalized signed exponent, coefficient and octet comparison
   to the interface's exact decimal value and rational magnitude test.
   Prove the translated token reader and index traversal
   refine the bounded interface in both directions and lift `canonical_unique`
   to Rust document results.
2. Prove the translated encoder preserves the independent value semantics and
   that canonically encoded bytes read back to the same semantic value.
3. Prove totality and the whole-document work bound by composing the outer
   step bound with local scanner and member-search bounds under the reachable
   index invariant.
4. The workspace glob includes the crate without a members edit. Cargo
   generates a lockfile entry for the new member. The root lockfile is outside
   this lane's permitted change scope.
