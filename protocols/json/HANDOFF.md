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
  buffers. The decoder checks the alphabet, final group size and unused tail
  bits.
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
  and its private Aeneas library. It reports zero translation axioms.

## Theorems

| Theorem | Statement |
| --- | --- |
| `reads_unique`, `document_unique`, `accepts_unique`, `canonical_unique` | A grammar production has a unique result and suffix. A complete token sequence and a bounded accepted byte sequence each have one semantic value under the specified grammar. |
| `ordered_names_distinct`, `canonical_object_names_distinct`, `canonical_object_names_ordered` | Strict scalar ordering implies distinct names. Every canonically accepted root object has distinct decoded names in that order. `Fits` requires the object rule recursively. |
| `ordered_names_unique`, `equivalent_canonical_object_order` | Strictly sorted permutations have identical name order, including the names of two semantically equivalent canonical objects. |
| `Rfc.ijson_is_json`, `Rfc.ijson_names_distinct`, `generalNumber_refines_rfc` | An RFC 7493 text is an RFC 8259 text. Every RFC 7493 object has distinct names after unescaping. An accepted general-interface number has the same decimal meaning under the RFC grammar. |
| `within_array_bound`, `within_object_bounds` | Every container child charges a node. A root container's children leave room for the root, and object membership respects its configured cap. |
| `reads_work`, `reads_progress` | A structural derivation consumes a nonempty token prefix, with at most twice its length minus one production firings. |
| `recognize_complete`, `readDocument_iff`, `readDocument_refuses` | Sufficient fuel finds every grammar derivation. The total token recognizer accepts exactly complete structural documents and rejects precisely when there is no complete derivation. |
| `Base64.decode_encode`, `Base64.decode_sound`, `Base64.encode_length`, `Base64.decode_length` | The independent base64url codec round-trips in both directions, validates octet range, and has exact size formulas. |
| `Base64.sextet_refines`, `Base64.alphabet_refines` | The translated sextet lookup and encoding table implement the exact RFC alphabet. |
| `Base64.decode_invalid_length`, `Base64.decode_output_too_small`, `Base64.encode_output_too_small`, `Base64.decode_two_symbol_tail_rejects` | The translated checks refuse those cases without changing the output. The tail theorem assumes exactly two remaining alphabet symbols and nonzero unused bits. |
| `lexerByteInBounds`, `lexerByteOutOfBounds`, `lexerDecimalDigit`, `lexerScalarAccepted`, `lexerScalarInteroperable`, `lexerUtf8Width` | The translated lexer has the specified read, digit, Unicode scalar validity, interoperability, and UTF-8 width behavior. |
| `lexerExponentInRange`, `lexerExponentOutOfRange`, `lexerExponentDigit`, `lexerBinary64MinDigits`, `lexerBinary64MaxDigits` | Translated exponent checks accept the interior and reject the exterior, checked decimal accumulation agrees with the arithmetic, and the threshold digit arrays equal the exact binary64 endpoints. |
| `lexerStringClosingQuote`, `lexerStringMissingClosingQuote` | The translated string loop consumes a closing quote with the accumulated spelling or reports syntax at end of input. |
| `Runtime.push_full`, `Runtime.push_room`, `Runtime.put_room`, `Runtime.decode_input_limit`, `Runtime.canonical_source`, `Runtime.indexed_storage_length` | The translated index and writer enforce their local capacity contracts. The canonical decoder preserves input and limits on success. Node storage has the fixed configured length. |
| `Runtime.finish_requires_end`, `Runtime.duplicate_at_last_member` | The translated finish stage checks complete consumption. A new name that the translated comparator reports equal to the object's last name is refused. |
| `compareNames`, `translated_names_equal`, `translated_names_before`, `translated_quoted_names` | Given scalar decoder derivations for both names, the translated comparator terminates and compares their decoded Unicode scalar sequences. Its equality and strict ordering agree with the interface definitions. |
| `Runtime.canonical_predecessor_iff`, `append_ordered_name` | With a decoded last name and candidate, the translated predecessor check accepts the last node as predecessor exactly when its name precedes the candidate's. Appending that candidate preserves pairwise order and hence distinctness for an already ordered prefix. |
| `Runtime.literal_spec` | The translated literal reader at an in-bounds start terminates. Success is exactly an in-bounds byte-for-byte match and returns the next position. Failure is a syntax refusal. |

The independent spec examples cover a nested canonical object, escaped and
literal Unicode, disallowed scalar values, duplicate names, exponent
boundaries, canonical and alternate spellings, and syntax rejection. The
serializer examples exercise string escapes, actual scalar order across
planes, and parse/render idempotence for a nested example. Base64url examples
include RFC 7515 Appendix C's `A-z_4ME`, the empty string and refusals for
padding, whitespace, one-symbol tails and nonzero unused bits.
The RFC examples exercise `1e400` and an unpaired escape allowed by the JSON
grammar, surrogate pairing, and refusal of two differently escaped spellings
of one I-JSON object name. The bounded examples include
`9.007199254740993e15`, whose exact value is proven in Lean.
`TranslatedExamples.lean` proves that the translated literal reader consumes
`null` and returns position four, and refuses the truncated `nul`.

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

Divan medians from the pinned worktree. Each row has 100 samples. Divan
reported no allocations. The pinned branch exposes `Bench::run` and lacks
`Bench::steady_state`.

| Case | Median |
| --- | ---: |
| Base64url encode, 32 B | 19.14 ns |
| Base64url decode, 32 B decoded | 49.73 ns |
| Base64url encode, 1,024 B | 605.7 ns |
| Base64url decode, 1,024 B decoded | 1.122 µs |
| JSON decode, 82 B | 320.7 ns |
| Canonical JSON decode, 70 B | 280.7 ns |
| JSON canonical encode, 70 B output | 110.2 ns |

## Open

1. Prove the bounded interface refines the RFC byte grammar for complete
   documents. Prove the translated token reader and index traversal refine the
   interface in both directions. Derive `NameScalars` from the translated
   scanner and maintain the member-order invariant at every container. Then
   lift `canonical_unique` to Rust decode results.
2. Prove the translated encoder preserves the independent value semantics and
   that canonically encoded bytes read back to the same semantic value.
3. Prove full translated termination and work bounds. Structural work is
   bounded in Lean. The Rust outer parser advances by input position, and the
   canonical name check compares adjacent keys. General-mode key insertion
   compares a new key with at most the configured members of its object.
4. Prove full translated base64url buffer-loop refinement. The independent
   grammar and selected translated checks already have proofs.
5. The workspace glob includes the crate without a members edit. Cargo
   generates a lockfile entry for the new member. The root lockfile is outside
   this lane's permitted change scope.
