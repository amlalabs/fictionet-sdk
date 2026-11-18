# JSON codec handoff

## Implemented

- `fictionet-proto-json` provides `decode`, `decode_canonical` and
  `Document::encode`. It borrows the caller's bytes and uses a fixed array of
  owned spans and links. The parser and encoder walk nested values without
  recursive Rust calls or per-value allocation. Object traversal follows
  decoded Unicode scalar name order. Both decoders refuse duplicate names.
- The base64url encoder and strict unpadded decoder use caller-owned output
  buffers. The decoder checks the alphabet, final group size and unused tail
  bits.
- [SPEC.md](SPEC.md) maps the RFC requirements to the profile. The Lean package
  contains independent grammars, a structural recognizer, a canonical
  serializer, examples, and proofs over selected translated operations.
  Charon and Aeneas generated the full crate without opaque declarations.
- Rust verification passed nine crate tests, strict Clippy, rustfmt, Cargo doc
  and a forced Aeneas regeneration check. A differential check ran 4,000
  round trips across 2,000 deterministic JSON values. It compared exact
  decimal meaning and verified that different permitted object orders and
  string spellings produce identical canonical bytes.
- The full translation and all 14 handwritten Lean modules elaborated with
  warnings treated as errors using Lean 4.36.0-rc2 and the existing read-only
  Aeneas checkout at `0d21a9ec7bbbb110110cacc14464a47fd71c8705`. This direct
  check used a different Aeneas library from the pinned gate.

## Theorems

| Theorem | Statement |
| --- | --- |
| `reads_unique`, `document_unique`, `accepts_unique`, `canonical_unique` | A grammar production has a unique result and suffix. A complete token sequence and a bounded accepted byte sequence each have one semantic value under the specified grammar. |
| `ordered_names_distinct`, `canonical_object_names_distinct`, `canonical_object_names_ordered` | Strict scalar ordering implies distinct names. Every canonically accepted root object has distinct decoded names in that order. `Fits` requires the object rule recursively. |
| `ordered_names_unique`, `equivalent_canonical_object_order` | Strictly sorted permutations have identical name order, including the names of two semantically equivalent canonical objects. |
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

The independent spec examples cover a nested canonical object, escaped and
literal Unicode, disallowed scalar values, duplicate names, exponent
boundaries, canonical and alternate spellings, and syntax rejection. The
serializer examples exercise string escapes, actual scalar order across
planes, and parse/render idempotence for a nested example. Base64url examples
include RFC 7515 Appendix C's `A-z_4ME`, the empty string and refusals for
padding, whitespace, one-symbol tails and nonzero unused bits.

## Profile decisions

- RFC 8259 §§6 and 9 permit implementation range and precision limits.
  RFC 7493 §2.2 advises binary64 interoperability. The profile bounds exact
  nonzero magnitudes by the smallest positive subnormal and largest finite
  binary64, inclusive. It preserves decimal precision and maps signed zero to
  zero.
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

Divan medians from the final Rust build. Each row has 100 samples and 3,200
iterations. Divan reported no allocations. The pinned branch exposes
`Bench::run` and lacks `Bench::steady_state`.

| Case | Median |
| --- | ---: |
| Base64url encode, 32 B | 27.61 ns |
| Base64url decode, 32 B decoded | 43.09 ns |
| Base64url encode, 1,024 B | 445.8 ns |
| Base64url decode, 1,024 B decoded | 1.115 µs |
| JSON decode, 82 B | 266.9 ns |
| Canonical JSON decode, 70 B | 259.7 ns |
| JSON canonical encode, 70 B output | 106.8 ns |

## Open

1. Prove the translated token reader and index traversal refine the independent
   byte grammar in both directions. Connect translated string comparison and
   member insertion to recursive decoded-name distinctness. Then lift
   `canonical_unique` to the Rust decode result.
2. Prove the translated encoder preserves the independent value semantics and
   that canonically encoded bytes read back to the same semantic value.
3. Prove full translated termination and work bounds. Structural work is
   bounded in Lean. The Rust outer parser advances by input position, and the
   canonical name check compares adjacent keys. General-mode key insertion
   compares a new key with at most the configured members of its object.
4. Prove full translated base64url buffer-loop refinement. The independent
   grammar and selected translated checks already have proofs.
5. Complete the pinned Lake and main verification gate once the shared
   dependency artifacts are available and current. The read-only mount blocked
   attempted Mathlib artifact refreshes. Direct reads of the pinned library
   encountered missing `Aeneas.Data.Range` and `Aeneas.Std.WP` oleans while it
   was being rebuilt. The main gate record `1795017381945686034.json` names the
   `proto-json` worktree and records a passing translation check and failed
   Lean package builds.
6. The workspace glob includes the crate without a members edit. Cargo
   generates a lockfile entry for the new member. The root lockfile is outside
   this lane's permitted change scope.
