# JOSE lane handoff

The assigned worktree is `proto-jose` on `rebuild/proto-jose`. It started
from SDK main `5d3e2f106991551febc342ab0a89f8565f1c5cd5`.
The branch first merged JSON commit `15b16be8c3` in `d3c16053a5`.
Commit `dd73fcf28a` added the JOSE crate. Merge `cd8725f6fa`
brings the JSON branch through `faa0845253` into this worktree.

## Done

- `fictionet-proto-jose` adds compact Ed25519 JWS encode and decode, exact
  received signing-input selection, typed header checks, JWT claim
  projection, Ed25519 OKP JWK input, public JWK output, and RFC 7638
  thumbprints. The codec uses fixed-size objects and caller-owned byte
  buffers. JSON and unpadded base64url come from `fictionet-proto-json`.
- `VerifyEd25519` is statically dispatched. The Lean contract uses the
  selected RFC 8032 equation from `CryptoSpec.Ed25519`. SHA-256 is also
  a caller-supplied operation. The implementation uses the caller's
  trusted key and returns registered claim spans for application validation.
- Five Rust conformance tests passed, along with strict Clippy, rustfmt,
  Cargo documentation, Aeneas generation and its generated-file check.
  JOSE's generated translation contains no opaque declarations.
- Standalone `lake build --wfail` and `cargo xtask verify proto-jose`
  passed. Gate record `1795019465895429865.json` names the assigned
  worktree and reports zero translation axioms.
- The continuation passed all five JOSE and nine JSON Rust tests, strict
  JOSE Clippy, rustfmt, Cargo docs, Aeneas generation and its check.
  The private standalone Lean build passed. The main gate selected both
  JOSE packages, passed the translation check, and found zero translation
  axioms in either package. Record
  `proto-jose-target/verify-runs/1795021806628745492.json` names the assigned
  worktree and its private Aeneas library.
- The [RFC requirement table](protocols/jose/README.md) maps the compact
  wire, protected header, JWT claims, JWK, thumbprint, and AAuth algorithm
  requirements to the specification.
- The RFC model records both permitted duplicate-name recipient rules, the
  optional `typ` and JWK `alg` values, critical extension handling, media
  type abbreviation, and NumericDate leeway. The codec interface selects
  the AAuth rules and proves the header and JWK refinements.
- The translated snapshot, member and string lookup, claim kind and span,
  JWK encoding and decoding, and full thumbprint each have separate proofs.
  The JSON index proofs use explicit premises for source spans, decoded
  values and sibling linkage. The cryptographic proofs use the caller's
  core verification or SHA-256 contract.

## Theorems

| Theorem | Statement |
| --- | --- |
| `JoseProtoSpec.readHeader_iff`, `header_unambiguous` | The normalized header projection succeeds exactly for a duplicate-free protected Ed25519 header with the expected explicit type and no unsupported extension. It has one successful type. |
| `JoseProtoSpec.lookup_unique`, `readClaims_iff`, `claims_unambiguous` | A duplicate-free object has one value per name. The reader accepts exactly the registered claim shapes and the projection has one result. |
| `JoseProtoSpec.base64url_no_dot`, `base64url_length`, `base64url_key_length` | The shared base64url grammar excludes the framing delimiter and fixes encoded sizes, including 43 symbols for a 32-byte key. |
| `JoseCodec.DotRun.realizes`, `dot_run_progress`, `translated_find_dot` | The translated delimiter scan runs in a finite number of steps. Its result finds the first delimiter or the slice end. Each run takes at most the unscanned length plus one check. |
| `JoseCodec.translated_split_iff`, `framing_unique`, `translated_framing_work` | The translated splitter accepts exactly two separators and returns their unique positions. A successful scan of all three segments performs wire length plus one condition check. |
| `JoseCodec.translated_signing_input`, `translated_encode_signing_input`, `translated_encode_compact` | The returned boundary selects the two base64url segments and their one internal period. With sufficient capacity and the encoding interface law, the translated encoders initialize exactly the specified signing and compact bytes and preserve the remaining buffer. |
| `JoseCodec.translated_decode_compact`, `translated_compact_roundtrip` | With the base64url interface laws and adequate capacity, the translated decoder recovers the original raw header, payload and signature. It preserves the output capacities and the received signing boundary. This applies to the translated encoder's initialized output. |
| `JoseCodec.translated_decode_sound`, `translated_compact_acceptance` | With the base64url interface laws, every success has exactly the canonical compact envelope and a 64-byte signature. The envelope grammar and capacity conditions characterize success. |
| `JoseCodec.translated_check_header`, `translated_header_checks_typ` | With JSON projection agreement, the translated header check succeeds exactly for the header grammar and has the caller's expected `typ`. |
| `JoseCodec.translated_text_claim`, `translated_numeric_date`, `translated_audience`, `projection_acceptance`, `indexed_storage_length` | With JSON projection agreement, the translated accessors return only the permitted registered claim shapes and select their spans. The translated index has exactly its configured node capacity. |
| `JoseCodec.translated_parse_claims_iff` | Given JSON projection agreement, the translated registered-claim reader succeeds exactly when the parsed object has a valid RFC 7519 claim projection. |
| `JoseCodec.translated_verify_jws` | With the JSON, base64url and verifier laws, the translated JWS verification verdict is core's verdict on the original signing input and the raw Ed25519 signature. |
| `JoseProtoSpec.thumbprint_members_ordered`, `thumbprint_input_length`, `thumbprint_uses_public_members`, `JoseCodec.translated_thumbprint_input` | The thumbprint uses only the required public fields `crv`, `kty`, and `x` in code point order. The translated canonicalizer emits the exact 79-byte UTF-8 input under the encoding interface law. |
| `JoseProtoSpec.header_refines`, `jwk_refines`, `claim_dates_refine`, `profile_resolves_unique`, `lastMembers_unique` | Accepted AAuth headers and keys satisfy the corresponding RFC field grammar. Zero leeway is an instance of RFC date handling. Duplicate refusal preserves a unique object and last-occurrence selection produces one. |
| `JoseCodec.translated_snapshot_loop`, `translated_snapshot` | The translated snapshot terminates by the number of nodes remaining, copies each occupied JSON node, and preserves the count and fixed capacity. |
| `JoseIndexedAgreement.translated_node`, `translated_kind`, `translated_span`, `translated_strings_loop`, `translated_strings`, `translated_member_loop`, `translated_member`, `member_lookup`, `translated_string_eq` | The fixed array yields the occupied node, its kind and its source span. Given the complete sibling chains and source semantics, member lookup has the specified result and checking array strings takes at most the number of children plus one loop entry. |
| `JoseCodec.translated_thumbprint`, `translated_encode_public_jwk` | Under the stated operation contracts, the thumbprint hashes the canonical 79 bytes with the core SHA-256 contract and encodes the digest in 43 bytes. The writer emits the exact 95-byte public JWK, including the explicit algorithm. |
| `JoseCodec.translated_decode_jwk_key`, `translated_jwk_public_members`, `translated_decode_jwk`, `translated_decode_public_jwk_refuses_private` | The parsed JWK fields yield the grammar's public key and optional seed under JSON projection and base64url agreement. The public-only entry point refuses a present private member. |
| `JoseCodec.shared_encode_loop`, `shared_encode`, `json_base64_encodes` | The shared Rust encoder emits the RFC spelling, returns the exact initialized length, and preserves the unused suffix. The full-group loop performs exactly one check per remaining complete triple plus a stopping check. |
| `JoseCodec.shared_decode_group`, `shared_decode_tail`, `shared_decode_groups`, `shared_decode`, `shared_decodes64`, `shared_decodesOnly64` | The translated shared decoder returns a result on every slice pair. Success occurs exactly for a canonical base64url segment with enough output room. It initializes precisely the decoded bytes and leaves the remaining suffix alone. |
| `JoseCodec.shared_compact_acceptance`, `shared_compact_roundtrip` | The actual compact codec consumes exactly the framed canonical envelope with a 64-byte signature and sufficient capacity. The encoder's initialized prefix decodes to the original protected header, payload, and signature. |
| `JoseAsciiAgreement.translated_ascii_spelling`, `translated_non_ascii_literal` | The translated comparator matches an ASCII query against a byte-derived witness for literal ASCII, short JSON escapes, and Unicode escapes below U+0080. Comparison takes at most the input byte count plus one loop entry. A high literal octet is refused. |
| `JoseIndexedAgreement.SiblingChain.nodup_indices`, `length_le_count`, `length_le_capacity`, `translated_strings_loop_work` | The concrete lookup graph cannot repeat an index in a complete sibling chain. Every such chain fits the occupied node count and configured capacity. The string-array check takes at most that count plus one loop entry. |

## Examples

The Lean and Rust fixtures cover a compact JWT signed by OpenSSL with the
RFC 8032 §7.1 test key, an escaped protected member name, all seven
registered claims, a fractional expiry, and the RFC 8037 Appendix A.3
SHA-256 thumbprint. Rejections cover `none`, HMAC, `EdDSA`, missing and
mismatched types, duplicate decoded names, a critical extension, a mistaken
signature, a mixed-type signed audience, compact framing, and invalid
base64url tail bits. The Lean examples include a single-string audience,
string-valued expiration, and expiry at the exact time boundary.
The RFC examples cover a header without `typ`, a key without `alg`,
equivalent short and full media type spellings, and last-occurrence
resolution of a duplicate. The AAuth examples exercise its stricter rules.

## RFC choices

- RFC 9864 §2.2 supplies the fully specified identifier. RFC 8037 Appendix A
  uses the earlier polymorphic identifier.
- RFC 7517 §4.4 permits an absent JWK `alg`. AAuth -11 §11.3.1 requires an
  explicit one and agreement with the key type and curve.
- RFC 7515 §4.1.9 and RFC 7519 §5.1 allow media-type spelling conventions.
  This explicit-type profile uses the supplied registration spelling.
- RFC 7519 §§5.2 and 7.2 describe nested JWT dispatch via `cty`. The
  claims API covers a direct claims object. A profile that accepts nested
  JWTs needs separate dispatch before calling it.
- RFC 7519 §§2 and 4.1 distinguish claim shape and exact decimal time
  semantics. Issuer, subject, audience, URI syntax, dates and replay
  policy are applied by the caller. `ClaimsValid` states the default
  time and audience rules, with RFC 3986 URI syntax as a parameter.
- RFC 4648 §3.5 allows strict checking of unused bits. The shared
  base64url parser selects that rule for the JOSE profile.

## Open

1. Discharge the JOSE interface assumptions against the concrete shared
   JSON translation. The shared parser must establish the token
   spellings and values, occupied nodes, complete sibling chains and decoded
   name distinctness before JOSE can reuse those facts. Concrete comparisons
   take ASCII queries. The array-string predicate is used only after checking
   the array kind. The broader abstract JSON agreements describe all queries
   and all handles. The remaining spelling bridge also needs to construct a
   refusal witness when a valid escape decodes to a non-ASCII scalar.
2. Prove the whole-pipeline work bound. Existing proofs cover delimiter
   scans, the base64url encoder, ASCII comparison, capacity, and the
   string-array traversal. The decoder and snapshot terminate with
   decreasing group and node counts. The shared JSON reader still needs
   a Rust-to-grammar work proof.
3. Main's bench-support has Divan allocation reporting and lacks
   `Bench::steady_state()`. Commit `157fe2040b` on the lint branch adds
   that API. The tracked workspace lockfile entries for JSON and JOSE
   are also outside this lane's permitted change scope.

## Benchmark

Divan with the SDK release profile, 50 samples per case and a 221-byte
compact token in the integrated worktree.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Decode | 260.7 ns | 847.6 MB/s | 4,854 |
| Encode | 111.4 ns | 1.982 GB/s | 2,748 |

The earlier allocation measurement reported zero allocations in both cases.

## Build incident

The first standalone Lake build automatically ran a Mathlib post-update
hook and rebuilt shared artifacts before the process was stopped by PID.
Later checks used a private reflink copy. The environment script was
modified during the run to select a different private checkout and set a
Mathlib cache override. The first gate attempt found that its recorded
checkout differed from Lake's manifest. The gate retry used the original
pinned paths within the lane's isolated mount and cleared the cache
override.

At the start of this continuation the ignored JOSE Lake manifest still
named the shared checkout despite the new sourced environment. It was
updated locally to name the private Aeneas checkout and its packages path.
Later runs kept the environment's cache override.
The main gate resolves proof modules relative to their package roots.
The RFC model uses its own package under `verification/spec` so that
the gate checks it from the same root as Lake.
