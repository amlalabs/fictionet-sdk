# JOSE lane handoff

The assigned worktree is `proto-jose` on `rebuild/proto-jose`. It started
from SDK main `5d3e2f106991551febc342ab0a89f8565f1c5cd5`.
The branch merged JSON commit `15b16be8c3` in `d3c16053a5`.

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
- The [RFC requirement table](protocols/jose/README.md) maps the compact
  wire, protected header, JWT claims, JWK, thumbprint, and AAuth algorithm
  requirements to the specification.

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
| `JoseCodec.translated_verify_jws` | With the JSON, base64url and verifier laws, the translated JWS verification verdict is core's verdict on the original signing input and the raw Ed25519 signature. |
| `JoseProtoSpec.thumbprint_members_ordered`, `thumbprint_input_length`, `thumbprint_uses_public_members`, `JoseCodec.translated_thumbprint_input` | The thumbprint uses only the required public fields `crv`, `kty`, and `x` in code point order. The translated canonicalizer emits the exact 79-byte UTF-8 input under the encoding interface law. |

## Examples

The Lean and Rust fixtures cover a compact JWT signed by OpenSSL with the
RFC 8032 §7.1 test key, an escaped protected member name, all seven
registered claims, a fractional expiry, and the RFC 8037 Appendix A.3
SHA-256 thumbprint. Rejections cover `none`, HMAC, `EdDSA`, missing and
mismatched types, duplicate decoded names, a critical extension, a mistaken
signature, a mixed-type signed audience, compact framing, and invalid
base64url tail bits. The Lean examples include a single-string audience,
string-valued expiration, and expiry at the exact time boundary.

## RFC choices

- RFC 9864 §2.2 supplies the fully specified identifier. RFC 8037 Appendix A
  uses the earlier polymorphic identifier.
- RFC 7517 §4.4 permits an absent JWK `alg`. AAuth -11 §11.3.1 requires an
  explicit one and agreement with the key type and curve.
- RFC 7515 §4.1.9 and RFC 7519 §5.1 allow media-type spelling conventions.
  This explicit-type profile uses the supplied registration spelling.
- RFC 7519 §§2 and 4.1 distinguish claim shape and exact decimal time
  semantics. Issuer, subject, audience, URI syntax, dates and replay
  policy are applied by the caller. `ClaimsValid` states the default
  time and audience rules, with RFC 3986 URI syntax as a parameter.
- RFC 4648 §3.5 allows strict checking of unused bits. The shared
  base64url parser selects that rule for the JOSE profile.

## Open

1. Discharge the JOSE interface assumptions against the concrete shared
   JSON and base64url translations. The JSON lane proves selected lexer,
   index and base64url operations. Its end-to-end parser and buffer-loop
   refinements are open. JOSE proves its own composition under those
   interface laws.
2. Prove the total work bound beyond compact framing, including the
   concrete JSON lookup and base64url loops. Current Lean bounds cover
   delimiter scans, node capacity, and the lengths of the encoded and
   decoded buffers in successful calls.
3. Main's bench-support has Divan allocation reporting and lacks
   `Bench::steady_state()`. Commit `157fe2040b` on the lint branch adds
   that API. The tracked workspace lockfile entries for JSON and JOSE
   are also outside this lane's permitted change scope.

## Benchmark

Divan with the SDK release profile, 50 samples and a 221-byte compact
token in the integrated worktree.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Decode | 270.7 ns | 816.2 MB/s | 4,854 |
| Encode | 109.9 ns | 2.009 GB/s | 2,748 |

Divan reported zero allocations for both cases.

## Build incident

The first standalone Lake build automatically ran a Mathlib post-update
hook and rebuilt shared artifacts before the process was stopped by PID.
Later checks used a private reflink copy. The environment script was
modified during the run to select a different private checkout and set a
Mathlib cache override. The first gate attempt found that its recorded
checkout differed from Lake's manifest. The gate retry used the original
pinned paths within the lane's isolated mount and cleared the cache
override.
