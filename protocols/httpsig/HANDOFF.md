# HTTP Structured Fields and Message Signatures

Branch `rebuild/proto-httpsig` started from SDK `main` at `5d3e2f106991551febc342ab0a89f8565f1c5cd5`.

## Implemented

1. `sf` parses one combined HTTP field value into a caller-supplied arena. Keys and encoded string, token, binary, and display payloads point into the input. Canonical output and decoded payloads go to caller storage. Successful parses allocate at most one arena node per wire member, inner item, or parameter plus the top-level node. The arena counts overwritten occurrences, so capacity errors depend on the wire as well as the final value.
2. `signature` parses and writes Signature-Input and Signature values, with unique labels, component parameters, and ordered signature metadata. It constructs the RFC 9421 base from HTTP fields and derived components. The adapter supplies request-target and target-URI framing, the originating request for `req`, trailer availability, and registered Structured Field types. Signature bytes are supplied or consumed by the caller's cryptographic implementation.
3. `StructuredFields` and `SignatureBase` specify the RFC algorithms and include executable Lean examples. [RFC9651.md](RFC9651.md) and [RFC9421.md](RFC9421.md) map requirements to definitions and record the proof boundaries.

## Verification

- Rust integration tests exercise accepted and rejected wire values, canonical formatting, label pairing, capacity retries, normalized field selection, AAuth, and the RFC 9421 Appendix B signature base.
- The HTTP Working Group Structured Fields suite at `4a4782f8234512af133f6f57c4ca998578b57110` supplied 1,607 parse vectors and 553 serialization-only vectors. All outcomes and canonical outputs matched, with one permitted excess-padding rejection.
- `SignatureBase.uncovered_changes_preserve_base` proves that two contexts give the same base when resolution agrees on each covered component. `SignatureBase.successful_base_eq_iff` proves equality of successful wire bases exactly when their ordered canonical values are equal for the same Signature-Input. `SignatureBase.covered_value_changes_base` gives the pointwise consequence for one different covered value.
- The Structured Fields model proves lexical scan soundness and completeness, progress of word parsing, numeric bounds, decoded-size bounds for String and Byte Sequence, and ordered-map behavior. `stringItem_roundTrip`, `booleanItem_roundTrip`, and `bytesItem_roundTrip` cover arbitrary valid unparameterized values. `putWithWork_bound` proves that measured ordered-map insertion agrees with `put` and uses at most `(key length + 2) × (existing entries + 1)` steps. Full Rust grammar equivalence, whole-field round trips for all shapes, and whole-codec work and memory bounds remain open.
- The combined crate translates with pinned Charon and Aeneas, and `cargo xtask aeneas --check proto-httpsig` passes. The independent Lean modules build with `--wfail`. Full Lake validation hit missing build artifacts in the shared Aeneas and Mathlib trees, then attempted to rebuild dependencies that the read-only mount protected. The `cargo xtask verify` run recorded successful translation and failed Lake validation in `proto-httpsig-target/verify-runs/1795017188644303160.json`. Its SDK path is the `proto-httpsig` worktree.
- The workspace wildcard already discovers the crate. Cargo generates a corresponding root `Cargo.lock` entry on build. The lane's edit scope leaves that file for integration.

## RFC interpretations

- RFC 9651 §4.2 and Appendix C distinguish normative algorithm acceptance from illustrative ABNF. Empty collections are permitted, spacing depends on the grammatical position, and duplicate entries preserve their first position with their last value.
- RFC 9651 §4.2.7 allows omitted Base64 padding and nonzero pad bits. This implementation also fills partial padding and rejects excessive padding. Serialization emits canonical padding and clears unused bits.
- RFC 9421 §§2.1–2.2 and §2.5 canonicalize component values. Changing raw HTTP field whitespace can leave a covered value unchanged, so the change theorem concerns resolved values. RFC 9421 references RFC 8941. The generic Structured Fields codec additionally supports RFC 9651 Date and Display String.
- AAuth draft `draft-hardt-oauth-aauth-protocol-11` §11.3.3.1 mandates the four common components. The draft adds both `content-digest` and `content-type` for specified body requests. The requested five-component set is modeled separately as a resource extension. §11.3.3.2 requires an Integer `created` timestamp and excludes `alg` for agent-generated signatures.

## Benchmarks

Divan and `fictionet-bench-support` reuse caller buffers across iterations. The baseline `Bench` exposes `run` for this workload. A 100-sample run on the 104-byte Signature-Input field measured a median 139.7 ns and 2,641 instructions to parse, and 148.8 ns and 3,058 instructions to serialize. The 266-byte AAuth signature base took a median 490.7 ns and 9,228 instructions with no allocation activity reported by Divan.
