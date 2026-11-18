# HTTP Structured Fields and Message Signatures

Branch `rebuild/proto-httpsig` started from SDK `main` at `5d3e2f106991551febc342ab0a89f8565f1c5cd5`.

## Implemented

1. `sf` parses one combined HTTP field value into a caller-supplied arena. Keys and encoded string, token, binary, and display payloads point into the input. Canonical output and decoded payloads go to caller storage. Successful parses allocate at most one arena node per wire member, inner item, or parameter plus the top-level node. The arena counts overwritten occurrences, so capacity errors depend on the wire as well as the final value.
2. `signature` parses and writes Signature-Input and Signature values, with unique labels, component parameters, and ordered signature metadata. It constructs the RFC 9421 base from HTTP fields and derived components. The adapter supplies request-target and target-URI framing, the originating request for `req`, trailer availability, and registered Structured Field types. Signature bytes are supplied or consumed by the caller's cryptographic implementation.
3. `StructuredFields` and `SignatureBase` specify the RFC algorithms under [verification/spec](verification/spec) and include executable Lean examples. [RFC9651.md](RFC9651.md) and [RFC9421.md](RFC9421.md) map requirements to definitions and record the proof boundaries. The [interface](verification/HttpsigInterface.lean) carries the supported-domain obligations.

## Verification

- Rust integration tests exercise accepted and rejected wire values, canonical formatting, label pairing, capacity retries, normalized field selection, AAuth, and the RFC 9421 Appendix B signature base.
- The HTTP Working Group Structured Fields suite at `4a4782f8234512af133f6f57c4ca998578b57110` supplied 1,607 parse vectors and 553 serialization-only vectors. Both harnesses were rebuilt against this worktree and passed with one permitted excess-padding rejection.
- `SignatureBase.uncovered_changes_preserve_base` proves that two contexts give the same base when resolution agrees on each covered component. `SignatureBase.successful_base_eq_iff` proves equality of successful wire bases exactly when their ordered canonical values are equal for the same Signature-Input. `SignatureBase.covered_value_changes_base` gives the pointwise consequence for one different covered value.
- The Structured Fields model proves lexical scan soundness and completeness, progress of word parsing, numeric bounds, decoded-size bounds for String and Byte Sequence, and ordered-map behavior. `stringItem_roundTrip`, `booleanItem_roundTrip`, and `bytesItem_roundTrip` cover arbitrary valid unparameterized values. `putWithWork_bound` proves that measured ordered-map insertion agrees with `put` and uses at most `(key length + 2) × (existing entries + 1)` steps.
- [Arena.lean](verification/HttpsigInterface/Arena.lean) proves `push_capacity` and `write_byte_capacity` over the translated functions. A successful operation writes one slot, advances the relevant cursor once and stays within its slice. A full slice returns a capacity error with unchanged state. `span_bounds` proves exact slice selection for valid spans and syntax rejection for the others.
- [Lexical.lean](verification/HttpsigInterface/Lexical.lean) proves that `key_refines` and `token_refines` match the RFC prefix grammar. `word_span` identifies the exact matched input slice, bounds its offsets, and preserves arena usage.
- [Copy.lean](verification/HttpsigInterface/Copy.lean) proves `copy_capacity` over the translated bulk writer. With room it copies the exact bytes into the intended range, preserves the rest of the output and advances by the source length. A short buffer gets a capacity error before any write.
- [Boolean.lean](verification/HttpsigInterface/Boolean.lean) proves `boolean_refines` over the translated Bare Item dispatch. Only the two RFC Boolean prefixes succeed after the marker. `boolean_roundTrip` proves that with two output slots the translated serializer writes the canonical octets and the translated Bare Item reader recovers the same value and consumes those two octets.
- Cargo tests, clippy with warnings denied, formatting, generated documentation, Aeneas regeneration and `aeneas --check` passed. Both Lake builds with `--wfail` and the SDK verification gate passed with zero reported translation axioms. The gate record at `proto-httpsig-target/verify-runs/1795021084726886690.json` names this worktree. The continuation sourced `cand6j-env.sh` and rebound the previous local Lake manifest to the private Aeneas checkout.
- The workspace wildcard already discovers the crate. Cargo generates a corresponding root `Cargo.lock` entry on build. The lane's edit scope leaves that file for integration.

## RFC interpretations

- RFC 9651 §4.2 and Appendix C distinguish normative algorithm acceptance from illustrative ABNF. Empty collections are permitted, spacing depends on the grammatical position, and duplicate entries preserve their first position with their last value. `splitString_combined` and `splitString_earlyFailure` witness the two allowed outcomes for a String split across field lines.
- RFC 9651 §4.2.7 allows omitted Base64 padding and nonzero pad bits. This implementation also fills partial padding and rejects excessive padding. Serialization emits canonical padding and clears unused bits.
- RFC 9651 §3.3.7 gives 253402214400 as the minimum supported upper endpoint. That timestamp is the start of 9999-12-31. The grammar and codec use the full RFC Integer syntax for Dates and accept later times on that day.
- RFC 9421 §§2.1–2.2 and §2.5 canonicalize component values. Changing raw HTTP field whitespace can leave a covered value unchanged, so the change theorem concerns resolved values. RFC 9421 references RFC 8941. The generic Structured Fields codec additionally supports RFC 9651 Date and Display String.
- AAuth draft `draft-hardt-oauth-aauth-protocol-11` §11.3.3.1 mandates the four common components. The draft adds both `content-digest` and `content-type` for body-bearing permission and authorization requests. §11.12.1 independently requires both components for revocation requests, signed as a server. The five requested components are witnessed as a resource extension. `aauthAgentInput` checks the agent's Integer `created` timestamp and excludes `alg` under §11.3.3.2. Examples accept the five-component agent input and reject it with `alg`.

## Benchmarks

Divan and `fictionet-bench-support` reuse caller buffers across iterations. The SDK base exposes `Bench::run`. Its requested `Bench::steady_state` API is absent. The 100-sample continuation run reported median 139.7 ns and 2,716 instructions to parse the 104-byte Signature-Input field, 163.1 ns and 3,453 instructions to serialize it, and 535.7 ns and 9,228 instructions to write the 266-byte AAuth base. Divan reported no allocation activity.

## Remaining proof work

1. Extend the translated Key, Token and Boolean proofs to the remaining Bare Items, Parameters, Inner Lists, Lists and Dictionaries. Connect the arena's whole-field result to the RFC data model and prove both directions on the supported domain.
2. Prove canonical round trips for parameterized Items, all collection shapes and the remaining Bare Item types, then extend the translated Boolean round trip to those results.
3. Lift the arena and span bounds to the complete decoder and writer, prove a whole-codec work bound and termination, and connect the translated signature builder to the model's coverage theorems. An HTTP integration needs a separate agreement proof for the parsed request context.
