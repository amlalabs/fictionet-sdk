# JOSE lane handoff

The assigned worktree is `proto-jose` on `rebuild/proto-jose`. It started
from SDK main `5d3e2f106991551febc342ab0a89f8565f1c5cd5`.
The branch first merged JSON commit `15b16be8c3` in `d3c16053a5`.
Commit `dd73fcf28a` added the JOSE crate. Merge `cd8725f6fa`
brings the JSON branch through `faa0845253` into this worktree.
Merge `a68dfdc60f` brings in JSON's parser node bounds and the bounded
profile's RFC grammar refinement from `bf2bf6e313`.
Merge `ef9b7e839e` adds JSON's translated string scanner and name
witnesses. Merge `aa24e40b86` brings in its reverse-table base64url
decoder and regenerates the JOSE adapter. Merge `faec491bbb` brings
the JSON branch through `e0e16fa074`, including translated base64url
round-trip proofs and local parser work lemmas.
Merge `b04e8dbd47` brings in the translated JSON object member
invariants through `aa4c372808`. The standalone JSON specification
build passed with warnings treated as errors.
Merge `d1f929cd9e` brings JSON's number normalization and general
string refinements through `b1a78e6d67`. The standalone JSON
specification build passed again. Merge `c3d88f66cb` brings JSON's
encoder construction proofs, parser totality and member work through
`e8c9f329bf`. The JSON specification build passed after that merge.
JOSE uses the shared general string, insertion, parser totality and
member work lemmas.

Merge `f0f8c6d726` brings the JSON branch through `8368ec14a2`, with
source origins, exact general number spans, and unique indexed meanings.
Merge `ef96623d6a` brings it through `bb93587720`, with mixed literal and
short-escape string chunks and recursive canonical JSON emission. Both
standalone JSON builds passed with warnings treated as errors.

Merges `eb0c14d810` and `79fa1feb43` bring in JSON's Unicode escape
fragment proofs and exact string source reconstruction through `d72badfdcb`.
The translated string source module passed its private Lake build.
Merge `6aedf58076` brings in the bounded string converse through `6eb947f797`.
The full private JSON Lake build passed, including the mixed-string fixture.
Merge `4c6e4d85ed` brings in canonical number completeness through
`b4cbdfddb9`. The private JSON build passed, including the new exact
decimal and delimiter examples.
Merge `259e11b462` brings the JSON branch through `26810230bc`, with
public decoder completeness for canonical scalar roots and a translated
string-root witness.
Merge `26ab688010` brings the JSON branch through `7464074d26`, including
general number scanner completeness, scalar round trips, member comparison
work on refusals, and the source-order token grammar. The canonical
decoder also refines the original UTF-8 wire grammar.
Merge `5b305c3f88` brings JSON through `6d2d2136bf`, adding general UTF-8
wire soundness, recursive bounds for the indexed value, and scalar root
wire-to-index agreement.
Merge `0dbe5c283d` brings JSON through `cf729801b7`, connecting arbitrary
successful container decodes to the independent source-order grammar.
Merge `c3427dd4a0` brings JSON through `8bd6b561dc`, proving completeness
of general-mode decoding for the entire independent bounded wire grammar.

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
- This continuation added translated work bounds for the base64url decoder
  and member lookup, proved escaped string comparison and copying, and
  checked the JWT claims projection at the verification entry point. Six
  JOSE and nine shared JSON Rust tests passed, along with strict JOSE
  Clippy, rustfmt, Cargo docs, Aeneas generation and its check. Standalone
  `lake build --wfail` passed. The main gate passed both JOSE packages and
  reported empty axiom lists in `verify-runs/1795024324708516257.json` under
  `proto-jose-target`. The record identifies the assigned SDK worktree
  and its private Aeneas library.
- The next continuation used the shared translated parser's node bound to
  prove that the JOSE object entry point succeeds exactly for a successful
  shared decode with an object root. A successful snapshot retains the
  original input and limits at the shared boundary and copies every
  occupied node into fixed storage. Its own work is at most one full
  array initialization plus one loop check per occupied node.
- The protected-header checker now has a theorem over the concrete indexed
  adapter. It covers exactly the ASCII queries used by the checker, with
  premises for the root's sibling chain and its decoded names and string
  values. The existing generic header theorem retains its statement.
- The concrete claim parser uses only ASCII field queries. It derives the
  registered claim spans and the audience's string-array shape from the
  index. The JWS and JWT entry point proofs accept those narrower results
  as premises. The JWK decoder uses the same ASCII index agreement and
  the concrete key-string copy proof.
- The reverse-table base64url decoder uses the shared proof for the four
  alphabet lookups and their writes. JOSE retains the prior group, tail,
  compact acceptance, round-trip and work theorem statements.
- The shared JSON general string reader now establishes JOSE's decoded UTF-8
  witness for every successful scalar form. This includes literal UTF-8,
  short escapes, ASCII and non-ASCII `\u` escapes, and surrogate pairs.
  An occupied shared member chain transfers to the JOSE snapshot with the
  same indices, links and decoded names.
- Commit `da5f583d07` passed the standalone JSON and JOSE Lake builds with
  `--wfail`, all six JOSE and nine JSON Rust tests, strict Clippy, rustfmt,
  Cargo doc, forced JOSE Aeneas regeneration and the Aeneas check. Gate
  record `proto-jose-target/verify-runs/1795026455938116450.json` names this
  worktree and its private Aeneas checkout. Both JOSE packages passed with
  empty theorem and translation axiom lists. The gate recorded the generated
  workspace lockfile delta. The handoff restores that out-of-scope file.
- This continuation proved that successful translated parsing retains the
  exact lexer reads for every occupied String and Number span and for every
  object member name. Each nonroot node has an earlier occupied container
  parent. The JOSE snapshot transfers these witnesses and obtains exact
  UTF-8 for string values and member names, including Unicode escapes.
  The standalone JOSE build with `--wfail`, six JOSE and nine JSON Rust
  tests, strict Clippy, rustfmt, Cargo doc, Aeneas generation and its check
  passed. The main gate selected the JOSE codec package and passed with
  empty theorem and translation axiom lists. Its record
  `proto-jose-target/verify-runs/1795027398125645329.json` identifies the
  assigned worktree and private Aeneas checkout.
- Merge `d9bdc8dfde` brings the JSON number scanner and parser progress
  through `4c7dd4917c`. Merge `4df42a1183` brings the JSON member splice
  and fallback-search work proofs through `2af05d4de3`. Merge `7c18297363`
  brings the JSON decimal endpoint proofs and their verification report
  through `0aa04649b7`.
- The successful JSON trace now proves disjoint member-name spans in
  source order. JOSE lookup over a complete chain uses the resulting
  linear source-byte bound. The shared ordered-name witness also implies
  distinct names after the UTF-8 projection. The numeric proof recovers
  the exact rational with the sign, digits and exponent from each occupied
  number span. The registered-claim theorem combines that result and the
  string witnesses with complete object and array chains. The JWK decoder
  uses the same snapshot witnesses for names and key strings.
- The standalone JSON and full JOSE Lake builds passed with `--wfail`.
  All six JOSE and nine JSON Rust tests, strict JOSE Clippy, rustfmt, Cargo
  doc, Aeneas generation and its check passed. The gate selected both JOSE
  packages and recorded empty theorem and translation axiom lists in
  `proto-jose-target/verify-runs/1795028600541641715.json`. The record names
  the assigned worktree and its private Aeneas checkout.
- The last proof checks the converse JWK path. A successful copy returns
  the exact unescaped ASCII spelling. A successful key decode implies
  that spelling is canonical base64url for its returned 32 octets. The
  entry-point theorem combines this with the required object fields and
  the earlier completeness result. Full JOSE and standalone JSON Lake
  builds passed with `--wfail`. Both JOSE packages passed the translation
  and Lean gate with empty theorem and translation axiom lists in
  `proto-jose-target/verify-runs/1795029030407375389.json`. The gate names
  the assigned worktree and private Aeneas checkout.
- The translated JSON parser now derives its complete child chains from
  root initialization, successful splices, and closes. Every chain
  accounts for exactly the occupied nodes with that parent. Object names
  are strictly ordered after unescaping, and array child slots are in
  parse order. The JOSE snapshot derives its own root and array witnesses.
  Header checking, claims projection, and JWK acceptance use those
  witnesses directly. JWS verification checks the parsed protected
  header and asks core's contract about the original signing prefix.
- The translated general JSON decoder and JOSE object adapter return on
  every input and configuration. The shared proof connects the cursor
  and occupied index invariants with each concrete lexer,
  predecessor and splice result. The resulting outer structural count
  includes the final return or refusal. Explicit inner bounds cover
  whitespace, numeric endpoint comparison, successful structural
  member comparisons, JOSE root lookup and array string checks.
- The RFC 7638 model takes the application-selected hash as a parameter.
  The JOSE interface chooses base64url of the SHA-256 digest, as in the
  RFC 8037 example.
- The translated public JWK writer and reader round-trip every public
  key with adequate fixed buffers and JSON limits. The proof follows
  the concrete parser through the emitted 95 bytes, including the 43
  symbolic base64url octets and insertion of `alg` at the head of the
  indexed object.
- All six JOSE and nine JSON Rust tests passed. Strict JOSE Clippy,
  rustfmt, Cargo docs, Aeneas generation and its check passed. The
  standalone JOSE and JSON specification builds passed with
  `lake build --wfail`.
- The gate passed the JOSE codec verification package, the JOSE RFC
  specification and the shared JSON specification. Both theorem and
  translation axiom lists are empty in all three packages. Record
  `proto-jose-target/verify-runs/1795031885069159455.json` identifies
  the assigned SDK worktree and private Aeneas checkout.
- Commit `870f6071a6` adds the RFC compact recipient relation and its
  refinement from typed Ed25519 JWS validation. It also composes the
  translated delimiter and base64url work for all compact decode results,
  including malformed framing and early segment refusals.
- The JOSE snapshot derives the shared parser's unique semantic JSON
  object. Header, JWK, and claim acceptance use that object. Claims retain
  the shared general-mode number's exact rational and the JSON array's
  order. Header acceptance and the complete registered claim projection
  are invariant under shared JSON equivalence, including member
  permutations.
- The composed parser work trace counts initialization slots, structural
  entries, whitespace scans, quoted-name and value scans, number endpoint
  comparisons, and member predecessor work through the final return or
  refusal. The JOSE adapter adds a bounded copy on the successful object
  branch. Scalar rounds cover fixed-size escape and UTF-8 primitives.
- Commit `b95ff2fad8` adds the shared semantic projection and composed
  work proofs. Six JOSE and nine JSON Rust tests, strict JOSE Clippy,
  rustfmt, documentation, benchmark smoke tests, Aeneas generation and
  its check passed. The private JOSE and JSON `lake build --wfail` runs
  passed. Gate record `proto-jose-target/verify-runs/1795034827174240541.json`
  identifies the assigned worktree, commit `b95ff2fad8`, and its private
  Aeneas checkout. The JOSE codec proof package and the JOSE and JSON
  specification packages passed with empty theorem and translation
  axiom lists. The generated Cargo.lock change was restored after the
  gate.
- The JOSE string bridge applies the shared string source proof to the
  actual indexed member names and string values. The consumed slice
  decodes as UTF-8, tokenizes as a single string in the independent JSON
  lexer, and yields the same decoded UTF-8 used by JOSE. All six JOSE and
  nine JSON Rust tests, strict JOSE Clippy, rustfmt, Cargo doc, benchmark
  smoke tests, Aeneas generation and check, and the full private JOSE
  Lake build passed.
- Gate record `proto-jose-target/verify-runs/1795036172690721073.json`
  verifies the JOSE codec proofs at `6d4444c269`. It identifies the
  assigned worktree and private Aeneas library. The selected package
  reports empty theorem and translation axiom lists.
- The JOSE quoted-prefix converse uses the independent bounded JSON lexer
  to construct the translated read and preserve its exact UTF-8 and byte
  remainder. The private JOSE Lake build passed.
- The translated JWS and JWT entry points now have acceptance theorems
  from raw compact wire to the exact returned payload bytes and size.
  They derive the actual compact and JSON stages from a successful
  return, and establish success from the typed interface and core verdict.
  The independent RFC compact recipient relation follows for the supplied
  protected-object refinement. Full private JOSE and JSON builds passed.
- The translated JWK entry points now have exact acceptance theorems for
  the shared JSON object and key bytes. The public-only decoder coincides
  with the typed decoder on its absent-seed branch. A successful general
  JSON decode determines one semantic object across both entry points.
- The final private JOSE and JSON `lake build --wfail` runs passed. Six
  JOSE and nine shared JSON Rust tests passed, with strict JOSE Clippy,
  rustfmt, Cargo doc, benchmark smoke tests, and Aeneas generation and
  check. Gate record `proto-jose-target/verify-runs/1795036947287025554.json`
  passed at `4c6e4d85ed`, identifies the assigned worktree and its private
  Aeneas library, and reports empty theorem and translation axiom lists.
  Cargo's generated workspace lockfile delta was restored.
- The translated base64url and compact decoders preserve caller buffer
  lengths through early refusals as well as success. Under the caller's
  verifier contract, the JWS and JWT entry points return for all wire
  inputs and limits, preserve the workspace's capacities and configuration,
  and return an in-bounds decoded payload prefix on success.
- The translated ASCII copier returns with its destination capacity intact
  when it encounters non-ASCII input or fills its buffer. Both JWK readers
  return ordinary Rust results on every input and JSON configuration.
  Each JWK key-string copy takes at most 44 loop checks.
- Commit `545a461abd` passed the full private JOSE and JSON
  `lake build --wfail` runs. All six JOSE and nine JSON Rust tests passed,
  along with strict JOSE Clippy, rustfmt, Cargo docs, benchmark smoke tests,
  forced Aeneas generation and the forced generated-file check.
  Gate record `proto-jose-target/verify-runs/1795040058765423183.json`
  passed for the JOSE translation and proofs. Record
  `proto-jose-target/verify-runs/1795040102828594606.json` also checks
  the JOSE and JSON RFC specification packages. Both records identify
  the assigned worktree, commit `545a461abd`, and its private Aeneas
  checkout. All selected packages report empty theorem and translation
  axiom lists. Cargo's generated workspace lockfile delta was restored.
- The JOSE numeric converse applies the shared general number scanner
  theorem to an independently parsed lexeme and its delimiter. The scanner
  reaches the same endpoint and the JOSE projection gives its exact
  NumericDate rational. Successful JOSE snapshots also supply the
  independent structural derivation over the observed source-order tokens.
- Commit `c70f40a199` passed the full private JSON and JOSE
  `lake build --wfail` builds. The six JOSE and nine JSON Rust tests,
  Clippy, rustfmt, Cargo docs, benchmark smoke tests, forced Aeneas
  generation and the forced check passed again. Main gate record
  `proto-jose-target/verify-runs/1795040333714579875.json` verifies that
  commit in the assigned worktree with its private Aeneas library.
  The JOSE codec and both RFC specification packages pass with empty
  theorem and translation axiom lists. Cargo's generated lockfile delta
  was restored.
- The JOSE object snapshot now gives a unique source-order object from
  the independent lexer and grammar on the original bytes, plus recursive
  bounds on the indexed semantic tree. The JWT verification result has
  an exact span postcondition for all seven returned claim fields, with
  no span for an absent member. The RFC direct recipient relation requires
  compact validation, the `cty` dispatch rule, claims parsing and duplicate
  resolution, and the StringOrURI, audience and clock checks.
- The private JOSE and JSON `lake build --wfail` runs passed. Eight JOSE
  and nine JSON Rust tests, strict JOSE Clippy, rustfmt, Cargo doc, and
  benchmark smoke tests passed. Forced JOSE Aeneas generation and its
  generated-file check passed. Gate record
  `proto-jose-target/verify-runs/1795041470974020175.json` names commit
  `2ae5cbb318` in the assigned worktree, selects the private Aeneas
  checkout, and passes the JOSE codec and both RFC packages with empty
  theorem and translation axiom lists.
- The translated JWK reader and thumbprint writer now compose. Starting
  from a successful read of either public or private key material, the
  theorem identifies the shared JSON object, the exact 79-byte RFC 7638
  preimage, the reference SHA-256 digest, and the 43-byte encoded result.
  The RFC vector checks that the public and private forms give the same
  digest. The benchmark now measures JWT verification with the SDK
  Ed25519 implementation as well as compact encode and decode.
- Eight JOSE and nine JSON Rust tests passed. Strict JOSE Clippy,
  rustfmt, documentation, all three benchmark smoke tests, and forced
  Aeneas generation and check passed. Standalone JOSE and JSON builds
  both passed with `lake build --wfail`.
- Gate records `proto-jose-target/verify-runs/1795042689436355715.json`
  and `proto-jose-target/verify-runs/1795042744827693937.json` identify
  the assigned worktree, commit `c46588a206`, and the private Aeneas
  checkout. The codec rebuilt in the first run. The second run selected
  the codec and both RFC packages, and all selected packages report empty
  theorem and translation axiom lists. Cargo's generated workspace
  lockfile delta was restored after the gate.
- The shared recursive wire proof now supplies the independent protected
  JWS header, registered JWT claims and Ed25519 OKP key fields. In the
  direct signed JWT theorem, only dispatch and recipient claims policy
  remain application inputs. The Lean examples prove the explicit type
  of the actual escaped OpenSSL header and refusal of an escaped duplicate
  claim. The private JOSE and JSON `lake build --wfail` runs passed. Eight
  JOSE and nine JSON Rust tests, strict JOSE Clippy, rustfmt, Cargo docs,
  benchmark smoke tests, and forced Aeneas generation and check passed.
- Main gate record `proto-jose-target/verify-runs/1795044417674243392.json`
  verifies `5c9301d61c` in the assigned SDK worktree with its private
  Aeneas library. The JOSE codec and both RFC specification packages
  passed with empty theorem and translation axiom lists. Cargo's generated
  workspace lockfile delta was restored after the gate.
- The complete JSON proof extends JOSE's wire refinement to exact
  acceptance for compact JWS, signed JWT and both JWK readers. From the
  independent bounded grammar, the translated routines return the same
  payload or key bytes. The source header determines one decoded `typ`,
  and the signed fixture's escaped header now exercises the translated
  object reader and protected-header checker.
- Eight JOSE and nine JSON Rust tests, strict JOSE Clippy, rustfmt, Cargo
  docs, benchmark smoke tests, and forced translation generation and
  comparison passed. Both standalone JSON and JOSE builds passed with
  `lake build --wfail` and the sourced private Aeneas library.
- Gate record `proto-jose-target/verify-runs/1795046603752338945.json`
  verifies `938e13037a` in the assigned worktree with its private Aeneas
  library. The JOSE codec and both RFC specification packages passed
  with empty theorem and translation axiom lists. Cargo's generated
  workspace lockfile delta was restored after the gate.

## Continuation commits

| Commit | Change |
| --- | --- |
| `5b305c3f88` | Merge the shared JSON wire grammar and indexed bounds. |
| `73837b36fe` | Exercise signed duplicate claims, header spelling, and algorithm refusals. |
| `2ae5cbb318` | Verify original JSON wire objects, exact JWT claim spans, and direct RFC validation. |
| `89aaa148b4` | Verify the exact canonical hash input and thumbprint of a successfully decoded JWK. |
| `c46588a206` | Benchmark signed JWT verification with the SDK Ed25519 implementation. |
| `0dbe5c283d` | Merge the shared recursive JSON wire and index agreement. |
| `5c9301d61c` | Derive JWS, JWT and JWK refinement from the independent JSON wire grammar. |
| `c3427dd4a0` | Merge the shared JSON decoder completeness proofs. |
| `938e13037a` | Characterize translated JOSE acceptance over the complete bounded wire grammar. |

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
| `JoseProtoSpec.thumbprint_input_uses_public_members`, `JoseCodec.shared_decoded_jwk_thumbprint` | A successful translated public or private JWK decode yields a shared semantic JSON object. The translated thumbprint uses exactly that object's canonical public members as the SHA-256 input and gives the specified base64url result under the hash contract. |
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
| `JoseAsciiAgreement.translated_non_ascii_spelling`, `DecodedSpelling.compares`, `JoseIndexedAgreement.MemberNames.of_decoded` | A raw non-ASCII literal or escape after an ASCII prefix defeats comparison. With a decoded string witness, the translated comparison and member names agree with byte equality for ASCII queries. |
| `JoseAsciiAgreement.translated_copy_ascii`, `JoseIndexedAgreement.translated_copy_string` | Given a valid ASCII string spelling and sufficient capacity, the translated buffer copy writes exactly the unescaped text and preserves the unused suffix. The indexed entry point obtains that interior from the recorded span. |
| `JoseCodec.translated_object_of_json` | If the shared JSON decoder returns a bounded document with an object root, JOSE's translated parser preserves the node count and every occupied node, including its spans and links. |
| `JoseCodec.translated_verify_jwt_claims` | After successful JWS verification and an agreed parsed JSON object, the translated JWT entry point with that payload length succeeds exactly for the registered claim grammar. |
| `JoseCodec.shared_decode_groups_work`, `shared_decode_work`, `shared_jose_decode_work` | Complete base64url groups advance by one group or return an error. All input and output slices enter at most `input_bytes / 4 + 2` group-loop and tail checks, including early refusal. The same bound applies to JOSE's adapter. |
| `JoseIndexedAgreement.translated_member_loop_work`, `translated_member_loop_capacity_work` | Given a complete sibling chain and source spellings, actual member visits and ASCII comparator entries together cost at most `source_bytes + 1` for disjoint name spans, or `capacity * source_bytes + 1` when the spans may overlap. |
| `JoseCodec.translated_json_root`, `translated_json_source`, `translated_object_acceptance`, `translated_object_snapshot` | Successful shared decode gives an occupied root, the configured node bound, and the original source and limits. JOSE succeeds exactly on a decoded object root and retains the node count and occupied slots. |
| `JoseCodec.SnapshotChecks.realizes`, `translated_snapshot_loop_checks`, `translated_snapshot_work`, `translated_object_work` | The copy loop checks the remaining count once per occupied slot from the current cursor, then stops. From cursor one, a nonempty index performs exactly its occupied count in checks. Charging also one unit per initialized array slot gives a bound of twice the configured capacity after JSON decode. |
| `JoseCodec.translated_check_header_of_queries`, `translated_indexed_string_eq`, `translated_indexed_header` | Agreement on the four queried names and two comparison strings suffices for the existing header grammar. Given decoded string spans, root links and unique decoded names, the concrete indexed checker accepts exactly that grammar for an ASCII expected type. |
| `JoseCodec.indexed_ascii_agreement`, `translated_indexed_jwk_copies`, `translated_decode_jwk_of_ascii_agreement` | The concrete index lookup and comparison agree on ASCII queries given name and string witnesses. A known canonical base64url key string copies its exact unescaped bytes, and a JWK in the interface grammar returns its public bytes and optional seed. |
| `JoseCodec.translated_parse_claims_of_ascii_names`, `indexed_claim_shapes`, `translated_indexed_claims` | The translated registered-claim parser compares only ASCII names. Given the indexed value interpretation and complete array links, it returns the original spans exactly for the registered claim shapes. |
| `JoseCodec.translated_verify_jws_of_checked_header`, `translated_verify_jwt_claims_of_projection` | A successful protected-header check routes the original signing bytes to the core verdict. Given successful JWS verification and the payload projection theorem, the translated JWT entry point succeeds exactly for the registered claim shapes. |
| `JoseJsonNames.scalar_spelling_at`, `scanned_name_spelling`, `parsed_name_spelling`, `parsed_name_matches_index` | The translated shared scalar reader agrees with the JOSE byte spelling for every supported scalar form. A successful general string read yields a decoded UTF-8 witness. A name span read this way agrees with the shared index's decoded name. |
| `JoseCodec.snapshot_member_chain` | The translated snapshot preserves the occupied chain supplied by the shared index, including its positions and decoded names. |
| `JoseJsonLexemes.value_read`, `child_name_read`, `link_origins`, `close_origins`, `decoded_origins` | Successful reads record the original scalar and name spans. Child links and container closes retain those origins. In every successfully decoded document, each nonroot node has an earlier occupied container parent that determines whether it has a name. |
| `JoseCodec.ScalarText.unique`, `parsed_quoted_span`, `parsed_span_text`, `snapshot_lexemes`, `snapshot_string_values`, `snapshot_member_name`, `snapshot_header` | A validated quoted span has one UTF-8 text derived from the shared scalar read. Successful JOSE snapshots supply the lexer witnesses, including source bounds, for string values and object member names. Given a complete root chain and its distinct names, the translated header checker accepts exactly the profile header grammar for the expected ASCII type. |
| `JoseJsonNames.nameBytes_injective`, `JoseCodec.span_text_of_scalars`, `snapshot_ordered_names` | A decoded scalar name maps injectively to its UTF-8 bytes. Given the shared chain with names in scalar order, the snapshot's decoded names are distinct. |
| `JoseCodec.snapshot_member_loop_work`, `snapshot_parse_step_bound` | The actual source spans of a complete object member chain are disjoint, so member visits and ASCII comparator entries cost at most the source length plus one. A successful JSON parse makes fewer outer continuations than source bytes. |
| `JoseCodec.translated_numeric_date_source`, `snapshot_numeric_date`, `snapshot_claim_values`, `snapshot_claims` | A successfully scanned number has an exact rational interpretation with the same end offset. A JOSE number handle retains that interpretation. The concrete claim reader accepts exactly the RFC claim shapes over the projected values given complete root and array chains and distinct root names. |
| `JoseCodec.snapshot_member_spans`, `snapshot_jwk_complete` | Given the occupied root chain, the member-name spans and key strings agree with the actual source. A JWK in the interface grammar decodes to the public key bytes and optional seed through the shared base64url decoder. |
| `JoseAsciiAgreement.DecodedSpelling.copy_sound`, `JoseCodec.translated_indexed_jwk_key_sound`, `snapshot_ascii_agreement`, `snapshot_jwk_acceptance` | A successful key-string copy has exactly the decoded text and leaves the unused suffix intact. The translated key reader accepts only the canonical base64url of its 32 output octets. Given the occupied root chain with distinct names, the JWK decoder returns the public bytes and optional seed exactly for the Ed25519 JWK grammar. |
| `JoseJsonLexemes.decoded_index_writes`, `reachable_index_state`, `JoseCodec.JsonChains.link_preserves`, `decoded_complete`, `decoded_object_order`, `decoded_array_order` | The translated parser exposes its actual index writes, including successful prefixes of a run that later refuses. Its complete child lists account for every occupied node with the recorded parent, preserve source insertion order for arrays, and give strictly ordered decoded names for objects. |
| `JsonProtoSpec.Runtime.decode_total`, `JoseCodec.JsonChains.initialized_parse_work`, `decode_returns`, `snapshot_object_returns` | The initialized structural loop finishes or returns a Rust refusal within the unread source length plus one entry. The shared parser and JOSE object adapter return an actual Rust result for every input and configuration. |
| `JoseJsonProgress.skip_loop_work`, `compare_significands_loop_work`, `check_range_comparison_work`, `JoseCodec.snapshot_root_lookup_work`, `snapshot_array_strings_work` | Whitespace costs at most the unread source length plus one check. Binary64 endpoint comparison makes at most 752 loop entries and is skipped away from the endpoints. JOSE root lookup takes at most the source length plus one check and array string validation at most the occupied count plus one. |
| `JsonProtoSpec.Runtime.child_predecessor_cost`, `JoseCodec.JsonChains.snapshot_name_work` | The initial last-member comparison and any fallback cost at most `(capacity + 1) * (string_bytes_max + 1)` rounds. The aggregate member comparison count of a successful snapshot is at most `input_bytes * (min(capacity, object_members_max) + 1) * (string_bytes_max + 1)`. |
| `JoseCodec.snapshot_chains`, `SnapshotRootChildren.unique`, `snapshot_claims_unambiguous`, `snapshot_header_complete`, `snapshot_claims_complete`, `snapshot_jwk_acceptance_complete` | Successful object snapshots supply the root and array chains and the distinct decoded names. The root has a unique traversal and the claims have a unique interpretation across valid array witnesses. The translated header, claim and JWK acceptance proofs require no externally supplied chains or name facts. |
| `JoseCodec.snapshot_verify_jws`, `snapshot_verify_jwt_claims` | Given successful compact decoding and header object parsing, JWS acceptance depends on the exact protected-header checks and core's verdict on the received signing prefix. Given JWS verification and successful payload object parsing, the JWT helper accepts exactly the registered claim shapes. |
| `JoseCodec.emitted_jwk_key_scan` | The translated string scanner consumes exactly the symbolic 43-symbol key produced by the public JWK encoder and stops at its closing quote for every key and adequate string budget. |
| `JoseCodec.translated_public_jwk_roundtrip`, `shared_public_jwk_roundtrip` | The translated writer's initialized 95-byte prefix parses with five node slots, one level of depth, four object members and a 43-byte string limit. The public decoder recovers the original Ed25519 key for every 32-byte key, using the shipped base64url adapter in the second theorem. |
| `JoseProtoSpec.validJws_refines` | Given canonical base64url agreement and the protected-object parsing contract, the typed Ed25519 profile refines RFC compact JWS recipient validation with duplicate refusal. |
| `JoseCodec.translated_split_work`, `shared_compact_decode_work` | On every wire input the translated framing and compact decoder return a Rust result. Delimiter scans make at most `input_bytes + 1` loop checks, and the invoked base64url decoders together make at most `input_bytes / 4 + 6` group and tail checks. |
| `JoseCodec.translated_numeric_date_agreement`, `snapshot_numeric_date_agreement` | The shared general-mode JSON decimal over the exact consumed wire span has the same rational value as the JOSE projection, including number nodes retained by the snapshot. |
| `JoseCodec.snapshot_json_meaning`, `snapshot_json_header`, `snapshot_json_jwk`, `snapshot_json_claims`, `snapshot_json_verify_jws`, `snapshot_json_verify_jwt` | A successful snapshot yields a unique shared indexed object. Translated protected-header, JWK, and JWT checks agree with its projection, including exact dates and ordered audiences. |
| `JoseCodec.header_json_grammar_equivalent`, `claim_json_value_equivalent`, `claims_json_grammar_equivalent`, `read_claims_json_equivalent` | Equivalent shared JSON objects give the same header acceptance and the same registered JWT claim result, preserving decoded audience order. |
| `JoseCodec.JsonChains.literal_read_rounds`, `quoted_rounds`, `scan_number_work`, `parser_string_rounds`, `prefix_rounds`, `value_rounds`, `step_rounds` | Each reachable translated parse operation has a counted, bounded trace, including lexical, capacity, duplicate, and canonical-spelling refusals. |
| `JsonProtoSpec.Runtime.predecessor_work_after_push` | The actual predecessor call after a successful prefix and slot reservation has at most `(min(capacity, object_members_max) + 1) * (string_bytes_max + 1)` scalar rounds and at most `min(capacity, object_members_max) + 1` fallback entries, including refusals. |
| `JoseCodec.JsonChains.json_parse_work`, `decode_with_work`, `snapshot_object_work` | Every input and configuration has a bounded translated parser work trace through the final result. The JSON budget is `capacity + input_bytes + 755 + (input_bytes + 1) * (758 + predecessorBudget)`. The JOSE object adapter adds at most `2 * capacity` snapshot work. |
| `JoseCodec.translated_general_string_utf8`, `snapshot_string_wire`, `snapshot_name_wire` | The actual quoted byte span decodes as UTF-8 and yields one independent JSON string token. Its decoded characters and the source-span projection in any successful JOSE snapshot agree with the shared name reader. |
| `JoseCodec.translated_general_string_ready` | An independently read interoperable string within the decoded-byte budget is accepted by the translated scanner. The JOSE span gives the independent unescaped text and stops at the same remaining bytes. |
| `JoseCodec.shared_typed_jws_acceptance`, `shared_typed_jwt_acceptance` | For a caller-supplied Ed25519 implementation satisfying the core equation and an ASCII expected type, the translated entry points accept exactly the bounded typed compact envelope. They return its decoded payload bytes and byte count. JWT additionally requires the registered claim shapes for its shared semantic object. |
| `JoseCodec.typed_compact_refines` | Given the shared JSON protected-object refinement, typed compact acceptance implies the RFC compact recipient relation with duplicate refusal and the core verdict on the exact signing input. |
| `JoseCodec.decoded_object_members_unique`, `translated_object_of_meaning` | The returned semantic object is unique for the same configuration and source bytes, and supplies the translated JOSE object snapshot. |
| `JoseCodec.shared_typed_jwk_acceptance`, `shared_typed_public_jwk_acceptance` | The public and private JWK decoder accepts exactly the typed OKP grammar for the configured JSON object and returns its exact key material. The public-only decoder has the grammar's absent-seed condition. |
| `JoseCodec.shared_decode_work`, `shared_jose_decode_work`, `shared_compact_decode_work` | The translated segment and compact decoders retain destination capacities for every result, in addition to their group, tail and framing work bounds. |
| `JoseCodec.translated_verify_jws_returns`, `translated_verify_jwt_returns` | Under the core verifier contract, all wire inputs and workspace configurations yield ordinary Rust results. Both caller buffers and JSON settings retain their bounds. Successful payload sizes fit the returned payload buffer. |
| `JoseAsciiAgreement.Spelling.copy_returns`, `JoseCodec.translated_jwk_returns` | The copy preserves destination size and charges at most one loop entry per remaining output slot plus one terminal check, including capacity and non-ASCII errors. The public and private JWK entry points return a Rust result on all input bytes and configurations. |
| `JoseCodec.translated_numeric_date_ready`, `snapshot_document_token_grammar` | At a number boundary, an independent general number lexeme yields the same translated endpoint and exact rational. Every successful JOSE object read supplies an independent structural derivation over the parser's complete source-order token trace. |
| `JoseCodec.snapshot_document_wire_grammar`, `snapshot_rfc_json_text`, `document_tokens_object`, `general_wire_object`, `snapshot_wire_object` | The original bytes of a successful snapshot satisfy the independent UTF-8 lexer and RFC 8259 JSON grammar. The independent source-order derivation is unique and has an object root. |
| `JoseCodec.snapshot_indexed_profile` | The indexed object retained by the snapshot meets the shared node, depth, object-member and decoded string limits recursively. |
| `JoseCodec.translated_parse_claim_spans`, `translated_verify_jwt_claim_spans`, `shared_verified_claim_spans` | Every successful translated JWT returns exactly the corresponding ranges of the seven registered values in its returned payload prefix. An absent member returns no range. The concrete theorem derives its name and array witnesses from the snapshot. |
| `JoseProtoSpec.claims_valid_zero_leeway`, `JoseCodec.typed_jwt_refines` | Zero leeway instantiates the general claim checks. With JSON boundary agreement, direct-content dispatch and those claim checks supplied by the caller, typed JWS and claims acceptance refines the RFC direct signed JWT recipient relation with duplicate refusal. |
| `JoseCodec.WireJsonObject.unique`, `wire_claims_unambiguous` | The original UTF-8 bytes determine a unique source-order JOSE object and a unique registered claims result, including array order. |
| `JoseCodec.decoded_wire_members` | A successful shared JSON object read agrees recursively with the independent value on the original bytes, up to object permutations. The independent value meets the configured profile and has an RFC 8259 reading with the same meaning. |
| `JoseCodec.typed_compact_wire_refines`, `shared_verified_jwt_wire_refines` | Typed compact acceptance supplies the protected object required by RFC 7515. Successful translated JWT verification supplies the actual compact framing, protected object, and claims object. The RFC 7519 direct recipient result requires the application's dispatch and claims checks. |
| `JoseCodec.jwk_json_grammar_equivalent`, `shared_decoded_jwk_wire_refines` | Member permutations preserve typed JWK acceptance. Every successful translated JWK read supplies the RFC 8037 Ed25519 OKP fields from the source object, with the exact public key and optional seed. |
| `JoseCodec.typed_header_iff_wire`, `typed_claims_iff_wire`, `typed_compact_iff_wire` | The indexed header and claims predicates and the typed compact predicate are equivalent to their independent bounded wire counterparts. Recursive JSON agreement preserves the claim values and header checks. |
| `JoseCodec.wire_header_type_unambiguous` | Two checked independent readings of the same protected bytes yield the same decoded `typ`. |
| `JoseCodec.shared_jws_wire_acceptance`, `shared_jwt_wire_acceptance` | Under core's verifier contract and the ASCII token-type interface, the translated calls accept exactly the configured independent compact wire grammar, return the exact decoded payload bytes and length, and require registered claim shapes for JWT. |
| `JoseCodec.shared_jwk_wire_acceptance`, `shared_public_jwk_wire_acceptance` | The translated readers accept exactly the configured independent object grammar and typed OKP fields, and return the exact key bytes. The public-only reader requires an absent seed. |

## Examples

The Lean and Rust fixtures cover a compact JWT signed by OpenSSL with the
RFC 8032 §7.1 test key, an escaped protected member name, all seven
registered claims, a fractional expiry, and the RFC 8037 Appendix A.3
SHA-256 thumbprint. Rejections cover `none`, HMAC, `EdDSA`, missing and
mismatched types, duplicate decoded names, a critical extension, a mistaken
signature, a mixed-type signed audience, compact framing, and invalid
base64url tail bits. The Lean examples include a single-string audience,
string-valued expiration, and expiry at the exact time boundary. The Rust
fixtures also check escaped ASCII key bytes, a non-ASCII extension name,
and refusal of a non-ASCII key value or explicit JWT type.
The merged JSON fixture reads a quoted prefix mixing literal UTF-8, short
escapes, an escaped BMP unit, and a surrogate pair, leaving its comma.
The RFC examples cover a header without `typ`, a key without `alg`,
equivalent short and full media type spellings, and last-occurrence
resolution of a duplicate. The AAuth examples exercise its stricter rules.
The NumericDate examples evaluate `-10.020e-03` to `-501/50000` exactly
and reject both a bare decimal point and a missing exponent digit.
The merged JSON general number root examples verify `-12.50E+01` as
exactly `-125` and `-0.000E+999` as exactly zero.
`openssl_compact_validation` also witnesses the RFC compact recipient
relation using that signed token, the typed protected-header fixture, and
core's Ed25519 verdict on its received signing prefix.
`openssl_direct_signed_jwt_validation` adds the fixed claims object,
audience, URI and clock checks to the same signed fixture. The two RFC
witnesses use explicit byte-to-object fixture relations. The nested-type
example checks a full mixed-case `Application/JwT` content type.
Rust also checks a valid signature over duplicate `exp` names with one
escaped spelling, exact type case and prefix, missing or unsupported JWK
algorithms, and rejection of an unchanged signature over a rewritten
semantically equivalent protected header.
The RFC 8037 thumbprint vector also exercises the translated proof's
public/private composition on the Rust APIs using the SDK SHA-256 adapter.
`openssl_protected_fields_from_wire` independently lexes and parses the
actual signed header, including the escaped `alg` name, and checks the
explicit type. `openssl_protected_header_translated` passes those bytes
through the translated object reader and protected-header checker with
three slots and two members. `wire_duplicate_claim_refused` derives both
occurrences of `exp` from the original bytes and proves duplicate refusal.

## RFC choices

- RFC 9864 §2.2 supplies the fully specified identifier. RFC 8037 Appendix A
  uses the earlier polymorphic identifier.
- RFC 7517 §4.4 permits an absent JWK `alg`. AAuth -11 §11.3.1 requires an
  explicit one and agreement with the key type and curve.
- RFC 7517 §§4.2–4.3 and 4.6–4.9 govern key use, operations and
  certificate metadata. The codec projects OKP key material. The caller
  applies those metadata rules as part of key selection and use.
- RFC 7515 §4.1.9 and RFC 7519 §5.1 allow media-type spelling conventions.
  This explicit-type profile uses the supplied registration spelling.
- RFC 7519 §§5.2 and 7.2 describe nested JWT dispatch via `cty`. The
  direct claims API ignores that declaration. A caller validating nested
  JWTs must dispatch before treating the payload as a claims object.
  The RFC relation recognizes `JWT` and the expanded `application/jwt`
  spelling case-insensitively, following RFC 7515 §4.1.10.
- RFC 7519 §7.2 step 9 repeats a payload decoding step after step 7
  already describes the decoded JWS payload. The direct path decodes
  once, consistent with the example in §3.1 and RFC 7515 §§5.2 and 7.1.
- RFC 7519 §7.2 step 5 delegates header validation to JWS or JWE in
  [the verified erratum](https://www.rfc-editor.org/rfc/inline-errata/rfc7519.html).
  The JWS interface ignores unknown noncritical extension names.
- RFC 7519 §§2 and 4.1 distinguish claim shape and exact decimal time
  semantics. Issuer, subject, audience, URI syntax, dates and replay
  policy are applied by the caller. `ClaimsValid` states the default
  time and audience rules, with RFC 3986 URI syntax as a parameter.
  Sections 4.1.4–4.1.5 describe a small optional clock allowance without a
  numeric limit. `ClaimsValidWithLeeway` takes the selected allowances.
- RFC 4648 §3.5 allows strict checking of unused bits. The shared
  base64url parser selects that rule for the JOSE profile.
- RFC 7515 §§5.2 and 7.1 leave verification with an appropriate key and
  validation of algorithm-specific header values to the selected
  validation operation. `CompactValidation` carries that contract and
  retains the received signing bytes independently of the recipient's
  base64url unused-bit policy.
- RFC 7638 §3.4 leaves the digest function to the application. The RFC
  model takes it as a parameter. The codec uses SHA-256 and emits the
  base64url representation.

## Open

Main's bench-support has Divan allocation reporting. Commit `157fe2040b`
on the lint branch adds `Bench::steady_state()`. The benchmark can enable
that assertion after bench-support lands on the lane's base. SDK main
carries the workspace lockfile entries for JSON and JOSE. This lane's
base lockfile predates them and stays out of scope.

## Benchmark

Divan with the SDK release profile and 50 samples per case on a 221-byte
compact token after the shared reverse-table base64url merge.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Decode | 239.7 ns | 921.8 MB/s | 4,418 |
| Encode | 143.7 ns | 1.537 GB/s | 2,748 |

Divan recorded zero allocations in both cases. The prior decoder used
4,854 instructions on the same fixture. The SDK branch still lacks the
steady-state allocation assertion API.

The latest 50-sample run measured 209.7 ns and 1.053 GB/s for decode, and
90.51 ns and 2.441 GB/s for encode. The instruction counts were 4,418 and
2,748, respectively.

The subsequent run measured 209.7 ns and 1.053 GB/s for decode, and
104.9 ns and 2.105 GB/s for encode. Both retained their instruction counts.

The continuation's 50-sample run measured 119.4 ns and 1.85 GB/s for
decode, and 69.93 ns and 3.16 GB/s for encode. The instruction counts
remained 4,418 and 2,748 respectively. Divan reported no allocation
rows for either operation.

The latest 50-sample run measured 120.6 ns and 1.831 GB/s for decode,
and 68.68 ns and 3.217 GB/s for encode. Divan recorded the same
4,418 and 2,748 instructions per call, with no allocation rows.

The continuation measured 125 ns and 1.767 GB/s for decode and
71.18 ns and 3.104 GB/s for encode over 50 samples. Divan reported
4,418 and 2,748 instructions per call and no allocation rows.

The latest 50-sample run measured 121.9 ns and 1.812 GB/s for decode, and
68.74 ns and 3.214 GB/s for encode. Instruction counts stayed at 4,418 and
2,748 per call, and Divan showed no allocation rows.

The continuation's release benchmark used 50 samples per case on the same
221-byte fixture. The JWT path includes both JSON reads, signature
verification through the SDK's Ed25519 adapter, and claim projection.
Divan showed no allocation rows.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Compact decode | 121.3 ns | 1.821 GB/s | 4,378 |
| Compact encode | 69.31 ns | 3.188 GB/s | 2,754 |
| JWT verification | 29.13 µs | 7.585 MB/s | 492,157 |

The latest 50-sample run on the same fixture measured the following.
Divan showed no allocation rows.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Compact decode | 118.8 ns | 1.86 GB/s | 4,378 |
| Compact encode | 70.56 ns | 3.131 GB/s | 2,754 |
| JWT verification | 31.30 µs | 7.059 MB/s | 492,157 |

The wire completeness continuation used the same 221-byte token and
50 samples per case on x86-64 Linux. Divan showed no allocation rows.

| Operation | Median | Throughput | Instructions per call |
| --- | ---: | ---: | ---: |
| Compact decode | 119.3 ns | 1.851 GB/s | 4,378 |
| Compact encode | 69.93 ns | 3.159 GB/s | 2,754 |
| JWT verification | 27.67 µs | 7.984 MB/s | 492,133 |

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

In the preceding continuation the workstation's user manager was killed at
10:16 local, interrupting scoped Lean jobs. After restarting the failed user
manager, the interrupted checks were rerun with the same private checkout
and memory scopes.

This continuation's standalone JSON probe initially used Lake's `-d`
flag from the repository root. Elan selected global Lean 4.36.0 before
Lake changed directory, and Lake received permission errors on read-only
dependency artifacts. The probe was terminated by its process IDs. From
inside the JSON package, Elan selected the pinned 4.36.0-rc2 toolchain, and
the scoped JSON build passed using the sourced private Aeneas checkout.
