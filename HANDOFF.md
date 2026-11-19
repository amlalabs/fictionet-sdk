# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`f1fecf0200` is merged (round 19, `def3566016`). Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`.
`specs/endtoend/lake-manifest.json` is local and ignored; round 18 moved the
stale one (it lacked main's `protoTcp`) to
`engine-http2-target/endtoend-lake-manifest.json.stale` and Lake wrote a
fresh one on the next `e2e.sh`.

The brief is `crm/ideas/lane-briefs-fable-20261118/http2.md` (Fable,
2026-11-18), with the header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`. The owner's decisions
are in `crm/ideas/lane-decisions-20261118.md`.

## Building

Scripts in the target dir. Each `cd`s into the worktree, sources
`cand6j-env.sh` there, and refuses to run unless `AENEAS_LEAN` is the
private copy `aeneas-private/.fictionet-comp-work__engine-http2/...`:
- `build.sh [lib]`: `lake build --wfail`, log in `lake.log`;
- `check.sh <absolute file> [lines]`: elaborates one file against built
  imports, without writing oleans (build the imports first). Also useful
  for `#eval` of spec functions (`scratch/ClassifyEval.lean`,
  `scratch/OriginEval.lean`);
- `gate.sh aeneas|check|verify`: translation, its check, main's gate;
- `bash e2e.sh` (not executable): the HTTP/2 libraries of
  `specs/endtoend`, log in `e2e.log`. Takes over 10 minutes.

`cargo clippy -p fictionet-engine-http2` without `--no-deps` fails in
`fictionet-core` (34 lints from main, not this lane); run it with
`--no-deps`.

When `cargo xtask aeneas` only says "one or more crate translations
failed", run Aeneas directly for the error list and spans:
`$AENEAS/bin/aeneas -no-source-lines -backend lean -no-progress-bar
-max-recdepth 8192 -dest <scratch dir> <target>/aeneas-llbc/fictionet_engine_http2.llbc
-external-crate fictionet_codec -external-crate fictionet_core
-external-crate fictionet_proto_hpack -external-crate fictionet_proto_huffman
-loops-to-rec`. Shapes it refused this round, all fixed: methods on a
struct holding slices (nested borrows: pass `octets, lengths` as plain
arguments), `break`, two loops with early returns in one function (split
each loop into its own function), returning a call's result from inside a
loop, and `let hit = if flag { a == b } else { c == d }` (Lean gets a
`Prop`; use a `-> bool` helper).

## What exists

Rust, `engines/http2/src`: the engine `Http2<B>`, all storage allocated by
`new`. Inputs: `SendHeaders` (round 16, no theorem yet), `Tick`,
`RttEstimate`, `SettingsTimeout`, `DrainWire`, `DrainEvent`,
`DrainFields`, `DecoderError`, `CompressionFailure`, `Ping`, `EndStream`,
`Closed`, `TunnelConnected`.

New this round, `src/fields.rs`: `classify(octets, lengths, site,
scratch)`, the spec's `Interface.classify` with
`HttpSemantics.sectionValid .http2` (field validity, pseudo-header order
and uniqueness, TE, connection-specific fields, request and response
pseudo-headers, the URI grammar of RFC 3986: scheme, path, authority,
host, IPv4, IPv6, IPvFuture, CONNECT authority), content-length, and the
`originKey` comparison of `:authority` with Host. Decisions:
- A field list is `octets: &[u8]` and `lengths: &[FieldLengths]`: field
  `i` takes `lengths[i].name` octets of name, then `lengths[i].value` of
  value; a length past the end stops there (`Http2EngineClassify.decode`).
  Every pair of slices is a list, so the future `Input::SendHeaders`
  needs no refusal for bad encodings.
- Origin keys are written byte for byte as the spec's `originKey` makes
  them (UTF-8 of `uriString`, hexadecimal IPv6 words (`hexText`, since round 15), `toString` port) into
  caller scratch: per value the normalized authority then its key, at
  most 3 octets per input octet plus 50. The engine allocates
  `3 * queued_output_byte_limit + 128` at `new` when it gains the caller
  (the fields of one `sendHeaders` are at most the output budget, checked
  first, as `localReady`'s `fieldBytes ≤ outputByteLimit`).
- Content-length is `Declared::{Absent, Exactly(u64), Beyond}`; equal
  values compare digit strings without leading zeros, so values past
  2^64 compare exactly. Since round 11 the first value is kept past its
  leading zeros once (`content_length` stores `significant` of it), so
  each later value is scanned once (Astra 1441 HTTP2-H2). Since round 20
  a record keeps `Beyond` (`Stream.declared`/`send_declared` are
  `Declared`), and the spec keeps `capLength n = min n 2^64` (see
  "Round 20").
- `fields_tests.rs`: 50 field lists, each expected result the spec's
  `classify` evaluated in Lean (`scratch/ClassifyEval.lean`).
- Called by `send_headers` since round 16 (`src/send.rs`).

Spec change this round (RFC 3986 section 3.2.3, port = *DIGIT):
`portNumber` (digits only, then `toNat?`) in `originKey` and
`connectAuthorityValid`. Lean's `String.toNat?` reads `_` as a digit
separator, so Host "ex.com:4_43" was the origin of `:authority` "ex.com"
under https (evaluated before and after). No theorem statement changed;
`specs/endtoend` H2 libraries build.

Lean, `engines/http2/verification` (`lake build --wfail` passes, 4506
jobs; no sorry/axiom/native_decide; every `#print axioms` is propext,
Classical.choice, Quot.sound). The classify law, bottom up:
- `Http2EngineClassify` (rounds 8 and 9, plus `classify_response` in
  round 10): field cutting (`decode`, `fieldsOf`, `seg`, `bounds_spec`,
  `decode_at`), `find_spec`, `digits_spec`, `all_hex_spec`,
  `all_valid_spec` (`fields.all_valid o l = ok ((fieldsOf o l).all
  fieldValid)`, classify's first test), `tchar_spec`, `upper_spec`,
  `wsp_spec`, `lower_token_spec`, `value_octets_spec`, `pseudo_spec`,
  `field_valid_spec`, `is_spec`/`row_spec`, `one_spec`/`one_some`
  (`FoundIs` of the spec's `values`), `status_spec` (= `statusOf`),
  `response_spec` (the engine's `response`), and `classify_response`: the
  spec's `classify` on a response site, past the field and section tests
  with `contentLength fs = some length`, is `if responseStatus fs = 0 then
  .malformed else .response (responseStatus fs) length`. So
  `responseStatus`/`statusOf` are tied to `classify` itself.
  Technique: a byte test over all 256 octets is `octet_all` with
  `decide +kernel` on the spec side only; never `decide` through `ascii`
  per octet (rewrite the constant once, `marks_eq`).
- `Http2EngineLength` (round 10): `content_length_spec`: `∃ r,
  fields.content_length o l = ok r ∧ LengthIs r (contentLength (fieldsOf o
  l))`, with `DeclaredIs : Declared → Option Nat → Prop` (`Absent` ↔
  `none`, `Exactly v` ↔ `some v.val`, `Beyond` ↔ `some n` with `2^64 ≤ n`).
  Below it: `num` (the spec's `decimal` fold on engine octets),
  `num_inj` (digit strings without leading zeros are equal exactly when
  their numbers are), `significant_spec`, `same_octets_spec`,
  `same_number_spec`, `declared_spec` (overflow test included),
  `decimal_octets`, `contentLength_eq`.
- `Http2EngineSection` (round 10), against `HttpSemantics` itself on
  `sems o l = (fieldsOf o l).map semanticField` (`semanticField_fieldAt`:
  a field is its two octet ranges): `lower_spec`, `same_spec`
  (`sameName`), `connection_specific_spec`, `pseudo_allowed_spec`,
  `pseudo_sem`, `is_sem`; `all_fields_spec` (a loop over the fields that
  stops at the first failing one decides `all`); `names_allowed_spec`,
  `pseudo_first_spec` (`pseudoOrder false`), `named_spec`,
  `pseudo_unique_spec`, `trim_spec`, `evaluated_spec`,
  `evaluated_one_spec` (`FoundSem` of `evaluatedValues`), `sem_decimal`
  (the shared `decimal` = the H2 spec's), `statusOf_parse`,
  `response_pseudo_spec`, `te_members_spec`/`membersOk` (`List.splitOn`
  at commas), `te_valid_spec`, `fieldValid_received` (`fieldValid` implies
  `receivedField .http2`), `sectionFields_eq`, `section_valid_response`,
  `section_valid_trailers`, and `section_valid_request` (reduces the
  request site to `request_pseudo`, not yet proved).
  `te_*` and `section_valid_*` take `hmax : o.val.length < Usize.max`:
  `te_members` computes `stop + 1`; every Rust slice of octets is at most
  `isize::MAX` long, and the engine's field storage is far below that, so
  `sendHeaders` discharges it from its budgets.
- `Http2EngineClassifySpec` (round 10): `ClassifiedIs : Classified →
  Fields → Prop` (same constructor and status, content-length by
  `DeclaredIs`); `classify_response_spec` and `classify_trailers_spec`:
  for `sectionSite c sending id promise = .response` (resp. `.trailers`),
  `fields.classify o l .Response scratch = ok (r, scratch)` with
  `ClassifiedIs r (Interface.classify c sending id promise (fieldsOf o
  l))`. The request site is what remains of the classify law.
- `check.sh` on `Http2EngineSection` takes about 40 s.
- Everything else as in round 9: `Http2EngineView` (`Represents`, with
  `FiniteNormal` and `outputBytesRoom`), `Http2EngineStep`
  (`StepRefines`, `of_taken`, the always-taken steps), `Edit`, `Local`
  (`of_local`, `tunnel_steps`, `end_steps`, `closed_steps`), `Ping`
  (`ping_steps`, `proved_steps : Proved i → StepRefines bytes i`, every
  input but `SendHeaders`, since round 16), `Run`
  (`run0`, `run_refused`, `run_room` with `pingClosed`), `Unique`
  (`Represents.unique`, `view`, `view_eq`), `Steps`/`Drains`/`Fail`/
  `Fits`/`Find`/`Sweep`/`Table`/`Arena`/`Starts`/`Codec`.

## Round 20

Round 19 was stopped before its handoff. Its commits, kept: `a62775cd5a`
(Rust: `send_headers` classifies and stores `&octets[..end]`; Lean:
`Represents.scratchRoom`, `Http2EngineSendSite.lean` with `lookup_at_spec`,
`send_site_spec`, `classify_send_spec` with the scratch, octet and budget
hypotheses discharged from `Represents`), `f55918ff14`
(`Http2EngineSendPlan.lean`: `planS`/`storeS`, `sendHeaders_plan`,
`plan_spec`), and the merge of main `f1fecf0200` (`def3566016`).

### Fable check of round 18: `sendBeyond` narrowed the domain

Finding: the `.sendHeaders` clause of `Input.supported` (`sendBeyond`)
took local HEADERS that keep a declared content-length of 2^64 or more out
of the supported domain, labelled "owner decision 1", while the decision
text names only the clock. Confirmed. Fable's first fix needs the owner;
its second ("store `Beyond`, the spec as before") cannot work as written:
`Beyond` stands for every value at or past 2^64, so with the spec keeping
the exact number in `sendDeclared` no relation is unique
(`Represents.unique`, needed for `view`). Fixed in this round's first
commit, the other way decision 1 allows ("clocks and counters may move to
machine integers ... HTTP/2"), which also serves received HEADERS (Astra
1441 HTTP2-H1 fix (b)):
- Spec: `capLength n = min n (2^64)`; `Sized`, `SemanticHeaders` (received)
  and `SendHeaders` keep `length.map capLength` (and the seven proof copies
  of those bodies in `Http2EngineSpec/*.lean`). `sendBeyond` and the
  `.sendHeaders` clause are deleted: `Input.supported` is again exactly as
  before `c54f1de6a4` (clock and round-trip estimate only), so every local
  HEADERS is inside the domain. New `length_capped`: `Length (d.map
  capLength) r b last = Length d r b last` whenever `r + b < 2^64`, so
  every `Length` test the spec makes agrees with the uncapped length while
  the 64-bit content counters do not overflow (the run hypothesis of
  decision 1, as the owner stated it). The exact value is still read where
  the RFC reads it: a HEADERS that ends its message must declare zero
  (`send`'s `length.any (· != 0)`, `Sized`'s `n != 0`).
- Rust: `Stream.declared`/`send_declared` are `fields::Declared` (the
  value-plus-flag pairs are gone); `stored_length` keeps `Beyond` on a
  message that goes on and refuses it on one that ends; `length_ok`
  reads `Beyond` as `!last` (a 64-bit count never reaches 2^64).
  `send_tests::a_declared_length_is_kept` now sends the 2^64 request
  without END_STREAM (taken, `Beyond` kept) and checks that trailers
  ending it are refused with the state unchanged.
- Lean: `keptLength` (View: `Beyond` is `some 2^64`), `present_spec`,
  `is_default_spec` re-proved; `Http2EngineSendPlan`: `PlanIs` has no
  domain flag, `keptLength_declared` (`DeclaredIs d n → keptLength d =
  n.map capLength`), `stored_length_spec` and `plan_spec` restated: the
  engine's `plan` refuses exactly when `planS` sends nothing and otherwise
  plans the spec's frame and keeping. This is the "refuses exactly when"
  half Fable asked of `send_headers_steps`, now with no domain case.
- No theorem statement was weakened. Theorems that took `inside :
  i.supported s = true` (`of_local`, `ready_fitting_accepted`) now cover
  every local HEADERS again.
- For Fable: whether the capped record (`capLength`) is acceptable as the
  decision-1 form. It changes what the spec state stores, not what any
  `Length` test answers below 2^64.

### Astra (`rebuild-engine-http2.md`), sections without a verdict

Review 2107:
- HTTP2-H1, part 1 (classify the whole backing slice): confirmed; already
  fixed in round 19 (`a62775cd5a`, `&octets[..end]`, `fieldsOf_cut`).
- HTTP2-H1, part 2 (late refusal: `origin_key` writes scratch before the
  first Host): confirmed; it is the scratch issue of round 18 (below).
  Deferring the first `origin_key` to the first Host would make the
  no-Host refusals exact and save the scratch writes of most requests, but
  not the general case. Waiting on the coordinator/Fable ruling; if the
  ruling is the reviewer's read-only cursor, the deferral is subsumed.
- HTTP2-H2 (the lane's private `src/hpack.rs` duplicates main's
  `protocols/hpack` decoder, which has `Limits::wide()` and
  `HpackRefines.decode_spec`): confirmed (`decoder.rs:62,228,311`,
  `Decode.lean:118`). Open; it is the step-7 decoder law, now a migration:
  wrap `decoder::Decoder` as the reviewer sketches, instantiate
  `decode_spec`, delete `src/hpack.rs` and its Lean, re-prove `starts` over
  the new state. Owner rule (19:40) makes it a must-fix; it does not block
  the send side.
- HTTP2-H3 (private ASCII fold, `tchar`, host grammar, hex digit): confirmed
  (`codec/src/ascii.rs:24,58`, `core/src/domain_names.rs:5,589`). Open:
  each swap needs its bridge lemma (`tchar_spec`, `lower_spec`,
  `put_hex_spec`, `host_spec` against main's proofs) and the host grammars
  must first be shown equal on the same segment. Do it with H2, before
  receive.
- HTTP2-H3 19:07 follow-up and HTTP2-H4 (the domain guard excluded the
  2^64 request): confirmed, fixed by the Fable fix above (no domain guard).
  Rejected in part: the reviewer's wide-digit storage. A content-length's
  digits are bounded only by the output budget per HEADERS, for every live
  stream, so no storage fixed at `new` holds them (round 15). Its
  discriminating trace (2^64 versus 2^64 + 1 differ by one after one
  octet) is observable only after 2^64 content octets, past the 64-bit
  counters; below that `length_capped` shows the two agree.
- CROSS-H1 (codec `Uint::run`) and CROSS-H2 (`ring_slot` in core): confirmed
  as main's codec/core work, outside this lane's files; the HTTP/2 ring
  adopts `ring_slot` when core has it.
- HTTP/3 board request (move `octets.rs`'s arena and
  `Http2EngineArena.lean` to core): noted, outside this lane's files
  (core); for the coordinator to route. The arena API is stable.

### Toward `send_headers_steps` (step 3.4)

`Http2EngineSendAllowed.lean` (new): `headers_transition_spec`
(`headers_transition` is `Transition (state st) .send (.headers last)`,
`TransIs`: none exactly when the spec does not accept),
`interim_transition`, `sequence_allowed_spec` (`SequenceAllowed`),
`length_ok_spec` (`Length (keptLength d) sent 0 last`, `Beyond`
included), `room_spec` (`Room`).

Still open from round 18: the scratch issue (the refused exits after
`classify` change scratch, so `x' = x` fails). No ruling reached this
round; not weakened. The accept side does not depend on it.

Rule slip this round, nothing in the repo: one `python3 -I -` with an
empty heredoc; it ran nothing.

Checks at the round tip: `lake build --wfail` (4643 jobs; every new axiom
list within propext, Classical.choice, Quot.sound; no sorry/axiom/
native_decide), cargo test (43 unit + 8 RFC 7541), clippy `--all-targets
--no-deps -D warnings`, fmt, `cargo xtask aeneas` then `--check`
(unchanged), `specs/endtoend` H2 libraries (the spec changed). Main's gate
passed at `27322e7744` (record `verify-runs/1795072289481533333.json`, this
worktree): every translation, `engines/http2/verification`, `specs/agreement`,
`specs/endtoend`, `specs/tracecheck`.

No input was added to the proved list: the Fable finding came first and
its fix took a spec change, a Rust record change, and re-proofs.


## Round 18

Main `5a98eb194c` merged (`d94a608f80`): no conflict but HANDOFF.md
(deleted in main, kept here). The HPACK decoder spec now lives in
`protocols/hpack` (`Http2EngineSpec/Hpack.lean` imports it).

Fable check of round 17, one finding (no proved step queues a HEADERS, so
the new HEADERS cases of `Represents.wire`, `drain_wire_refines` and
`fail_spec` hold only for states no proved run reaches; `Proved
(.SendHeaders ..) = False` unchanged): confirmed, still open; it closes
only with `send_headers_steps` (step 3.4). Done toward it this round, in the
fix's order:
- `WireFields::push`'s whole spec. `byte_place_spec`, `byte_push_spec`
  (`Http2EngineStarts`: `ByteRing::push` appends `d` after the queue,
  around the end of storage, both `copy_from_slice` runs; storage size and
  head kept), `wire_fields_push_spec` (`Http2EngineSendFields`: the field
  ring gains `C` with `C.map pairOf = cutsOf ...`, the octet ring gains
  `o.val.take e` where `e = stopOf ...`; room is the two hypotheses
  `fs.length + l.length ≤ slots` and `os.length + e ≤ bytes`, which 3.4
  discharges from `wireFieldsRoom`, `carried_le_wireOctets` and `fits`).
  `Drains.octets_pop_spec` now uses `byte_place_spec` (one proof of
  `place`).
- `fieldBytes_fieldsOf_input`: `fieldBytes (fieldsOf o l) = stopOf ... + 32
  * l.length`, what `send_headers` computes first.
- The Beyond content-length decision (blocker of 3.4), under owner decision
  1 (approved; "the engine refuses any input that would leave the domain"):
  spec `sendBeyond` and the clause `.sendHeaders id _ fs => !sendBeyond
  s.engine id (classify s.engine true id false fs)` in `Input.supported`
  (`Http2EngineSpec.lean`, the Interface's domain, not the RFC model). It is
  true exactly when `SendHeaders` would keep a declared length of 2^64 or
  more in `sendDeclared` (a request, or a final response with content that
  is not a tunnel), which is past the 64-bit `sentContent` counter; RFC
  9110 section 8.6 asks recipients to guard the same overflow. The Rust
  already refuses exactly these (`stored_length`); no Rust change. Two spec
  examples gained `Input.supported, sendBeyond` in their `simp only`.
  Received HEADERS (step 4) still need the saturating form (Astra 1441
  HTTP2-H1, fix (b)), since a received frame cannot be refused.
- Rust, `send_headers`' first test (`src/send.rs`): the sum `end + 32 *
  count` was formed before it was known to be in the budget; with a slice
  near 2^64 octets (the Aeneas model bounds slices by `Usize.max`, not
  `isize::MAX`) it could overflow. Now `output_bytes - 32 * count` (count
  already checked) is compared with `end`, and the sum is formed after.
- `Http2EngineSend.lean` (new): `dead_ready`, `over_ready`, and
  `early_refused`: when `fieldBytes` is past `outputByteLimit`, or the
  connection failed or its transport closed, `send_headers x .. = ok
  (false, x)` and `∀ o, admitted o a (input ..) = false`. These are the
  first three of the five refusal exits.

New statement-level issue, found writing 3.4, for the coordinator and
Fable: the other refusal exits (`plan`, `allowed`, `headers_fit`) come
after `fields::classify`, which writes `scratch` (origin keys). The
translation returns `{ x with scratch := v }` there, so `StepRefines`'s
refused conjunct `x' = x` cannot hold for them as stated. Not weakened
here. Options: (a) state the refusal as equal to `x` but for the contents
of `scratch` (its length kept); that changes the shared `StepRefines` and
needs Fable's ruling that it is not a weakening (no relation reads scratch
contents; it is workspace); (b) take the scratch out of `Http2`: the caller
passes it with the input, so the engine state is unchanged on every
refusal (changes the input API, and "all storage allocated by `new`");
(c) classify into scratch only after the checks that do not need the
classification, which does not remove the problem (`plan` needs it).
Decide before the refused side of 3.4 is finished.

Astra (`reviews-62b/findings/rebuild-engine-http2.md`), sections without a
verdict before this round:
- 1907 HTTP2-H1 (an accepted head searches the stream table four times):
  confirmed (`send_site` and `send_headers` each `lookup`, `headers_fit`
  and `accept_headers` each `find`). Fixed: `send_headers` calls `find`
  once and passes the `Place` (`Streams::stored`, `Http2::lookup_at`;
  `lookup` is `lookup_at (find id)`; `Streams::get` deleted, `Place` is
  `Copy`). `accept_headers`' `None => return` on a full table stays; 3.4
  must prove it unreachable on an admitted state (the reviewer's point:
  `fits` counted the new record, so a slot is free).
- 1907 CROSS-H1 (must-fix to measure: first client HEADERS, then HEADERS on
  a populated connection, drain included, against h2/nghttp2 on the same
  field list, classification separate from HPACK and wire I/O): confirmed
  as a measurement owed; not done this round (open, with the owner's 18:55
  performance request).
- 1907 CROSS-H2 (`Pulls.append_runs` for adapter prefixes): direction for
  step 7/8's `Source` proof of the wire queue; no change now.
- Strict lints (`[lints] workspace = true`, now that main carries
  `rebuild/lints`): not due. CONTRIBUTING.md ("Lints") exempts "a crate
  under `engines/` whose refinement proof is in progress" until its top
  theorem is proved. A trial run counted 578 lint errors in the library,
  most of them Aeneas exceptions (`needless_bitwise_bool`) or docs.

Checks at `c54f1de6a4`: `lake build --wfail` of the package (4640 jobs; new
theorems' axioms propext, Classical.choice, Quot.sound), cargo test (43
unit + 8 RFC 7541), clippy `--all-targets --no-deps -D warnings`, fmt,
`cargo xtask aeneas --check`, `specs/endtoend`'s H2 libraries (6706 jobs;
the spec changed). Main's gate completed and passed for the first time
here: record `verify-runs/1795063565114283680.json` (commit `c54f1de6a4`,
this worktree): every translation, `engines/http2/verification`,
`specs/agreement`, `specs/endtoend`, `specs/tracecheck` build.

Rule slips this round, nothing in the repo: one `python3 -` with empty
input, and one empty heredoc to `/dev/null`; neither ran anything.

No input was added to the proved list: Fable's finding comes first and its
fix is `send_headers_steps`; this round did its prerequisites (the push
spec, the Beyond domain, the budget refusals) and found the scratch issue
above, which the refused side waits on.

## Round 17

Fable check of round 16, three findings (all from `SendHeaders` landing in
Rust before its proof):
1. `proved_steps (hi : Proved i)` replaced `step_refines : ∀ i` (weakening):
   confirmed, open. It closes only with `send_headers_steps` (step 3.4),
   which then restores `step_refines` over every input and deletes `Proved`.
   This round did the relation it stands on (3.3) and the stored-list lemma.
2. `lengthsAgree (.Headers ..) = False` and `Represents.wireFields` (empty
   storage) pinned the relation so no state queueing HEADERS was
   represented: fixed in `bc61b5bdde`. `Represents.wire` is now `∃ ws os fs,
   RingHolds x.wire ws ∧ OctetsHold x.wire_fields.octets os ∧ RingHolds
   x.wire_fields.fields fs ∧ a.wire = transmissionsOf bytes x.role ws os fs ∧
   wireCarried ws = (os.length, fs.length) ∧ WireAgrees bytes ws fs`, the
   `events` pattern. `lengthsAgree bytes fs (.Headers _ _ n b)` = `n ≤
   fs.length ∧ b = fieldOctets (fs.take n) + 32 n` (count and octets match
   the stored run). `wireFields` is deleted; `wireFieldsRoom` records the
   storage sizes `new` allocates (`output_bytes` octets, `output_bytes / 32`
   lengths). The four pinned lemmas are restated, not kept:
   - `carried_spec` returns `carriedW t` (the real count), `release_zero` is
     deleted, `wire_release_spec` pops what the head carries, and
     `drain_wire_refines` releases it;
   - `fields_before_spec` = `wireCarried (ws.take keep)`; `keep_empty` and
     `byte_keep_empty` are deleted for `keep_spec`/`byte_keep_spec`, and
     `fail_spec` keeps the field storage of the kept prefix
     (`transmissionsOf_take`).
   Starts, Ping, Fits, Sweep, Unique re-proved. New file
   `Http2EngineWire.lean` (append, prefix, length, `wire_bytes`: the spec's
   `transmissionBytes` sum is the engine's `wireOctets`).
3. `transmission`'s `.Headers id last _ _ => .headers id.val last []`: fixed
   with 2: a HEADERS is `.headers id.val last (fieldsOf (fs.take n) os)`, its
   stored list. `9edfc0dc3e` adds `Http2EngineSendFields.lean`:
   `stored_fieldsOf`: the lengths `WireFields::push` stores (`cutsOf`), read
   from `octets[..stopOf]`, are `Http2EngineClassify.fieldsOf octets
   lengths`, the list `Http2EngineSteps.input` gives the spec;
   `end_spec` (`fields::end` = `stopOf`) and `push_loop_spec` (the lengths
   loop appends exactly `cutsOf`). Remaining for `WireFields::push`: a
   `ByteRing::push` spec (two `copy_from_slice` runs around the wrap; Aeneas
   has `Vec.index_mut_Range_spec`, `Vec.index_mut_RangeTo_spec`,
   `copy_from_slice.step_spec`).

Astra: `rebuild-engine-http2.md` has no new finding section since 1709
(verdicts in round 15). Two owner requests were added at 18:50 and 18:55:
- Differential tests: RFC 7541 Appendix C (C.2 to C.6) ported as
  `tests/rfc7541_examples.rs`, all 8 pass against `hpack::Table::decode`
  (decoded list, never-indexed flag, dynamic table entries and size). No
  (a)/(b) rows. h2spec (RFC 9113 cases) and the h2 crate's tests drive
  received frames and a client/server API; the engine has no
  `Input::Receive` and no frame reader yet (steps 4 and 7), so none of them
  can run. Port them as each receive frame type lands, before its proof.
- Performance as must-fix: not measured this round. The comparable piece
  today is HPACK decode (385 instructions per indexed field, round 7);
  benchmark it against h2's decoder on the Appendix C blocks with
  bench-support/divan (now in the crate's dev-dependencies). The Fable
  brief deferred HPACK speed; the owner's 18:55 request makes a gap there
  must-fix, owned by the step-7 fork. Open.

Beyond content-length (3.4 blocker): owner decision 1 is approved ("the
engine refuses any input that would leave the domain ... clocks and
counters below 2^64"). The send-only `Input.supported` clause fits it
(a declared length of 2^64 or more that `send` would store is past the
64-bit `sentContent` counter). Not implemented this round: the brief left
the choice of form to the spec owner or Fable, and received HEADERS need
the saturating form anyway. Ask the coordinator to settle it with Fable
before 3.4's statement is written.

Checks at `9edfc0dc3e`: `lake build --wfail` (4589 jobs; no sorry, every
axiom list propext, Classical.choice, Quot.sound), cargo test (43 unit + 8
RFC 7541), clippy `--all-targets --no-deps -D warnings`, fmt, `cargo xtask
aeneas --check` (unchanged; no Rust source changed). No spec file changed.
Main's gate (`gate.sh verify`, record `verify-runs/1795058580907849926.json`,
worktree `.fictionet-comp-work/engine-http2`): every translation unchanged,
then the kernel OOM killer stopped the scope at 19:27:04 during Lake startup
("mathlib: running post-update hooks"), the same machine limit as rounds 9
to 16. A gate that completes needs the coordinator's routing.

Rule slip this round, nothing in the repo: one empty heredoc to a file in
the target dir, deleted at once.

No input was added to the proved list: Fable's finding 2 (statement level)
came first and needed the new relation (3.3), then the stored-list lemma.

## Round 16

Fable check of round 15, one finding: `canonicalHost_parses`
(`Http2EngineHost.lean`) was stated on a copy of the expression inside
`canonicalHost`, so it would survive a change to `canonicalHost`.
Strengthened in `fd9a2c473d`, as Fable gave it:
- `canonicalHost_parses (x) (ws) (hb : bracketed) (h : ipv6Words inner =
  some ws) : ∃ inner, canonicalHost (uriString x) = "[" ++ inner ++ "]" ∧
  ipv6Words inner = some ws`;
- `canonicalHost_idem (x) : canonicalHost (canonicalHost (uriString x)) =
  canonicalHost (uriString x)`, every host;
- `canonicalHost_bracket` (any bracketed text, unfolded), and the old
  statement kept as the lemma `render_parses`.
The optional lift to `originKey` (`originKey s (originKey s a).2 =
originKey s a` for bracketed authorities) is not done: it needs
`lower` and `percentNormalize` idempotent on keys. Open, optional.

Astra: `reviews-62b/findings/rebuild-engine-http2.md` is unchanged since
17:26 (review 1709); every finding in it has a verdict (rounds 11 and 15).

Step 3.2 (`2ee13c26bb`), Rust `Input::SendHeaders`, `src/send.rs`:
- `Input<'a>::SendHeaders { stream, end_stream, octets, lengths }`; the
  spec input is `.sendHeaders id last (Http2EngineClassify.fieldsOf
  octets lengths)` (`Http2EngineSteps.input`). Field `i` is cut as
  `decode` cuts it (`fields::cut`, `fields::end`).
- `send_headers`: `localReady`'s `fieldBytes ≤ outputByteLimit` first
  (count checked against `output_bytes / 32` before multiplying), then
  failure and transport closed (`Advance`), `send_site` (`sectionSite`),
  `fields::classify` into `scratch`, `plan` (`SendHeaders`: request,
  final response, interim 1xx, trailers; `stored_length` is `send`'s
  content-length rule), `allowed` and `headers_allowed` (`FrameError` on
  a sent HEADERS or interim head: identifier bound, interim rules, GOAWAY
  received, `HeadersTransition` with `Finish`, tunnel, `SequenceAllowed`,
  `Fresh`, `Room`/`ReceiveRoom` over the active counts, trailers'
  `Length`), `headers_fit` (`fits` with one transmission of `fieldBytes`
  octets, `Opened` when the stream opens, a record when none is stored),
  then `accept_headers` (`AcceptFrame`: state, initial windows, phase,
  `closedAt := CloseMark`, `requested`/`responded`, then `send`'s and the
  request's `Put`s, `Establish`'s high-water mark).
  `headers_allowed` reads `Lookup`'s idle where the spec reads the stored
  record's: past `HeadersTransition` they agree (a stored idle record
  at or below its mark reads as closed, which no send passes).
- `Transmission::Headers { stream, end, fields, bytes }` (an interim head
  has `end` false, as `transmission` sends it); the lists in `WireFields`
  (byte ring of `queued_output_byte_limit` octets, lengths ring of a
  32nd of it: every field costs at least 32 of the budget), released on
  `DrainWire`, dropped by `drop_wire_after` past the kept prefix.
- `scratch: 3 * queued_output_byte_limit + 128` at `new`.
- One divergence, on purpose: `Declared::Beyond` (2^64 or more) on a
  message that goes on, where the spec stores it in `sendDeclared`, is
  refused. With END_STREAM the spec refuses it too; for a response with no
  content or a tunnel the spec stores none and the Rust takes it. Making
  the spec agree is the decision-1 item below (3.4).
- Tests: `send_tests.rs`, 10, each against its rule (43 in all).
- Translation: no axioms. Aeneas refused two shapes, both fixed: a loop
  matching on a borrowed ring item (`fields_before`; the match moved into
  `transmission_carried`, as `bytes_after` does), and Rust locals named
  `octets`, which shadow the translation's `octets` namespace in Lean
  (`octets.ByteRing.pop` read as a field of the local).

Lean, to keep the build whole until 3.3 and 3.4:
- `lengthsAgree (.Headers ..) = False`: no represented state queues a
  HEADERS, so no theorem says anything about `sendHeaders` yet; and
  `Represents.wireFields`: the wire's field storage is empty. 3.3
  replaces both with the real relation.
- `carried_spec`, `release_zero` (Drains), `fields_before_spec`,
  `keep_empty`, `byte_keep_empty` (Fail): `drain_wire` and `fail` over the
  new code; `starts` over the new allocations.
- `step_refines` (`∀ i`) is now `proved_steps (hi : Proved i)`, every
  input but `SendHeaders`. Not a weakening of what is proved: the new
  input has no theorem yet. The `∀ i` form returns with 3.4.

Checks at `2ee13c26bb`: cargo test 43, clippy `--all-targets --no-deps -D
warnings`, fmt, `cargo xtask aeneas` and `--check`, `lake build --wfail`
(4583 jobs, no sorry; axioms propext, Classical.choice, Quot.sound). No
spec file changed, so `specs/endtoend` was not rebuilt. Main's gate: Lake
dies at startup again after the Mathlib post-update hooks (record
`verify-runs/1795056719794078285.json`, worktree
`.fictionet-comp-work/engine-http2`); it needs the coordinator's routing.

No input was added to the proved list: the brief's order puts the Rust
(3.2) and the wire relation (3.3) before the step theorem (3.4).

## Round 15

Fable check of round 14: no findings.

Astra: `rebuild-engine-http2.md` gained a section at 17:26 (hourly review
1709). Verdicts:
- 1709 HTTP2-H1 (must-fix: `canonicalHost` wrote IPv6 words in decimal;
  the key goes to the certificate check of `ReuseAllowed` and
  `AuthoritiesChecked`, `Http2EngineSpec.lean` §9.1.1, and "[::a]" became
  "[0:0:0:0:0:0:0:10]", which an IPv6 reader takes as word 16):
  confirmed against `canonicalHost` and `fields::put_host`/`put_decimal`.
  Fixed in `8946ab77b7`:
  - Spec: `hexText n = String.ofList (Nat.toDigits 16 n)` (RFC 4291
    section 2.2, lowercase, no leading zero) in `canonicalHost`. This moves
    the spec closer to the RFC text form; `specs/endtoend` H2 libraries
    build (6570 jobs).
  - Rust: `put_hex` and `hex_char` replace `put_decimal`.
  - Proofs: `put_hex_spec` (`Http2EnginePort`, through `hexFrom`,
    `toDigits_hexFrom`, `ascii_hexFrom`, `hex_char_spec`),
    `hexText_length` (one to four digits for a 16-bit word); `hostB`,
    `put_host_words_spec`, `put_host_spec` restated on `hexText`;
    `colonWords_length`/`hostB_length` use `hexText_length` (bounds
    unchanged).
  - New `Http2EngineHost.lean`: `canonicalHost_parses` (if `ipv6Words
    (uriString y) = some ws` then `ipv6Words (String.intercalate ":"
    (ws.map hexText)) = some ws`), and `ipv6B_render` on octets for any
    eight 16-bit words. The embedded-IPv4 path is covered: those two
    words are written in hex like the others and read back as hex groups.
    Equal spellings of one address still give one key (the text depends
    only on the words). No statement was weakened.
- 1709 CROSS-H1 (export the run prefix and call equations in witness
  conclusions): direction for step 3.5's run; `run0` already states the
  popped heads. No change now.

1441 HTTP2-H1 (`Beyond` content-length), re-examined this round. The
reviewer's fix (a), keeping an oversized value's digits in stream-owned
storage, does not fit this engine: the spec's budgets (`fits`,
`Memory.Bounded`) count stored records, not their declared lengths, and a
record keeps its `declared` after its HEADERS leave the wire. The digits of
every live record would need storage the spec never charges, bounded only
by header bytes admitted over the connection's life, so no allocation at
`new` holds them and a received HEADERS cannot be refused. Rejected as
infeasible. The fix is (b), under owner decision 1 ("clocks and counters
may move to machine integers ... HTTP/2"): the engine spec keeps
`declared`/`sendDeclared` as `min n 2^64` and `received`/`sentContent` as
64-bit counters, with a bridge lemma that `Length` then agrees with the
exact value (a counter below 2^64 is at most any declared value at or
past 2^64 and never equal to it). It changes `Stream` counters that spec
theorems read (`Http2EngineSpec.lean:501`, `:509`, `Length` at `:810`,
`:1559`, `:1599`, `:1618`), so it goes to the spec owner, or Fable, as the
decision-1 change for HTTP/2. Still open; it blocks the `sendHeaders` step
theorem, not the Rust plumbing.

Checks at `8946ab77b7`: `lake build --wfail` (4541 jobs), `cargo xtask
aeneas --check` (unchanged after regeneration), cargo test (33 passed),
clippy (`--no-deps`, `-D warnings`), fmt, and `specs/endtoend`'s H2
libraries. Every `#print axioms` in the changed files is propext,
Classical.choice, Quot.sound.

No input was added to the proved list this round: the brief and the round
header put a confirmed must-fix review finding before new work, and its
fix took a spec change, a Rust change and new proofs.

## Round 14

Fable check of round 13: no findings. Astra: `reviews-62b/findings/
rebuild-engine-http2.md` is unchanged since 14:56 (before round 11); every
finding in it has a verdict below ("Round 11", "Review findings"). No Rust
changed this round.

Step 3.1, the classify law, is done: `classify_request_spec`
(`Http2EngineClassifySpec`) states `fields::classify` on a request site as
the spec's `Interface.classify` (`ClassifiedIs`), like the response and
trailers sites. Commits, in order:
- `8d3f9d7ee1`: `ipv4_words_spec` (CapIs against `ipv4B`; `v4Words`,
  `v4After`, `restP`, `splitL_octets`, `ipv4B_eq`), `ipv6_side_spec`
  (against `ipv6SideB`), and in `Http2EngineUri` `decimal_below_val` (the
  loop now also states the number it returns; `decimal_below_spec`
  unchanged).
- `8925adc5b0`: `double_colon_spec` (`DcIs`, `splitL_noDc`, `splitL_dc`
  against `splitL [58, 58]`), `fill_left_spec`, `fill_right_spec`, and
  `ipv6_words_spec`: `r.map (words as Nat) = ipv6B (octets)`, exact.
- `0c55540649`: new file `Http2EngineKey.lean`: `put_host_spec` against
  `hostB` (`put_host_words_spec`, `ascii_intercalate`, `hostIn`,
  `put_plain`).
- `19ab3748e0`: `origin_key_spec`: writes `normOf` of the authority then
  `keyB scheme authority` (`Wrote`), returns the key's ends;
  `origin_key_eq`/`origin_key_norm` take the pair arguments apart (the
  translation's pure `let (a, b) := p` is reducible only by `rfl`/`show`),
  `same_http`/`same_https` (`lower scheme == ascii "http"` through
  `sameName`).
- `b52699ff53`: `authority_differs_spec`: the spec's `(one fs
  ":authority").any (fun a => (values fs "host").any (fun h => keyB S a !=
  keyB S h))`; room in spec terms, `keyRoom S v = |lower (percentNormalize
  v)| + |keyB S v|`.
- `ee8db573b6`: `requestArm`, `originKey_ne`, `classify_request`,
  `requestArm_*`, `request_spec`, `classify_request_spec`. Hypotheses:
  `hmax : 2 * octets + 2 ≤ Usize.max` (as `section_valid_request_spec`),
  `hsmax : scratch + 2 ≤ Usize.max`, and `RequestRoom fs scratch.len`
  (`keyRoom sc a ≤ n` and `keyRoom sc a + keyRoom sc h ≤ n` for the
  scheme, the authority and each Host value).

Fable round-12 finding, part 2: the lemma side is done (`c4b4b37ec0`, new
file `Http2EngineRoom.lean`): `keyRoom_le` (`keyRoom S v ≤ 3 * |v| + 52`;
`pn_length`, `hostB_length` with `ipv6B_lt` showing the IPv6 words
16-bit, `keyB_length`, `decimal_toString_le`), `requestRoom_of`
(`3 * |octets| + 128 ≤ n → RequestRoom (fieldsOf o l) n`; `decode_sum`,
`two_values`), and `classify_request_sized`: `classify_request_spec` with
`hsize : 3 * octets + 128 ≤ scratch.len` in place of `RequestRoom`. What
is left of the finding is in step 3.4: `send_headers_steps` uses
`classify_request_sized` and discharges `hsize`, `hmax` and `hsmax` from
the engine invariant (scratch length fixed at `new` to `3 *
queued_output_byte_limit + 128`, field octets at most the output budget,
checked first, budgets at most 2^28), never as free hypotheses. Received
HEADERS (step 4): size scratch for the decoder's field budget too (the
larger of the two at `new`), or state the refusal branch.

Techniques learned this round:
- The translation's pure `let (a, b) := (x, y)` and the pair binds after
  `bind_ok` are not reduced by `simp only`; full `simp [h1, h2, ...]`
  closes equations `big = ok r` through them, and `rfl`/`show` see through
  them (state an unfolding lemma by `rw [f]; rfl`, as `origin_key_eq`).
  `rfl` does not see through `Result.bind` on `ok`: `simp only [bind_ok]`
  first.
- `if_pos`/`if_neg`/`ite_cond_eq_true` are deprecated here (warnings fail
  `--wfail`): use `ite_yes`/`ite_no` (`Http2EngineIpv6`) or `simp only [h,
  ↓reduceIte]`.
- Provide existential witnesses explicitly when the goal's `if` must reduce
  on a `Bool` case (`exact ⟨.Malformed, s', ...⟩`).
- `check.sh` on a scratch file importing a built library takes seconds.

## Round 13

Fable check of round 12, one finding (`put_spec` and the `Puts` theorems
on it are one-sided: Rust `put` past the end of scratch writes nothing and
still returns `at + 1`):
- Part 1, done (`978181e520`): `put_refused` (`s.val.length ≤ a.val`,
  `a.val < Usize.max`: `put s a b = ok (n, s)` with `n.val = a.val + 1`,
  scratch unchanged) and `put_total` (both cases in one lemma). No
  statement was weakened; the room hypotheses of the `Puts` theorems stay.
- Part 2, open, with `classify_request_spec` (step 3.1, last item) and the
  `sendHeaders` step theorem (3.4): the scratch hypothesis of
  `classify_request_spec` (at least `3 * octets + 128`) must not be a free
  hypothesis of any step theorem. Discharge it from an engine invariant:
  scratch length fixed at `new` to `3 * queued_output_byte_limit + 128`,
  and `SendHeaders` field octets at most `queued_output_byte_limit`
  (`localReady`'s `fieldBytes ≤ outputByteLimit`, checked before
  `classify`). For received HEADERS (step 4) the decoded field list is
  bounded by the decoder's field budget, not the output budget: size
  scratch for the larger of the two at `new`, or state the refusal branch
  (state unchanged, no spec step) if a list can exceed it. This bound is
  also what keeps `origin_key` from indexing past scratch (`split_at` reads
  `scratch[at..end]`), so it is needed for the step to be `ok` at all.

Astra: `reviews-62b/findings/rebuild-engine-http2.md` is unchanged since
14:56 (before round 11); every finding in it has a verdict below (round 11
and "Review findings"). Nothing new to re-confirm. No Rust changed this
round.

Step 3.1, Rust half of `originKey`, continued:
- `Http2EnginePort.lean` (`a84c037608`): `toString_num` (`ascii (toString
  (num 0 q))` is `q` less leading zeros, or "0"; through `Nat.toDigits`),
  `port_kind_spec` (`PortIs`: `Default` exactly when `keyB`'s
  `defaultPort` holds, written `defaultPort http https p`; `Number f` with
  `s[f..e]` the significant digits and `decimal p = some (num 0 s[f..e])`;
  `Other` when `decimal p = none`), `put_decimal_spec` (writes `ascii
  (toString v)`; `digitsFrom`, `toDigits_digitsFrom`).
- `Http2EngineIpv6.lean` (`75af5d37b6`, `8f5345874d`): `hex_word_spec`
  (`r.map val = hexB`), `push_word_spec` (`wordsOf`; count < 8 when it
  appends), `splitL_one` (`splitL [c] = List.splitOn c`), `groupB`/`lastB`
  and `ipv6SideB_split` (`ipv6SideB` of a nonempty side = `G.mapM groupB`
  then `lastB` of the last group, when `splitL [58] z = G ++ [y]`),
  `contains_finds`, `last_group_spec` (`LastIs`), `splitOn_last` (a side
  at ":" = the groups before `t` ++ [last]), `CapIs` (the engine's words
  are the spec's, or a refusal where the spec refuses or reads more than 8
  words, which `ipv6B` refuses), `restG`, `groupsAfter`,
  `hex_groups_loop_spec`.

Next in the IPv6 chain, in order:
1. `ipv4_words` against `ipv4B` with `CapIs` (`(ipv4B y).map (wordsOf w ++
   ·)`): loop `at ≤ end`, `find '.'`, `digits`, `decimal_below 256`
   (`decimal_below_spec`), `count == 4`; `splitL_one` turns `splitL [46]`
   into `List.splitOn`, and `split_seg` (Uri) splits it at each `find`.
2. `ipv6_side` against `ipv6SideB`: empty side; else `last_group_spec`,
   `splitOn_last` + `splitL_one` + `splitL_map` (octet is injective,
   `octet_inj`) give `G ++ [y]` for `ipv6SideB_split`; `hex_groups` from
   `start` (`restG s start t` is `G` on engine octets); the last group:
   `contains_finds` for ".", then `ipv4_words` or `hex_word` + `push_word`.
3. `double_colon` against `splitL [58, 58]` (first "::", none from `at +
   2`); `ipv6_words` against `ipv6B` (the three `splitL` shapes; the fill
   loops write `left ++ replicate 0 ++ right`).
4. `put_host` against `hostB`, `origin_key` against `keyB`, then
   `same_key`, `authority_differs`, `request`, `classify_request_spec`.

## Round 12

Fable check of round 11: no findings. Astra: `rebuild-engine-http2.md` was
last written 14:56, before round 11's commits; its newest section (hourly
1441) has verdicts below (HTTP2-H1 open, HTTP2-H2 fixed). Its cross-engine
hint CROSS-H1 (1441) is about HTTP/3 and MPTCP queue room, not this lane.
No Rust changed this round.

Step 3.1, `origin_key` against the spec's `originKey`, in two halves.

Spec half, done (`Http2EngineSplit.lean`, `Http2EngineOriginSpec.lean`, no
translation imported):
- `splitOn_eq`: Lean's legacy `String.splitOn` (`splitOnAux` on UTF-8 byte
  positions) is `splitL sep.toList s.toList`, the leftmost non-overlapping
  split, for every nonempty separator (invariant `splitOnAux_eq`).
- `originKey_eq`: `originKey scheme a = (lower scheme, keyB scheme a)`,
  where `keyB` is `originKey` on octet lists with no strings: `splitL`,
  `decimal` for `portNumber`, `hexB`, `ipv4B`, `ipv6SideB`, `ipv6B`,
  `hostB` (`ascii (canonicalHost ...)`), and `latin1` for the UTF-8 of an
  octet's character. Parts: `splitOn_uriString`, `startsWith_uriString`,
  `endsWith_uriString`, `portNumber_eq` (via `toNat?_digits`, `isNat_loop`),
  `hexWord_eq`, `ipv4Words_eq`, `ipv6Side_eq`, `ipv6Words_eq`,
  `canonicalHost_eq`, `ascii_uriString`, `byteArray_toList`.

Rust half, in progress (`Http2EngineOrigin.lean`): `Wrote s s' a w` (scratch
`s'` is `s` with `w` written from `a`, nothing else changed), `Puts r s a w`
(the step returns `a + |w|` and such a scratch), `wrote_trans`/`wrote_cons`.
Proved: `put_spec`; `normalize_loop_spec` (writes `normOf` = `lower
(percentNormalize ...)`, originKey's `normalized`); `put_copy_spec`;
`put_char_spec`, `put_chars_loop_spec` (`latin1` per octet);
`separator_at_spec`, `split_at_spec` (`SplitIs`: one part, two parts with
both, or more, against `splitL (sepOf bracket)`, invariant `ScanIs`); octet
bridges `lowerByte_octet`, `hexdig_octet`, `unreserved_octet`,
`hex_value_spec`. Hypotheses so far: scratch room for what is written, and
`e + 2 ≤ Usize.max` in `split_at` (scratch indices are far below it).

Techniques:
- Octet facts: `u8_all` then `decide +kernel` (fast). Plain `decide` hits the
  recursion limit.
- A translated `let (a, b) ← f ...` after `rw [hf]` (with `hf : f ... = ok
  (n, s)`) is reduced by full `simp` (not `simp only`, not `dsimp`); `simp
  [hf]` does not always rewrite `f ...` under the bind, so `rw [hf]; simp`.
- After a full `simp`, conditions appear as `3 ≤ ↑i` and `x = 37#u8 → ...`:
  give simp the facts in that form (`h3i : 3 ≤ i.val`), split on equalities
  first, and `rw [h37] at hp1` when simp substitutes a value.
- `to` is a keyword (`put_copy`'s argument is `t` in the lemmas).

## Round 11

Fable check of round 10: no findings.

New Lean file `Http2EngineUri.lean` (lakefile target added): the request
site of the classify law up to `section_valid`, all against the shared
`HttpSemantics` definitions on engine octets (`seg o a b`):
- octet classes `alpha_sem`, `digit_sem`, `hexdig_sem`, `unreserved_sem`,
  `subdelim_sem`, `pchar_sem`, `tchar_sem`, `allowed_spec` (`classOf`:
  each `Class` is the lambda the shared definitions use at that call site);
- `uri_chars_spec` (`uriChars`, with its own cons equations
  `uriChars_pct`/`uriChars_short`/`uriChars_other`), `all_in_spec`;
- `decimal_below_spec` (some exactly when `num < limit`), `dec_octet_spec`
  (`decOctet`, via `decOctet_eq`), `split_seg` (`splitOn` of a range at
  its first separator), `splitFirst_seg`, `ipv4_spec`, `h16_spec`,
  `ipv6_pieces_spec` (`piecesOf`, `h16_not_ipv4`), `ipv6_spec`
  (`ipv6Of`, `doubleColon_at`, `doubleColon_short`), `ipv_future_spec`,
  `host_spec`, `host_port_spec` (`HostPortIs`), `authority_spec`
  (`authority_tail`), `connect_authority_spec`, `scheme_spec`,
  `request_path_spec` (`requestPath .http2`), `http_authority_spec`;
- `token_spec` (`fieldName`, the shared `method`), `absent_spec`,
  `all_evaluated`, `authorities_connect_spec`, `authorities_valid_spec`
  (`authorityOk`, `all_authorityOk`), `request_pseudo_spec`
  (`requestPseudo .http2 (fun _ => false)`), and
  `section_valid_request_spec`: `section_valid o l .Request = ok
  (sectionValid .http2 .request (fun _ => false) (fun _ => false) (sems o
  l))`.
- Hypotheses: `hroom : 2 * o.val.length + 2 ≤ Usize.max` (the IPv6 piece
  sum `n + m` in `ipv6_loop`; the field octets of one `sendHeaders` are at
  most the output budget, 2^28) and `hv` (all fields `fieldValid`, as on
  the other sites). No machine hypothesis beyond these.
- Techniques worth reusing: the Aeneas `Result` is coinductive here, so
  octet tests are proved by `split` on the literal match plus
  `simp_all [UScalar.eq_equiv]`, `u8_mk_val`, `omega` (not by deciding 256
  cases). A pattern `let (a, b) := (x, y)` from the translation is not
  reducible by `simp`/`dsimp` from this module (the matcher is not
  exposed): state the reduced body with `show` (see `request_path_spec`
  and the two `authorities_*` steps); `rfl`/`exact` see through it.
  Spec equations with nested patterns (`uriChars`) are split by list
  shape in Lean's equation lemmas; prove your own cons lemmas with
  `rcases` and `simp [f]`.

Astra review findings without a verdict before this round (the 1441
hourly review section of `rebuild-engine-http2.md`):
- 1441 HTTP2-H1 (must-fix, `Beyond` loses the exact declared length that
  the spec keeps in `declared`/`sendDeclared`, so the represented state is
  not unique): confirmed against `Http2EngineSpec.lean:501,509,1559,1599,
  1618` and `fields.rs` `Declared`. Open, and it blocks step 3.2's step
  theorem (and received HEADERS with a content-length). Two fixes, a
  design choice for the spec owner/Fable, not implemented: (a) the
  reviewer's: keep the significant digits of an oversized value in
  stream-owned storage (the content arena is the natural home), released
  with the record, bounded by the header bytes already admitted; (b) under
  decision 1 ("counters may move to machine integers ... HTTP/2"): the
  engine spec stores `min n 2^64` in `declared`/`sendDeclared`, with a
  bridge lemma that `Length` agrees with the exact value whenever the
  content counters stay below 2^64 (the run hypothesis). (b) changes the
  RFC-model part of `Http2EngineSpec.lean`, which the owner rule ("specs as
  close to RFCs as possible") sends to the spec owner first. A local-only
  fail-closed refusal does not suffice: a received HEADERS cannot be
  refused.
- 1441 HTTP2-H2 (classifier rescans the first content-length's leading
  zeros for every later value, order z*k): confirmed and fixed in
  `895fe6fdbd` (Rust and `Http2EngineLength`; `content_length_spec`
  unchanged; new cases in `fields_tests.rs`).

## Fable check of round 9 (handled in round 10)

Finding 1 (`response_spec` stated against `responseStatus`, a local copy
of the spec's response arm, with no lemma tying it to `classify`):
confirmed and fixed in `053583f733`. `classify_response` (the lemma the
check asked for, with the same hypotheses) unfolds `Interface.classify` on
a response site to `responseStatus`; the docstrings of `statusOf`,
`responseStatus` and `response_spec` now point at it, and the file header
names it. `classify_response_spec` (`8b4e0f656a`) then uses it to state
the whole response site against `classify` itself.
## Fable check of round 8 (handled in round 9)

Finding 1 (`run_room`'s `pingClosed = [(pingKey …, [])]` is shown only
with an empty closed list; HTTP2-H2's repeated-key witness): confirmed,
still open. Not a statement weakening; it is witness vacuity. It closes
with step 3.5's run (client `new`, `SendHeaders 1`, drains,
`.EndStream`/`.Closed`, then a `.Ping` while stream 1 is closed and not
swept, concluding `Represents bytes0 x a ∧ a.engine.streams 1 ≠ default ∧
a'.engine.pingClosed = [(pingKey …, [1])]`; for HTTP2-H2, two PINGs with
the same data around the close, with differing non-empty lists). It needs
`Input::SendHeaders`, which needs the classify law first.

Finding 2 (`Http2EngineClassify` header claimed the engine classifies as
`Interface.classify`; its theorems compared only with local predicates;
`decode`/`fieldsOf` unused): confirmed and fixed in `038e4c01d2` and
`2ca8ed5380`.
- The header now says "lemmas toward" and names what is proved against
  the spec.
- `isDigit`/`isHex` are bridged to the spec's octet tests
  (`isDigit_octet`: the digit test of `decimal`; `isHex_octet`: exactly
  where `hexValue` is defined; `digits_decimal`).
- New lemmas are stated with spec definitions directly: `tchar_spec`
  (`tokenByte`), `field_valid_spec` (`fieldValid`), `all_valid_spec`
  (`(fieldsOf o l).all fieldValid`, the first test of `classify`, so
  `decode`/`fieldsOf` are now used), `is_spec` (`ascii`), `one_spec` and
  `one_some` (`values`, `one`), `status_spec` (`decimal` and the
  response range).
- `classify_spec` itself stays open (step 3.1 below).

## Fable check of round 7

Finding 1 (stored-record vacuity of the PING closed-list half, the new
`FiniteNormal` conjunct and `normal_unique`; `run_room` silent on
`pingClosed`):
- Smaller fix: done, `run_room` pins `pingClosed` (`1d8d184101`).
- Stored-record witness: confirmed, open. Closes with brief step 3's run:
  client `new`, `SendHeaders 1`, drains, `.EndStream`/`.Closed`, with
  `Represents bytes0 x a ∧ a.engine.streams 1 ≠ default` and a `.Ping`
  taken while stream 1 is closed and not swept,
  `a'.engine.pingClosed = [(pingKey …, [1])]`. Not provable before
  `sendHeaders` exists; no hand-built state in its place (brief,
  correction 3).

Round 6's findings: as recorded before (1 open with the same run, 2 to 4
fixed).

## Review findings (GPT-6.2-Astra)

Round 10 re-read `reviews-62b/findings/README.md` and
`rebuild-engine-http2.md`: the file has not changed since round 9 (last
written 13:56, before round 9's commits), and every finding in it (H2-1
to H2-5, HTTP2-D1 to D4, HTTP2-S1 to S3, HTTP2-H1, HTTP2-H2, CROSS-H1,
CROSS-H2, the speed review) has a verdict below. No Rust changed this
round, so the code-level verdicts stand. One update: HTTP2-D3's
"malformed field on the wire" check now has `classify_response_spec` and
`classify_trailers_spec` for received responses and trailers.

Round 9 re-read `reviews-62b/findings/rebuild-engine-http2.md`: every
finding there already has a verdict below. Spot re-check against the
code at this tip: H2-1 still fixed (`stamps` are set in `stamp_written`
when the transport takes the SETTINGS, and `settings_overdue` reads them),
H2-3 still fixed (`Table::set_limit` refuses a limit past the octet
storage and returns `false`), H2-4 still fixed (`until_overdue` sums in
`u128`).

Verdicts recorded in earlier rounds, unchanged:
- H2-1, H2-3, H2-4, H2-5 confirmed and fixed; H2-2 closed by owner
  decision 5; "Verification status" was stale.
- HTTP2-D1 (tie the decoder to the supplied field list): confirmed, open,
  brief step 7.
- HTTP2-D2 (unchecked `now += ms`): confirmed, fixed (`7dcc2d8448`); the
  constructor-maxima half is correction 4, open.
- HTTP2-D3 (HPACK ownership, budget during decode): confirmed as direction
  for step 7; open. Its "malformed field on the wire" check now has the
  classification it needs (`fields.rs`).
- HTTP2-D4 / HTTP2-S1: fixed in round 7.
- HTTP2-S2: done (`edit_put`, `of_local`).
- HTTP2-S3 (open a stream first): in progress, step 3 below.
- nginx send_window CVE check: no refund path in the spec; replay
  witness needs WINDOW_UPDATE, RST_STREAM and DATA (steps 4 and 5); open.
- Speed review items: as recorded in round 7.

New this round (hourly review 20261118-1318):
- HTTP2-H1 (prove the closed-ID snapshot as equal filtered lists, not
  through whole-map uniqueness): already so. `closedNow_eq`
  (`Http2EnginePing`) proves the engine's closed identifiers equal the
  spec's filtered key list from sortedness and membership; `ping_steps`
  uses it and does not use `Represents.unique`. No change.
- HTTP2-H2 (slot reuse on PING eviction; exercise a repeated key with
  differing non-empty closed lists): the frame is proved
  (`write_spec`/`remember_spec`: only the selected slot's live prefix
  changes and holds exactly the new filtered list). The suggested
  witness needs closed streams: confirmed, open, with step 3's run
  (send two PINGs with the same data around a stream's close).
- CROSS-H1 (coverage premises in exported reachable predicates): not
  present here. `step_refines` has no premise on the input or a coverage
  predicate; the clock domain is `Input.supported`, a spec refusal.
  Keep it so in step 8.
- CROSS-H2 (one observation through a state-changing step early): `run0`
  states the popped heads (`a5.wire.head?`, `a6.events.head?`) after
  state-changing steps. No change.

## Gate

Round 15 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795054971877514493.json`, which names
this worktree at `8946ab77b7`): every translation passed, then the kernel
OOM killer stopped the gate's scope at 18:24:21 (journal:
`run-p3931041-i96183512.scope ... oom-kill`) during Lake startup
("mathlib: running post-update hooks"), so `engines/http2/verification`
and the three spec packages after it are reported as not passed. Same
machine limit as rounds 9 to 14. The round's own checks are in "Round 15";
this round changed `Http2EngineSpec.lean`, so `specs/endtoend`'s H2
libraries were rebuilt and pass. A gate that completes needs the
coordinator's routing.

Round 14 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795052713747182066.json`, which names
this worktree at `ee8db573b6`): every translation passed (unchanged), then
the kernel OOM killer stopped the gate's scope at 17:46:29 (journal:
`run-p3729008-i95955174.scope ... oom-kill`) during Lake startup
("mathlib: running post-update hooks"), so `engines/http2/verification`
and the three spec packages after it are reported as not passed. Same
machine limit as rounds 9 to 13. At the round tip: `lake build --wfail` of
the package (4536 jobs at `c4b4b37ec0`), `cargo xtask aeneas --check` (unchanged, no Rust
changed), cargo test (33 passed), clippy (`--no-deps`, `-D warnings`) and
fmt pass. No spec file changed, so `specs/endtoend` was not rebuilt. A
gate that completes needs the coordinator's routing.

Round 13 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795050446094827874.json`, which names
this worktree at `8f5345874d`): every translation passed (unchanged), then
the kernel OOM killer stopped the gate's scope at 17:08:49 (journal:
`run-p3565264-i95808129.scope ... oom-kill`) during Lake startup
("mathlib: running post-update hooks"), so `engines/http2/verification`
and the three spec packages after it are reported as not passed. Same
machine limit as rounds 9 to 12. At the round tip: `lake build --wfail` of
the package (4530 jobs), `cargo xtask aeneas --check` (unchanged, no Rust
changed), cargo test (33 passed), clippy (`--no-deps`, `-D warnings`) and
fmt pass. No spec file changed, so `specs/endtoend` was not rebuilt. A
gate that completes needs the coordinator's routing.

Round 12 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795049410463549025.json`, which names
this worktree at `c88a4e0135`): every translation passed (unchanged), then
the kernel OOM killer stopped the gate's scope at 16:51:44 (journal:
`run-p3493016-i95733453.scope ... oom-kill`) during Lake startup ("mathlib:
running post-update hooks"), so `engines/http2/verification` and the three
spec packages after it are reported as not passed. Same machine limit as
rounds 9 to 11. At the round tip: `lake build --wfail` of the package (4524
jobs), `cargo xtask aeneas --check` (unchanged, no Rust changed), cargo
test (33 passed), clippy (`--no-deps`, `-D warnings`) and fmt pass. No spec
file changed, so `specs/endtoend` was not rebuilt. A gate that completes
needs the coordinator's routing.

Round 11 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795046120000993605.json`, which names
this worktree at `c30fc2b5eb`): every translation passed (unchanged), then
the kernel OOM killer stopped the gate's scope at 15:58:37 (journal:
`run-p3149034-i95398474.scope ... oom-kill`) during Lake startup
("mathlib: running post-update hooks", `lake-workspaces/86ba850932085fac/
startup.log`), so `engines/http2/verification` and the three spec
packages after it are reported as not passed. Same machine limit as rounds
9 and 10. At the round tip: `lake build --wfail` of the package (4509
jobs), `cargo xtask aeneas --check` (unchanged after the round's one Rust
change), cargo test (33 passed), clippy (`--no-deps`, `-D warnings`) and
fmt pass. No spec file changed, so `specs/endtoend` was not rebuilt. A
gate that completes needs the coordinator's routing.

Round 10 ran main's gate locally again (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795043864808314892.json`, which names
this worktree at `8b4e0f656a`): every translation passed (unchanged),
then the kernel OOM killer stopped the gate's own scope at 15:19:41
(journal: `run-p2850532-i95030663.scope ... oom-kill`) while Lake was in
startup ("mathlib: running post-update hooks", `lake-workspaces/
86ba850932085fac/startup.log`), so `engines/http2/verification` and the
three spec packages after it are reported as not passed. Same machine
limit as round 9, not a proof failure. At the round tip: `lake build
--wfail` of the package (4506 jobs), `cargo xtask aeneas --check`
(unchanged, no Rust changed), cargo test (33 passed), clippy
(`--no-deps`, `-D warnings`) and fmt pass. No spec file changed, so
`specs/endtoend` was not rebuilt. A gate that completes needs the
coordinator's routing (the Mac, or a larger scope).

Round 9 ran main's gate locally (`gate.sh verify`, record
`engine-http2-target/verify-runs/1795041990798113606.json`, which names
this worktree at `2ca8ed5380`): translations passed, then the kernel OOM
killer stopped the Lake build inside xtask's own scope (journal,
14:47:46; Lake log `lake-workspaces/86ba850932085fac/startup.log`), so
`engines/http2/verification` and the three spec packages after it are
reported as not passed. That is the machine limit recorded in earlier
rounds, not a proof failure. At the round tip: `lake build --wfail` of
the package (4497 jobs), `cargo xtask aeneas --check` (unchanged), cargo
test (33 passed), clippy (`--no-deps`, `-D warnings`) and fmt pass. No
spec file changed this round, so `specs/endtoend` was not rebuilt. Gate on
the Mac (`force-all/mac-gate.sh`) when the coordinator routes it.

## What remains, in the brief's order

Corrections:
- 3 and Fable round-8 finding 1: with step 3's run (3.5 below).
- 4 (owner decision 1, `starts`): the spec starts every `Config`; the Rust
  refuses budgets above `MAX_RECORDS` (2^20) and `MAX_OCTETS` (2^28) and
  any `hpack` but `codecLimits`. Owner's form: the top theorem takes the
  machine limits as an explicit hypothesis on the run. Changes
  `Obligations.start`, which `specs/endtoend/H2Release.lean` consumes:
  coordinate with that lane.

Review must-fixes owed (Astra 2107): HTTP2-H2 (main's HPACK decoder) and
HTTP2-H3 (main's ASCII, token, host and hex helpers), see "Round 20".

Step 3 (`sendHeaders`, client side first), in this order:
1. The classify law: done (rounds 10 to 14), room discharged in round 19
   (`classify_send_spec`).
2. Rust `Input::SendHeaders`: done (round 16); `Beyond` kept since round 20.
3. `Represents.wire` over the new storage: done (rounds 17 and 18).
4. `send_headers_steps`, two-sided. Done: `early_refused` (budget,
   failure, transport), `lookup_at_spec`, `send_site_spec`,
   `classify_send_spec`, `plan_spec` (refuses exactly when `planS` does),
   and the pieces of `allowed` (`Http2EngineSendAllowed`). Left, in order:
   - Ruling on the scratch issue ("Round 18"; options (a) refusal equal
     but for scratch contents, (b) caller scratch, or the reviewer's
     read-only origin comparison, which writes no scratch at all).
   - `allowed_spec`: `allowed x id s sent` against `FrameError c .send id
     m` (every fault on send is `.blocked`, `Scope`) and the accepted
     state. Needs bridges still missing: `t.active_local`/`active_remote`
     against `ActiveCount` (from `Slots`' counts; stored records above the
     high marks), `receive_room` (a loop over `unacked`) against
     `ReceiveRoom`, `Fresh`/`Local` against `local_id`/`local_high`, and
     `headers_allowed`'s `Lookup` idle against the stored record's idle.
   - `headers_fit` against `fits` (`fits_spec` with one transmission of
     `fieldBytes`, `Opened`, a record when `Before`).
   - `accept_headers` against `AcceptFrame`, `Establish`, `storeS` (and
     the full-table `None => return` unreachable: `fits` counted the
     record).
   - `queue` + `wire_fields_push_spec` + `notify` for `Represents`; then
     delete `Proved`, restate `step_refines : ∀ i`.
5. The run: client `new`, `SendHeaders 1`, `DrainWire` twice; a stored
   record (Fable round-8 finding 1), `.EndStream`/`.Closed` on it and the
   sweep, an `end_steps` room refusal, and a `.Ping` while it is closed
   and not swept (HTTP2-H2's repeated key there too).

Steps 4 to 8 as the brief orders them: receive (split `lib.rs` into
`receive.rs` and `control.rs` first; received HEADERS store `Beyond` as
`capLength` already), local sends, controls, reader/writer/HPACK (now on
main's decoder), the top theorem.

Performance (owner 18:55 must-fix, Astra 1907 CROSS-H1): not measured.
First client HEADERS and HEADERS on a populated connection against
h2/nghttp2, HPACK decode against h2.

Coverage now (spec input constructors):
- Rust and a two-sided `StepRefines`: tick, rttEstimate, drainFields,
  drainWire, drainEvent, decoderError, compressionFailure,
  settingsTimeout, endStream, closed, tunnelConnected, ping.
- Rust only: sendHeaders (step theorem is 3.4).
- Neither: receive (all frame types), sendData, pushPromise, priority,
  windowUpdate, reset, extension, settings, deliver, shutdown, finish,
  terminate, transportLost, tunnelFailed, frameSizeError.

Benchmarks: unchanged (ping 296, idle tick 76, HPACK 385/field indexed,
1,110/field literal with insertion).
