# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`64c137f81d` is merged (main has not moved since). Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`.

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
`new`. Inputs: `Tick`, `RttEstimate`, `SettingsTimeout`, `DrainWire`,
`DrainEvent`, `DrainFields`, `DecoderError`, `CompressionFailure`, `Ping`,
`EndStream`, `Closed`, `TunnelConnected`.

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
  them (UTF-8 of `uriString`, decimal IPv6 words, `toString` port) into
  caller scratch: per value the normalized authority then its key, at
  most 3 octets per input octet plus 50. The engine allocates
  `3 * queued_output_byte_limit + 128` at `new` when it gains the caller
  (the fields of one `sendHeaders` are at most the output budget, checked
  first, as `localReady`'s `fieldBytes ≤ outputByteLimit`).
- Content-length is `Declared::{Absent, Exactly(u64), Beyond}`; equal
  values compare digit strings without leading zeros, so values past
  2^64 compare exactly. What `sendHeaders` does with `Beyond` (the spec
  stores the unbounded number in `sendDeclared`) is open: either a
  representation that keeps "at least 2^64" exact for counters below
  2^64, or a fail-closed refusal under decision 1 (an `Input.supported`
  case). Decide before the `sendHeaders` step theorem.
- `fields_tests.rs`: 50 field lists, each expected result the spec's
  `classify` evaluated in Lean (`scratch/ClassifyEval.lean`).
- Not yet called: `#[allow(dead_code)]` on the module until `sendHeaders`.

Spec change this round (RFC 3986 section 3.2.3, port = *DIGIT):
`portNumber` (digits only, then `toNat?`) in `originKey` and
`connectAuthorityValid`. Lean's `String.toNat?` reads `_` as a digit
separator, so Host "ex.com:4_43" was the origin of `:authority` "ex.com"
under https (evaluated before and after). No theorem statement changed;
`specs/endtoend` H2 libraries build.

Lean, `engines/http2/verification` (`lake build --wfail` passes, 4497
jobs; no sorry/axiom/native_decide; every `#print axioms` is propext,
Classical.choice, Quot.sound):
- `Http2EngineClassify`: lemmas toward `classify_spec` (the header says
  so; it is not proved yet). Proved against the spec's own definitions
  (round 9):
  - `all_valid_spec`: `fields.all_valid o l = ok ((fieldsOf o l).all
    fieldValid)`, the first test of `classify` (RFC 9113 section 8.2.1).
    Below it `tchar_spec` (= `tokenByte`), `upper_spec`, `wsp_spec`,
    `lower_token_spec`, `value_octets_spec`, `pseudo_spec` (= spec
    `pseudo`), `field_valid_spec` (= `fieldValid (fieldAt …)`),
    `bounds_spec` and `decode_at` (each field cut as `decode` cuts it),
    `all_inline_spec` (range loops with the test written inline).
  - `is_spec`: `fields.is` = the spec's name equality with `ascii
    (wordText w)`; `row_spec` checks every `WORDS` row against its text.
  - `one_spec`/`one_some`: `fields.one` gives `FoundIs` of the spec's
    `values fs name`, hence the spec's `one` (`foundValue`).
  - `status_spec`: `fields.status` = `statusOf`, the spec response arm's
    `decimal`/length/range test (RFC 9110 section 15), 0 for malformed.
  - Bridges so local predicates cannot drift (Fable finding 2):
    `isDigit_octet` (the digit test of `decimal`), `isHex_octet` (where
    `hexValue` is defined), `digits_decimal`.
  - Earlier: `decode`, `fieldsOf`, `seg`, `FindsAt`/`find_spec`,
    `all_loop_spec`, `digits_spec`, `all_hex_spec`.
  - Technique: a byte test over all 256 octets is `octet_all` with
    `decide +kernel` on the spec side only (the translated side does not
    reduce in the kernel; prove it with `split`/`simp`/`omega`). Do not
    `decide` anything that unfolds `ascii` per octet (it does not finish);
    rewrite the `ascii` constant to a literal list once (`marks_eq`).
  - `check.sh` on this file takes about 20 s.
- `Http2EngineRun.run_room` now also states
  `a1.engine.pingClosed = [(pingKey data, [])]`.
- Everything else as in round 7: `Http2EngineView` (`Represents`, with
  `FiniteNormal` and `outputBytesRoom`), `Http2EngineStep`
  (`StepRefines`, `of_taken`, the always-taken steps), `Edit`, `Local`
  (`of_local`, `tunnel_steps`, `end_steps`, `closed_steps`), `Ping`
  (`ping_steps`, `step_refines : ∀ i, StepRefines bytes i`), `Run`
  (`run0`, `run_refused`, `run_room`), `Unique` (`Represents.unique`,
  `view`, `view_eq`), `Steps`/`Drains`/`Fail`/`Fits`/`Find`/`Sweep`/
  `Table`/`Arena`/`Starts`/`Codec`.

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
- 3 and Fable finding 1: with step 3's run.
- 4 (owner decision 1, `starts`): the spec starts every `Config`; the Rust
  refuses budgets above `MAX_RECORDS` (2^20) and `MAX_OCTETS` (2^28) and
  any `hpack` but `codecLimits`. Owner's form: the top theorem takes the
  machine limits as an explicit hypothesis on the run. Changes
  `Obligations.start`, which `specs/endtoend/H2Release.lean` consumes:
  coordinate with that lane.

Step 3 (`sendHeaders`, client side first), in this order:
1. The classify law, `Http2EngineClassify`: `classify_spec`: for scratch
   of at least `3 * octets + 128`, `fields.classify o l site s` returns
   the encoding of `classify`'s result on `fieldsOf o l` at `site`
   (state it through a spec-side `classifyAt site fs` and
   `classify c sending id promise fs = classifyAt (sectionSite …) fs`,
   by unfolding). Done (round 9): `all_valid` (classify's first test),
   `tchar`, `upper`, `wsp`, `lower_token`, `value_octets`, `pseudo`,
   `field_valid`, `bounds`, `is`, `one`, `status`, and `response_spec`
   (the response arm past the section checks: malformed exactly where
   `responseStatus fs = 0`, else that status with the given length).
   Next, bottom up:
   - a spec-side lemma that `classify`'s response branch is
     `if responseStatus fs = 0 then .malformed else .response
     (responseStatus fs) length` (pure unfolding of the `Id.run do`);
   - `content_length` against `contentLength`: a relation
     `DeclaredIs : Declared → Option Nat → Prop` (`Exactly v` ↔ `some v`
     with `v < 2^64`, `Beyond` ↔ `some n` with `2^64 ≤ n`, `Absent` ↔
     `none`); `significant`, `same_number`, `declared`;
   - `same`/`evaluated_one`/`absent` (case-folded names, trimmed values:
     `HttpSemantics.evaluated`), `te_valid`, `names_allowed`,
     `pseudo_first`, `pseudo_unique`, `connection_specific`,
     `pseudo_allowed`, then `section_valid` against
     `HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ =>
     false) (fs.map semanticField)`; `fieldValid` implies
     `receivedField .http2`, which `fields.rs` relies on to skip it;
   - URI grammar: `unreserved`, `subdelim`, `pchar`, `allowed`,
     `uri_chars`, `all_in`, `trim`, `decimal_below`, `dec_octet`/`ipv4`,
     `h16`, `ipv6_pieces`/`ipv6`, `ipv_future`, `host`, `host_port`,
     `authority`, `connect_authority`, `scheme`, `request_path`;
   - `origin_key` against `originKey` (the hard part:
     `uriString`/`String.splitOn "]:"`/`"::"`/`":"`/`"."` on Latin-1
     strings, `toNat?`, `toString`; prove `String.splitOn` on such
     strings equals a byte-list split first), `authority_differs`, the
     request arm, and `classify_spec`.
2. Rust `Input::SendHeaders { stream, end_stream, octets, lengths }`
   (shared slices; `Input` gains a lifetime), the wire's field storage
   (a `Notices`-like pair of rings, octets and lengths, for
   `Transmission::Headers`, released on `DrainWire`, dropped with the
   transmissions `fail` drops), scratch at `new`, and `SendHeaders`
   (`Http2EngineSpec.lean:1610`): `classify`, `FrameError` and
   `AcceptFrame` for `.send (.headers last)` (Fresh, `Room` over
   `ActiveCount`, GOAWAY received, `Establish`, the two `Put`s), the
   server's response and interim paths, trailers, and `localReady`'s
   `fieldBytes ≤ outputByteLimit`. Decide content-length `Beyond` first.
3. `Represents.wire` over the new storage; re-prove `drain_wire`, `fail`,
   `ping`, `starts`, `unique` for it.
4. `send_headers_steps`, two-sided through `of_local`.
5. The run: client `new`, `SendHeaders 1`, `DrainWire` twice; a stored
   record (Fable finding 1), `.EndStream`/`.Closed` on it and the sweep,
   an `end_steps` room refusal, and a `.Ping` while it is closed and not
   swept (HTTP2-H2's repeated key there too).

Steps 4 to 8 as the brief orders them: receive (split `lib.rs` into
`receive.rs`, `send.rs`, `control.rs` first; `receive` classifies
decoded fields with the same `fields::classify`), local sends, controls,
reader/writer/HPACK (decoder law, HTTP2-D1/D3), the top theorem.

A cost note for whoever plans the next rounds: `classify` carries all of
RFC 9110/9113/3986 field-section validation, and its proof (step 3.1) is
larger than the rest of step 3. It is shared with every HEADERS and
PUSH_PROMISE input, sent and received, so it is paid once.

Coverage now (spec input constructors; unchanged in round 9, which spent
the round on the classify law that `sendHeaders` needs first):
- Rust and a two-sided `StepRefines`: tick, rttEstimate, drainFields,
  drainWire, drainEvent, decoderError, compressionFailure,
  settingsTimeout, endStream, closed, tunnelConnected, ping.
- Rust only: none as an input. `sendHeaders`'s field classification is
  in Rust (`fields::classify`), not yet reachable from `step`.
- Neither: receive (all frame types), sendHeaders, sendData, pushPromise,
  priority, windowUpdate, reset, extension, settings, deliver, shutdown,
  finish, terminate, transportLost, tunnelFailed, frameSizeError.

Benchmarks: unchanged (ping 296, idle tick 76, HPACK 385/field indexed,
1,110/field literal with insertion); the brief defers new ones until DATA
and HEADERS exist.
