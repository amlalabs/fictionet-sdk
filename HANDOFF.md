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
- `Http2EngineClassify` (new): `decode`, `fieldsOf`, `seg`, `sindex_ok`,
  `seg_cons`, `seg_nil`, `FindsAt`/`find_spec`, `all_loop_spec` (one
  lemma for every "test each octet of a range" loop: give it the loop's
  unfolding and the test's spec), `digits_spec`, `all_hex_spec`.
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

Not run this round: the Mac gate is paused for the main candidate, and
local `cargo xtask verify` is OOM-killed in xtask's own 16G scope. At the
round tip: `lake build --wfail` of the package, `specs/endtoend`'s H2
libraries, `cargo xtask aeneas --check` (unchanged), cargo test (33
passed), clippy (`--no-deps`, `-D warnings`) and fmt pass. Gate on the
Mac (`force-all/mac-gate.sh`) once the pause is lifted.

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
   by unfolding). Work bottom up: byte classes (`tchar`, `unreserved`,
   `subdelim`, `pchar`, `allowed`, `lower`, `wsp`), range loops through
   `all_loop_spec` where the shape fits (`all_in`, `lower_token` and
   `value_octets` need a two-call variant), `uri_chars`, `trim`,
   `decimal_below`, `dec_octet`/`ipv4` (list `splitOn` on '.'), `h16`,
   `ipv6_pieces`/`ipv6` (`doubleColon`), `ipv_future`, `host`,
   `host_port`, `authority`, `connect_authority`, `request_path`, the
   field-list loops over `decode` (`bounds`, `evaluated_one`, `one`,
   `te_valid`, `names_allowed`, `pseudo_first`, `pseudo_unique`,
   `content_length`), then `origin_key` against `originKey` (the hard
   part: `uriString`/`String.splitOn "]:"`/`"::"`/`":"`/`"."` on Latin-1
   strings, `toNat?`, `toString`; prove `String.splitOn` on such strings
   equals a byte-list split first), and `authority_differs`.
   `fieldValid` implies `receivedField .http2`; `fields.rs` relies on
   that and skips the second check.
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

Coverage now (spec input constructors):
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
