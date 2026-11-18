# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`64c137f81d` is merged (round 6). Cargo target dir:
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
- `check.sh <file relative to verification/> [lines]`: elaborates one file
  against built imports, without writing oleans (build the imports first);
- `gate.sh aeneas|check|verify`: translation, its check, main's gate;
- `e2e.sh`: the HTTP/2 libraries of `specs/endtoend`, log in `e2e.log`.

`cargo clippy -p fictionet-engine-http2` without `--no-deps` fails in
`fictionet-core` (34 lints from main, not this lane); run it with
`--no-deps`.

## What exists

Rust, `engines/http2/src`: the engine `Http2<B>`, all storage allocated by
`new`. Inputs: `Tick`, `RttEstimate`, `SettingsTimeout`, `DrainWire`,
`DrainEvent`, `DrainFields`, `DecoderError`, `CompressionFailure`, `Ping`,
`EndStream`, `Closed`, `TunnelConnected`. Round 6: `Http2::tick` refuses a
tick past the 64-bit clock before changing anything (owner decision 1).

Lean, `engines/http2/verification` (`lake build --wfail` passes; no
sorry/axiom/native_decide; every `#print axioms` is propext,
Classical.choice, Quot.sound):
- `Http2EngineView`: `Represents`, the whole-state relation.
- `Http2EngineStep`: `StepRefines bytes i` (no hypothesis on the input since
  round 6), `of_taken`, and `*_steps` for tick (two-sided, proved directly),
  rtt, drain fields/wire/event, decoder error, compression failure,
  settings timeout.
- `Http2EngineEdit` (round 6): changing one stored record in place.
  `tally_up_spec`, `is_default_spec` (`Stream::is_default` is `stream r = {}`),
  `Replaced`, `counted_set`, `edit_spec`, `finish_spec`, `lookup_at`
  (`Lookup` through the relation), `represents_put` (the relation after the
  spec's `Put`), and `edit_put`, which composes them for any change `f` of
  the Rust record matching a change `g` of the spec record.
- `Http2EngineLocal` (round 6): `of_local` (one two-sided shape for local
  submissions whose readiness and result do not depend on the options),
  `represents_notify`, `measures_notice`, `fits_notice_spec`,
  `tunnel_steps`, `end_steps`, `closed_steps`, and
  `step_refines_but_ping : (∀ d, i ≠ .Ping d) → StepRefines bytes i`.
- `Http2EngineSteps`/`Drains`/`Fail`/`Fits`/`Find`/`Sweep`/`Table`/`Arena`/
  `Starts`/`Codec` as before; `tick_refines` takes
  `x.failure = none → now + ms ≤ 2^64 - 1`, `tick_refused` is the other side.
- `Http2EngineRun`: `run0` (as before) and `run_refused` (round 6): from
  `new`, `Tick (2^64 - 1)` is taken, then `Tick 1` returns `ok (false, x1)`
  with the state unchanged and the spec refuses it under every option set.

Spec changes this round (engine Interface, not the protocol spec; owner
decision 1; RFC 9113 sets no clock, its timers in 5.4.2 and 6.5.3 compare
durations): `clockMax`, `Input.supported` (a tick past `clockMax` on a live
connection, or a round-trip estimate above it, is outside), and `admitted`
requires `supported`. New: `admitted_supported`, `admitted_of_not_local`,
`Progress.tick_refused`. Restated (hypothesis added, no other change):
`Progress.tick_step`, `Stepper.drain_then_tick`, `drain_then_tick`,
`reachable_drain_then_tick` (`now + ms ≤ clockMax`; the no-deadlock theorem
holds for every tick inside the 64-bit clock, about 584 million years),
`ready_fitting_accepted`, `other_accepted` (`i.supported s`).
`Reading.read_admitted` keeps its statement. `specs/endtoend` H2 libraries
build unchanged (nothing there needs ticks admitted).

## Fable check of round 5 (statement findings first)

1. Vacuity (no run stores a record): confirmed, open. Nothing in `step`'s
   call graph opens a stream; `Streams::open` is test-only. Closes with
   brief step 3 (client `sendHeaders`, then the run of correction 3: a
   stored record with content, a notice with fields, drained and swept,
   `(order x.streams).length` 1 then 0). No hand-built existence proof.
   `end_steps`, `closed_steps` and `tunnel_steps` are also proved over
   stored records that no run reaches yet; the same run covers them.
2. One-sided steps: fixed for `endStream`, `closed` and `tunnelConnected`
   (proved directly through `of_local`, refusal side real), and the tick
   (refusal is reachable). `run_refused` is the run where `step` returns
   `false`. Open: `ping`; until it lands, the total statement is
   `step_refines_but_ping`.
3. `Trusted` (added clock hypothesis): fixed. The engine refuses the
   overflowing tick, the spec's `Input.supported` makes it a spec refusal,
   `StepRefines` has no `Trusted`. The `starts` half (budgets above
   2^20 records / 2^28 octets, `hpack` other than the codec's) is open:
   correction 4 below.
4. Weakenings from owner decision 5 (`processFields : List Nat`,
   `Engine.fields : Option Nat`, `ValidBlock` for `ValidFrames`): recorded
   as known losses, no proof made trivial by them.

## Review findings (GPT-6.2-Astra)

Earlier rounds: H2-1, H2-3, H2-4, H2-5 confirmed and fixed; H2-2 closed by
owner decision 5; "Verification status" stale.

Decisions review (round 6 verdicts):
- HTTP2-D1 (tie the decoder to the supplied field list): confirmed, open.
  The spec input `.receive f (some fields)` takes the decoded list; the tie
  is `Engine.read`/`decoderReceive` with the HPACK decoder law, brief step 7.
- HTTP2-D2 (unchecked `now += ms`): confirmed, fixed (`7dcc2d8448`). Every
  represented call returns `ok` (`StepRefines` states it), so no translated
  failure can hide as backpressure. Boundaries: Rust test
  `a_tick_past_the_clock_limit_is_refused` (last valid sum, large tick from
  a nonzero clock, failed connection), `run_refused` in Lean. The
  constructor-maxima half is correction 4, open.
- HTTP2-D3 (HPACK ownership split, budget during decode): confirmed as
  direction for brief step 7; open.
- HTTP2-D4 / HTTP2-S1 (lookup-with-default, normal maps before
  `Represents.unique`): confirmed; this is brief step 1
  (`streamsNormal`/`contentNormal`), open.
- HTTP2-S2 (one edit protocol, one admission protocol): done as
  `edit_put` and `of_local`; three of four local inputs use them.
- HTTP2-S3 (open a stream first; review the `supported` delta with
  H2Release): the delta builds downstream unchanged; opening a stream is
  brief step 3, next.
- nginx send_window CVE check: spec has no refund path on reset or cancel;
  every send-window increase is a received WINDOW_UPDATE (`WindowError`:
  over 2^31 - 1 is FLOW_CONTROL_ERROR, RFC 9113 6.9.1) or a SETTINGS
  initial-window delta (`settingsAllowedCheck`, FLOW_CONTROL_ERROR). The
  Rust has no send-window change yet. The replay witness needs the
  WINDOW_UPDATE, RST_STREAM and DATA inputs (steps 4 and 5); open.

## Gate

`cargo xtask verify engines/http2/verification` (local, `gate.sh verify`,
the Mac is off limits for this lane) at `b6fb5374da` failed before
building anything, as in round 5: "Lake did not complete its protocol"
(`verify-runs/1795035523685373242.json`; workspace log
`lake-workspaces/86ba850932085fac/startup.log` ends at "mathlib: running
post-update hooks"). The gate's fresh workspace runs a Lake update over the
read-only shared packages. Infrastructure, not this lane's proofs:
`lake build --wfail` of the package, `specs/endtoend`'s H2 libraries,
`cargo xtask aeneas --check`, cargo test, clippy (`--no-deps`) and fmt all
pass at the round's tip. Rerun the gate once the coordinator says how it
runs with the read-only packages.

## What remains, in the brief's order

Corrections:
- 3: with step 3's run.
- 4 (owner decision 1, `starts`): the spec starts every `Config` and the
  Rust refuses budgets above `MAX_RECORDS` (2^20) and `MAX_OCTETS` (2^28)
  and any `hpack` but `codecLimits`. Decision 1 allows only real machine
  limits in the domain; 2^20/2^28 are allocation choices (Astra D2 says
  the same). Settle the numbers (what `new`'s up-front allocation and the
  usize arithmetic actually need) before adding `Config.supported`; this
  changes `Obligations.start`, which `specs/endtoend/H2Release.lean`
  consumes, so coordinate with that lane.
- Done: 1, 2, 5 (tick domain), 6.

Steps:
1. `Represents.unique` and `view`: add `streamsNormal`/`contentNormal` and
   re-prove the existing steps against them (`represents_put` keeps them:
   `Records.put` erases defaults; the content change filters them).
2. `ping`, two-sided (the last local input with Rust). Done:
   `Http2EnginePing.from_be_bytes_key` (the engine's key is the spec's
   `pingKey` of the same octets). Still to do: `remember_ping` (slot rotation
   in `ping_order`, `pingSlots` perm), `closed_ids` against the spec's
   closed-key filter (keys with state not idle and `RfcState` closed),
   `Recent` and the `pingClosed` drop, `queue_spec` for the 8 octets, and
   `localReady` (false on a failed or closed connection, where the Rust
   returns `false` before measuring). Then replace `step_refines_but_ping`
   with `step_refines : ∀ i, StepRefines bytes i`.
3. `sendHeaders` client side, and the run for correction 3 and finding 1.
4. Receive (split `lib.rs` into `receive.rs`, `send.rs`, `control.rs`
   first), `receive_wrapper`, frame types in the brief's order.
5-8. Local sends, controls, reader/writer/HPACK, the top theorem.

Coverage now (spec input constructors):
- Rust and a two-sided `StepRefines`: tick, rttEstimate, drainFields,
  drainWire, drainEvent, decoderError, compressionFailure,
  settingsTimeout, endStream, closed, tunnelConnected.
- Rust only: ping.
- Neither: receive (all frame types), sendHeaders, sendData, pushPromise,
  priority, windowUpdate, reset, extension, settings, deliver, shutdown,
  finish, terminate, transportLost, tunnelFailed, frameSizeError.

Benchmarks: unchanged (ping 296, idle tick 76, HPACK 385/field indexed,
1,110/field literal with insertion); the brief defers new ones until DATA
and HEADERS exist.
