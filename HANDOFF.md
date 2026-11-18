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
`EndStream`, `Closed`, `TunnelConnected`. No Rust change this round.

Lean, `engines/http2/verification` (`lake build --wfail` passes; no
sorry/axiom/native_decide; every `#print axioms` is propext,
Classical.choice, Quot.sound):
- `Http2EngineView`: `Represents`, the whole-state relation. Round 7 adds
  `outputBytesRoom` (the output octet budget is at most `MAX_OCTETS`, which
  `new` checks), so the queued octet count keeps room for the GOAWAY after
  a queued PING.
- `Http2EngineStep`: `StepRefines bytes i` (no hypothesis on the input),
  `of_taken`, and the `*_steps` for the inputs the spec always takes.
- `Http2EngineEdit`: changing one stored record in place (`edit_put`).
- `Http2EngineLocal`: `of_local` (local submissions, both sides),
  `tunnel_steps`, `end_steps`, `closed_steps`.
- `Http2EnginePing` (round 7): `ping_steps : StepRefines bytes (.Ping d)`
  and `step_refines : ∀ i, StepRefines bytes i`, which replaces
  `step_refines_but_ping`. Pieces: `from_be_bytes_key`; the spec side
  `ping_advance`, `ping_attempted`, `ping_ready` (ready exactly when the
  connection can still send); `forget_loop_spec`/`forget_oldest_spec` (the
  `ping_order` rotation); `closed_ids_loop_spec`/`closed_ids_spec`;
  `closedNow_eq` (the engine's closed identifiers are the spec's
  closed-key filter); `remembered`/`write_spec`/`remember_spec`
  (`remember_ping` is the spec's `pingNext`: `Recent` and the `pingClosed`
  drop, free-slot and full cases); `measures_ping`.
- `Http2EngineRun`: `run0`, `run_refused` (the clock), and `run_room`
  (round 7): from `new` with room for two descriptors, a PING is taken
  (queued last on the wire, `pings = [key]`), and a second PING is refused
  for want of room: `step` returns `ok (false, x1)`, every option set
  refuses it, `advance` keeps the state.
- `Http2EngineSteps`/`Drains`/`Fail`/`Fits`/`Find`/`Sweep`/`Table`/`Arena`/
  `Starts`/`Codec` as before.

Spec change this round (engine Interface, `Http2EngineSpec/Progress.lean`;
Fable finding 3): `tick_step`, `Stepper.drain_then_tick`,
`drain_then_tick` and `reachable_drain_then_tick` take
`room : failure = none → now + ms ≤ clockMax` (the `view`'s engine in the
Stepper and engine forms) instead of the unconditional `now + ms ≤
clockMax`. Every tick on a failed connection is supported
(`Input.supported`), so the no-deadlock theorems cover every state again.
`specs/endtoend`'s H2 libraries build unchanged.

## Fable check of round 6

1. Stored-record case met by no reachable state (`end_steps`,
   `closed_steps`, `tunnel_steps`, `mark_connected_spec`, `edit_put`,
   `represents_put`, `edit_spec`): confirmed, open. No Rust input stores a
   record. Closes with brief step 3 (client `sendHeaders`), whose run
   reaches a stored record, takes `.EndStream`/`.Closed` on it and sweeps
   it (correction 3). The brief forbids a hand-built existence proof in
   place of that run; the check's hand-built `x` would be one, so it is
   not written. The `fits = false` branch of `of_local` now has a real
   witness (`run_room`, finding 2).
2. Only refusal witness is the clock: fixed, `run_room` (above). It
   refuses a PING, the one local input whose room refusal a run can reach
   today; `end_steps`'s room refusal needs a stored record (step 3).
3. Weakened no-deadlock statements: fixed (spec change above).
4. `Ping` had no step theorem: fixed, `ping_steps` and `step_refines`.

## Review findings (GPT-6.2-Astra)

Verdicts recorded in earlier rounds, unchanged:
- H2-1, H2-3, H2-4, H2-5 confirmed and fixed; H2-2 closed by owner
  decision 5; "Verification status" was stale.
- HTTP2-D1 (tie the decoder to the supplied field list): confirmed, open,
  brief step 7.
- HTTP2-D2 (unchecked `now += ms`): confirmed, fixed (`7dcc2d8448`); the
  constructor-maxima half is correction 4, open.
- HTTP2-D3 (HPACK ownership, budget during decode): confirmed as direction
  for step 7; open.
- HTTP2-D4 / HTTP2-S1 (normal maps before `Represents.unique`): confirmed;
  brief step 1, open.
- HTTP2-S2 (one edit protocol, one admission protocol): done (`edit_put`,
  `of_local`); all four local inputs now use `of_local`, ping included.
- HTTP2-S3 (open a stream first): brief step 3, next after step 1.
- nginx send_window CVE check: no refund path in the spec; every
  send-window increase is a received WINDOW_UPDATE (FLOW_CONTROL_ERROR over
  2^31 - 1, RFC 9113 6.9.1) or a SETTINGS initial-window delta. The Rust
  has no send-window change yet. Replay witness needs WINDOW_UPDATE,
  RST_STREAM and DATA (steps 4 and 5); open.
- Speed review, cross-engine items: item 1 (last call site first) is
  `step_refines`; item 3 (storage frame for HTTP/2's chunk chains) is the
  arena work in `Http2EngineArena`/`Sweep`; items 2, 4, 5 are process
  suggestions with no HTTP/2 finding to fix.

## Gate

The gate was not run this round. The Mac gate is paused for the main
candidate, and local `cargo xtask verify` is OOM-killed in xtask's own
16G scope (coordinator note, 2026-11-18). At `253b6ee538`: `lake build
--wfail` of the package, `specs/endtoend`'s H2 libraries, `cargo xtask
aeneas --check` (translation unchanged), cargo test (26 passed), clippy
(`--no-deps`, `-D warnings`) and fmt all pass. Gate the branch on the Mac
(`force-all/mac-gate.sh`) once the coordinator lifts the pause.

## What remains, in the brief's order

Corrections:
- 3: with step 3's run (also Fable finding 1).
- 4 (owner decision 1, `starts`): the spec starts every `Config`; the Rust
  refuses budgets above `MAX_RECORDS` (2^20) and `MAX_OCTETS` (2^28) and
  any `hpack` but `codecLimits`. Owner's form of decision 1: the top
  theorem takes the machine limits as an explicit hypothesis on the run.
  2^20/2^28 are allocation choices, not machine limits; settle what `new`'s
  up-front allocation and the usize arithmetic need, then state the
  hypothesis. Changes `Obligations.start`, which
  `specs/endtoend/H2Release.lean` consumes: coordinate with that lane.

Steps:
1. `Represents.unique` and `view`. Plan: fold normality into `RecordsAre`
   and `ContentIs` (`∃ m, r = .finite m ∧ ∀ k v, m[k]? = some v → v ≠
   default`) rather than two separate fields, so only their construction
   sites change: `content_failed_same` (Local; `contentAfter` always ends
   in `Records.change`, which normalizes), `Drains`, `Fail`, `Sweep`,
   `Starts` (empty maps), `represents_put` (`Records.put` erases a default).
   `fragments` is already an equality (`fragmentsOf`), so with normal maps
   and ring-uniqueness (`RingHolds`, `OctetsHold` fix their lists) every
   field of `Interface.State` is determined.
2. Done this round (`ping_steps`, `step_refines`).
3. `sendHeaders` client side (Rust `Input::SendHeaders`, the table's
   `open`, `Establish`, `localReady`), and the run: client `new`,
   `SendHeaders 1`, `DrainWire` twice; then a stored record taken through
   `.EndStream`/`.Closed` and swept (Fable finding 1, correction 3), and an
   `end_steps` room refusal on it.
4. Receive (split `lib.rs` into `receive.rs`, `send.rs`, `control.rs`
   first), `receive_wrapper`, frame types in the brief's order.
5-8. Local sends, controls, reader/writer/HPACK (decoder law), the top
   theorem.

Coverage now (spec input constructors):
- Rust and a two-sided `StepRefines`: tick, rttEstimate, drainFields,
  drainWire, drainEvent, decoderError, compressionFailure,
  settingsTimeout, endStream, closed, tunnelConnected, ping.
- Rust only: none.
- Neither: receive (all frame types), sendHeaders, sendData, pushPromise,
  priority, windowUpdate, reset, extension, settings, deliver, shutdown,
  finish, terminate, transportLost, tunnelFailed, frameSizeError.

Benchmarks: unchanged (ping 296, idle tick 76, HPACK 385/field indexed,
1,110/field literal with insertion); the brief defers new ones until DATA
and HEADERS exist.
