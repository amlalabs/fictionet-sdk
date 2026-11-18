# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(64c137f81d) is merged in. The brief is
`crm/ideas/lane-briefs-fable-20261118/http3.md` (Fable, 2026-11-18), with
the header rules of `crm/ideas/rust-engines-review-fable-20261118.md` and the
owner decisions in `crm/ideas/lane-decisions-20261118.md`. Round 5 ended at
the commit that adds this file.

## Round 5

Commits:
- 50ef4db6a9: Fable findings 1 and 2 (below). Builds clean.
- The 3a commit (control-stream frames, see "3a state"). If its message
  says WIP, the Lean does not build yet: finish the steps listed there
  first.

### Fable findings on 3a56b23e1d: how each was handled

1. `supports` could be `False` (vacuous `Obligations`): fixed in
   50ef4db6a9. `Obligations.supported : ∃ config n, ConfigValid config ∧
   NegotiatedValid config n ∧ impl.supports config`. Setup evidence is left
   out on purpose: the obligations are stated for every trust, and a trust
   that admits nothing is the trust's emptiness, not the engine's. `start`,
   `startBounded`, `startFloor` no longer take `supports` (they never
   needed it), so `zero_capacity_rejected` holds for every engine again;
   `unsupported_rejected` shows an engine supporting nothing fails the
   contract. Instance: `rust_supported` (every build at or above
   1030/11/16386, via `supported_mono`) and `rust_server_supported`.
   The stronger fix (declared machine limits, `supports` defined in the
   spec) is open: it fits naturally with step 2's item counts in
   `Output.Capacity` (decision 6), when the capacity becomes the declared
   limit.
2. No witness of the accepting branches of `live_stop_reading` and
   `live_cancel_request`: fixed in 50ef4db6a9. `stop_reading_some` and
   `cancel_request_some` name the successor; `handle_taken` (Witness.lean)
   takes a step with wire choices through `handle`; `cancel_run`
   (CancelRuns.lean) runs new, control stream, PeerOpen 0, StopReading 0,
   CancelRequest 0 H3_REQUEST_REJECTED, ending in `Rel` with the named
   states, and the spec's `Run`. `read_stopped_facts`: STOP_SENDING
   H3_NO_ERROR, receiving closed; `request_rejected_facts`: RESET_STREAM
   H3_REQUEST_REJECTED with no second STOP_SENDING, upper
   `.cancelled 0 .requestRejected true`. Concrete: `example_cancel_run`
   (110/27/16386, no table) and `example_table_cancel_run`
   (`tableServerConfig`, SETTINGS_QPACK_MAX_TABLE_CAPACITY 34: the abandon
   branch, a Stream Cancellation owed, no second one on reject).
3. Refusal branches of `live_cancel_request` rest on `clientRequests` and
   `processed = false`: confirmed, open. It is true of today's Rust (no
   client request rows, no processed flag). When client requests (3c) or
   field sections (3b) land, `row` must carry `processed`,
   `clientRequests` goes, and both refusal branches are re-proved against
   `CanCancelRequest`. Until then a client cancel and a processed-request
   cancel are uncovered.

### Gates

The Mac gate is paused (coordinator, 12:15) and the brief says never use
the Mac; local `cargo xtask verify` is OOM-killed in xtask's scope and the
coordinator says not to run it. Checks this round: `lake build --wfail` of
the whole package (`engine-http3-target/lakep.sh`), cargo test, clippy -D
warnings, fmt, `cargo xtask aeneas core engine-http3` and `--check`.

### 3a state (control-stream frames)

Rust (`src/lib.rs`, tests pass, clippy clean, translated with no axioms):
`Event::Frame { stream, frame: PeerFrame, reject_duplicates }`,
`PeerFrame` = SETTINGS (a `SettingsFrame` summary: the kept values,
`reserved`, `distinct`), GOAWAY, MAX_PUSH_ID, CANCEL_PUSH, unknown/reserved
type with a length. `prepare_frame`, `control_frame`, `first_settings`,
`goaway`, `max_push_id`, `unknown_frame`, `request_frame`. New fields
`peer_settings`, `settings_received`, `peer_goaway`, `peer_maximum_push`,
`remembered` (and `Setup.remembered`); `Upper::Goaway`; bidirectional
allocation refuses after a peer GOAWAY (`CanAllocate`); `restart` resets the
peer fields.

Lean:
- `Core` holds the five fields for real; they left `Unfilled`
  (`peerSettings`, `settingsReceived`, `peerGoaway`, `peerMaximumPush`).
  `new_starts` takes the remembered SETTINGS (`SetupRel`, `setup_exists`
  from `NegotiatedValid`); `StartedBy` quantifies the setup.
- `EventRel (.Frame ..)` via `FrameRel`. FrameRel currently also requires
  the frame to be decodable (varint integers, unknown type not a defined
  one): those Rust events with no spec input are unrelated, not refused by
  proof. Next: a `decode_facts` lemma (from `decodePeerFrame`/
  `checkPayload`: decoded GOAWAY/MAX_PUSH_ID/CANCEL_PUSH values are below
  2^62, an unknown frame keeps the raw type and payload and its type is
  reserved or undefined), then move those conditions out of `FrameRel`
  and prove the `frame_fits` refusal as "no spec step". The same lemma
  gives `step_representable` its `frame` case.
- FrameDecode.lean: the raw frame for each named frame (shortest
  encodings; `params_wire` reads SETTINGS back), `frame_core`.
- Frame.lean: helper specs, `receive_eq`, `receive_control` (on the control
  stream `receiveFrame` is `controlFrame`), `receive_request`,
  `goaway_fold` (GOAWAY cancels no kept row), `frame_none`, `frame_step`.
- FrameStep.lean: `frame_error`, `unknown_prepared`, `max_push_prepared`,
  `goaway_prepared` built.
- Still to write: `settings_prepared` (first SETTINGS: reserved/duplicate →
  H3_SETTINGS_ERROR; remembered table changed → decoder stream error;
  early-accepted incompatibility → H3_SETTINGS_ERROR; else
  `{putStream a w {r with settingsSeen := true} with settingsReceived :=
  true, peerSettings := settingsValues ss}` with `set_core`), then
  `live_frame` (find_row; no row / not receiving / not control-or-request:
  `frame_none`; control: seen? × frame kind; request: `receive_request`),
  the `Frame` arm of `live_prepared`, the `Frame` cases of
  `live_not_drain` and `input_ready_spec` (`obtain ⟨_, _, _, _, rfl⟩`),
  `eventRel_unique` for frames (needs `settings` injective), and the 3a
  witness runs (client takes SETTINGS and `peerSettings` changes; GOAWAY
  before SETTINGS closes with H3_MISSING_SETTINGS: DATA cannot be named
  until 3b; a server takes GOAWAY).
- Still to do in 3a after that: `sendGoaway` and `gracefulClose`.
- SETTINGS size cap (coordinator decision): with the summary event the
  engine does constant work per SETTINGS; the quadratic duplicate check
  is the frame reader's (step 5 adapter). The cap goes in with the adapter:
  an engine-spec MAY step (RFC 9114 section 10.5) closing with
  H3_EXCESSIVE_LOAD above a configured entry count. Changing
  `controlFrame` touches about 50 spec files; a separate alternative is
  cheaper.

## Round 4 record (kept for reference)

The spec's `Event` has 56 constructors (`Http3EngineSpec.lean:2887`; the
brief says 58). The Rust `Event` has 28, one per spec constructor, and every
one has a two-sided step theorem (`prepare_prepared` in `Live.lean`,
`handle_refines` in `Handle.lean`) over `Rel`:

sendOpportunity, openQpack, allocate, abandonAllocation, retireStream,
opened, openFailed, peerOpen, prefix, unknownData, malformed, finish, reset,
stop, stopReading, cancelRequest, tick, transportActivity, earlyOutcome,
earlyRestarted, excessive, keepalive, idleClose, abortConnection,
transportClosed, originInvalid, serviceUnavailable, drain.

`step_representable` (`Representable.lean`) covers all 28: every input in
the machine domain (`InDomain`) that the spec steps on from a related state
has a Rust event.

Missing (no Rust, no theorem), 28: frame, dataChunk, pushId, sectionPrefix,
sectionRequired, sectionComplete, sectionTooLarge, encoder, decoder, resume,
request, headers, data, finishSending, promise, openPush, increasePush,
cancelPush, cancelReceivedPush, sendGoaway, encode, feedback, sendUnknown,
openUnknown, expirePush, retirePush, tunnelFailure, gracefulClose.

Round 4 commits:
- bbc0852c12: owner decision 1 in the engine spec's `Interface` (below);
  Fable findings 1 and 2; `stopReading` (RFC 9114 section 4.1.1,
  `StopReading.lean`).
- 14bda188b5: `cancelRequest` (RFC 9114 sections 4.1.1 and 8,
  `CancelRequest.lean`). A server's request rows are never processed in
  this engine yet, so `CanCancelRequest` admits only H3_REQUEST_REJECTED;
  the row's `peer_asked_rejected` is now set by an input (brief correction
  7 closed).

Only the axioms propext, Classical.choice and Quot.sound.

Checks at the last commit: cargo test, clippy -D warnings, fmt;
`cargo xtask aeneas core engine-http3` and `--check`; `lake build --wfail`
of the whole package (`engine-http3-target/lakep.sh`); main's gate
`cargo xtask verify engines/http3/verification` (`engine-http3-target/gate.sh`,
record `verify-runs/1795031192319625514.json` names this worktree and
14bda188b5).

## Spec changes this round (engine spec `Interface` only; protocol spec untouched)

Owner decision 1 (supported domain, machine limits only):
- `Interface.Engine.supports : Config → Prop`. `Engine.Reachable.start`
  requires it. `Obligations.start`, `startBounded` and `startFloor` are
  stated for supported configurations. Fixture engines in the spec
  (`admissionExample`, `Satisfiable.model`, `Instructions.engine`,
  `Scalars.receiver`, `Streaming.receiver`) support every configuration.
- `InDomain : Event → Prop`: a `tick` reading is below 2^64 ms (about 584
  million years). Every other natural number in an input is already bounded
  by a varint or by the state it names. `Obligations.prepareComplete` takes
  `InDomain event`.
- Theorems that gained a premise because of this: `initialized_reachable`,
  `start_run`, `startup_ready`, `zero_capacity_rejected` (supports);
  `reachable_ticks`, `reachable_drain_then_tick` (`now < 2 ^ 64`). No proof
  became trivial; the generic theorems discharge `InDomain` by `trivial` for
  their concrete inputs.
- Non-vacuity (`Supported.lean`): the spec's default configuration
  (`Examples.config`) is supported by the 1030/11/16386 build, the example
  server by 110/27/16386; `start` of each is `.running st` with
  `Http3.new … = ok (some st.s)`; the default start is `Reachable` under
  `Examples.setupTrust`.
- Fail-closed past the clock limit: a reading of 2^64 or more has no Rust
  `Event` (`u64`), so nothing past the domain reaches the engine.

## Fable findings on 22e2c19aa2: how each was handled

1. `Supports` with no inhabitant: fixed in bbc0852c12. `Supports` is gone.
   The instance's `supports` is `Supported ROWS LOWER UPPER`, Fable's `fit`
   for the one configuration being run, carried by `Reachable.start`.
   `reachable_running` and `rust_prepareComplete` take no hypothesis on the
   trust. Witnesses as above.
2. `driveInst` returned the spec's choice: fixed in bbc0852c12. It returns
   `fromRust` of the event `Http3.drive` returned; `rust_drive` now carries
   the event identity (`fromRust_of`, and `dispatch_known`: the scheduler
   never chooses `unknownData`).
3. `Unfilled` pin: open, as planned. Each new constructor removes its fields
   from `Unfilled` and its conjunct from `ServiceCovered`; nothing is cited
   as refinement of the whole spec until `Unfilled` and `Representable` are
   gone (step 4). The missing witness (a server with nonzero local table
   capacity takes `Reset` on a request row, then drains the Stream
   Cancellation; also `malformed`, FIN on a request row) is open: it belongs
   with the 3a witness runs (next round's first step), and needs an example
   configuration with `decoder_required := true`.
4. `StartupOutput` admits `.reset`/`.stop` (H3-1): no fix, owner informed by
   this note: the startup barrier is weaker than on main.
5. `CoreStep.ignored` length bound: no fix.

## Astra review findings (`reviews-62b/findings/rebuild-engine-http3.md`)

- **H3-1** (must-fix): confirmed and fixed in 11af93222b (round 3). Its open
  part, progress from every reachable pre-control state, is brief step 4.
- **Decision: SETTINGS size**: confirmed (RFC 9114 sections 7.2.4.1 and
  10.5); not implemented because the engine takes no frame yet. It is part
  of 3a's SETTINGS receive.
- **Strict lints**: not due; main does not contain `rebuild/lints`.
- **HTTP3-D1** (descriptor and byte counters): partly confirmed. The
  separation of descriptors from octets is owner decision 6 (item counts in
  `Output.Capacity`), now decided, and is step 2's storage work below.
  Rejected for the current tree: "a full deque with mandatory budget left
  has nowhere to enqueue". Every command and notice charges at least one
  unit, and `Fits` sizes the deques to the charge capacities (`LOWER ≥
  lower + mandatory`, `UPPER ≥ upper`), so a reserved commit always has a
  slot (`command_core`, `notify_core`). That stops holding once octets leave
  the charge, which is why decision 6 adds item counts.
- **HTTP3-D2**: (a) pinned QPACK/push fields discharge service cases:
  confirmed, = Fable finding 3, open. (b) a real Rust start for each
  supported setup: fixed in bbc0852c12 (`Supported`, `start_supported`;
  `refused` is unreachable from `Reachable`). (c) no ghost successor for a
  missing Rust result: rejected. `beyond` is only `commit` of an
  over-capacity charge, which `Engine.step` never does (`step_running`);
  no reachable state is `beyond`. (d) legal inputs preview even when the
  plan cannot fit: already true (`prepare` is `some` whenever the spec steps,
  `reserve` alone refuses; `rust_prepareComplete`). (e) pending retains
  provider bytes, (f) eventual fit among several legal successors: open,
  step 5 and step 4 (H3-1 progress). (g) the unknown-chunk bound from
  stream offset plus length: confirmed as the stronger fact (RFC 9000
  sections 4.5 and 19.8); it belongs to the QUIC adapter (step 5). The
  current `VarInt bytes.length` is implied by it, so no real run is excluded.
- **HTTP3-D3** (a request through the frame reader and QPACK to validated
  fields, DATA and FIN; blocked reference, insert, resume, Section
  Acknowledgment; bounds before materialization): confirmed as missing
  functionality. It is brief 3b, 3d and step 5, with their witness runs.
  Open.

## Next, in the brief's order

1. **3a control stream** (next round's first work, so that sendGoaway and
   gracefulClose come back): `frame` on a control row (`receiveFrame`,
   `processFrame`, `controlFrame`) with the SETTINGS size cap; `sendGoaway`
   and `gracefulClose` together. `sendGoaway` on a server walks the rows and
   cancels unprocessed requests at or above the bound (`cancelStream` with
   H3_REQUEST_REJECTED, the same plan as `Reject`): a loop with an
   invariant over `Http3Rows.Holds`. Witness runs: a client takes the peer's
   SETTINGS; DATA as the first control frame closes with
   H3_MISSING_SETTINGS; a server sends GOAWAY, drains, takes
   `gracefulClose`; plus the Fable 3 witness above. A server run that takes
   `StopReading` and `CancelRequest` belongs with the 3c witnesses.
2. **Step 2, storage and layout** (decision 6 is now made: item counts in
   `Output.Capacity`, `lowerItems`/`upperItems`, in `Bounded` and
   `reserve`; deques of descriptors; octets in provider ranges and one
   fields arena; read `engines/http2/src/octets.rs` first and ask for it to
   move to core). Split `src/lib.rs` (about 2,800 lines) into `control.rs`,
   `receive.rs`, `send.rs`, `qpack.rs`, `push.rs`, `close.rs` with
   `Transition` sub-enums; constant-time row lookup; every field the missing
   constructors need in `Row`, `Http3`, `Rel`, shrinking `Unfilled`. The
   FIN `Cancel` and the application `Reject` transitions are both
   `cancelStream`; merge them into one transition with an error and plan
   when `send.rs`/`close.rs` exist. `rel_unique` from here on. The split
   renames every translated function (module paths), so do it in one
   commit with the proof renames.
3. 3b request receive, the rest of 3c, 3d QPACK dynamic table, 3e push.
4. Step 4: `write` against `WriteAllowed`; delete `Unfilled`; drop
   `Representable`; progress from reachable pre-control states (H3-1);
   then `rust_obligations` (`Obligations trust (rustEngine …)`, now stated
   under `supports` and `InDomain`).
5. Step 5: `StreamingObligations`.

Brief correction 6 (`idempotent_empty`) stays open until 3b stores request
fields.

## For the QUIC adapter lane (brief, unchanged)

QUIC `opened` has no request ticket (pair in order); `reset`/`peerStopped`
carry raw codes; `connectionClosed` does not separate the seven
`CloseCause`s; QUIC `readable`, `writeBlocked`, `closed`, `Action.retire`
and HTTP/3 `transportActivity`, `Lower.keepalive` have no counterparts;
QUIC delivers `data id offset span`, HTTP/3's chunk and section events
come from the step 5 byte adapter. The unknown-stream chunk bound comes from
the stream offset (HTTP3-D2 g).

## Numbers

Not rerun. The brief's DATA, HEADERS and `size_of` benchmarks at
`field_max` 16384 and 100 rows wait for those paths and step 2's storage.

## Lean patterns that cost time here

- `case ctor a b c =>` names the last fields; `CoreStep` constructors whose
  state is an index take one name fewer than they print (`stopReading _ _
  valid`, `cancelRequest _ _ valid`).
- `Result` is coinductive: no `match` on it in a definition; use
  `if h : ∃ o, f = ok o then Classical.choose h else ...`. To use
  `Classical.choose_spec` with a known value, chain equations
  (`(Classical.choose_spec hx).symm.trans hdr`), never `rw` inside it.
- `set x := e` then `cases x`: a goal built later from unfolded `e` keeps
  `e`; `rw [← hx]` first.
- `simp` unfolds `putStream`/`emit` before `deferred_putStream`/`deferred_emit`
  can fire: rewrite with those first.
