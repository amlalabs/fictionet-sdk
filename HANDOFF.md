# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(3b1fbe3413) is merged in. The brief is the "HTTP/3" section of
`crm/ideas/rust-engines-review-fable-20261118.md` (round 3), with its
header rules and cross-engine findings.

## Where it stands

The Rust `Event` type has 28 of the spec's 58 `Event` constructors, so
every theorem below is partial in the sense of rule 1. The missing ones:
frame, dataChunk, pushId, sectionPrefix, sectionRequired, sectionComplete,
sectionTooLarge, encoder, decoder, malformed, resume, request, headers,
data, finishSending, promise, openPush, increasePush, cancelPush,
cancelReceivedPush, cancelRequest, stopReading, sendGoaway, encode,
feedback, sendUnknown, openUnknown, expirePush, retirePush, tunnelFailure.

Over those 28 constructors the top theorems are proved, both sides, over
the whole Aeneas translation (`engines/http3/verification/Http3EngineRefines/`):

- `prepare_prepared` (`Live.lean`): for every Rust event, `prepare` gives
  `none` exactly when the spec has no `Step` (or one of the `RequestEnding`
  gaps below), and `some (t, ch)` with a spec `Step` whose successor's
  queue charge is `ch`; when `ch` is within the capacity, `commit` reaches
  a related state.
- `handle_refines` (`Handle.lean`): `handle` is the spec's `Engine.submit`.
  Taken: a spec `Step` to a state `Rel` relates. Refused: the state is
  unchanged and the refusal is `Output.refusal`, because the spec has no
  step (or a `RequestEnding` gap) or its successor breaks `Output.Bounded`.
- `drive_dispatch` (`Drive.lean`): `drive` is `Engine.dispatch`. `schedule`
  equals the spec's `dispatch` for every opportunity (drains within
  `lowerAllowance`, control start, `retireCandidate`, nothing for resume
  and expiry); offered means the spec steps to a bounded successor.
- `new_starts` (`New.lean`): an engine from `new` is `Rel` to `initial c n`
  and its capacity meets `Output.Floor`; `None` means the scalar part of
  `ConfigValid`, the floor, `Fits` or the varint range fails.
- `witness_run`, `example_run` (`Witness.lean`): from `new`, `handle` takes
  the startup turn and the provider's drain of the control open request,
  and the two steps are the spec's `Run` from `initial`. `example_run`
  instantiates it on the spec's `Examples.config` at
  `Http3<1030, 11, 16386>`. Only the axioms propext, Classical.choice and
  Quot.sound.

Checks at the last commit: cargo test, clippy -D warnings, fmt;
`cargo xtask aeneas --check core engine-http3`; `lake build --wfail` of the
whole package; main's gate `cargo xtask verify engines/http3/verification`
(record `engine-http3-target/verify-runs/1795011449018014001.json` names
this worktree at 2af106c0ef).

### Gaps the theorems name

- `RequestEnding`: FIN, RESET_STREAM and STOP_SENDING on a request row
  (RFC 9114 sections 4.1 and 4.1.2) need message processing, so `prepare`
  returns `none` there although the spec may step. Closed by brief item 4.
- `Unfilled` in `Model.lean` relates the fields no Rust event changes yet to
  their initial values: pushes, push permissions, peer SETTINGS,
  settingsReceived, GOAWAY both ways, goawayFloor, deferred control, push
  maxima, QPACK state, pushCount. Rule 3 is not met until the events that
  change them exist. Each item below replaces one `Unfilled` field with a
  real relation.
- `Obligations` (`Http3EngineSpec.lean:5612`), `StreamingObligations`,
  `Machines.Refines` and `Starts` are not instantiated: `prepareComplete`
  needs all 58 constructors. The theorems above are the per-call pieces
  those obligations will be assembled from (start = `new_starts`,
  prepareSound/prepareComplete = `prepare_prepared` + commit, drive =
  `drive_dispatch`).
- Progress from every reachable state before the control stream opens is
  not proved; the witness proves it from `initial`.

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-http3.md`)

- **H3-1** (must-fix, optional STOP_SENDING commands block control-stream
  startup): confirmed and fixed in 11af93222b. Re-confirmed with the test
  `stops_before_control_do_not_block_startup` (seven held stops, mandatory
  capacity 12, fails on the old rule). Spec change: `StartupOutput` also
  admits `.reset` and `.stop` (QUIC frames, RFC 9000 sections 19.4 and
  19.5; SETTINGS stays the control stream's first frame, RFC 9114 section
  6.2.1); the Rust `startup_output` matches; `Drain.lean` proves the drain
  rule against it. No other mandatory command can be queued before control
  in this engine: QPACK stream opens, SETTINGS and keepalive (a client with
  request rows) all need the control stream first. The reviewer's
  "progress from reachable pre-control states" is open (above).

## Next, in the brief's order

1. **Lookup in constant time** (Rust first, still open). `Rows::find`
   scans the live order array, so a data chunk costs 144 instructions with
   one peer row and 216 with sixteen (numbers below). Cross-engine finding
   6: a keyed table with constant-time lookup, proved once in core. The
   found position is already carried from `prepare` to `commit`.
2. **Control stream** (RFC 9114 sections 7.2.4, 7.2.8, 6.2.1). Add
   `Event::Frame { stream, frame, reject_duplicates, reject_excess, repair }`
   with an owned `Frame` the codec gives (settings as a fixed-capacity list
   of (id, value), goaway id, max push id, cancel push, unknown type and
   length). The spec path: `CoreStep.frame` (`Http3EngineSpec.lean:3120`)
   through `receiveFrame` (`:1766`, row lookup, placement errors,
   `PrefixValid`, blocked sections) into `processFrame` and `controlFrame`
   (`:1640`): SETTINGS first else H3_MISSING_SETTINGS, second SETTINGS
   H3_FRAME_UNEXPECTED, `SettingsWellFormed` and duplicates H3_SETTINGS,
   table capacity change H3_QPACK_DECODER_STREAM_ERROR, early-data
   compatibility; GOAWAY ids (client: multiple of 4, never increasing,
   H3_ID_ERROR) and `goawayStream` over every row; MAX_PUSH_ID (server
   only, never decreasing); CANCEL_PUSH; reserved types 0x02, 0x06, 0x08,
   0x09 and DATA, HEADERS, PUSH_PROMISE on control H3_FRAME_UNEXPECTED;
   unknown types counted (`receiveUnknown`). This fills `Unfilled`'s
   peerSettings, settingsReceived, peerGoaway and peerMaximumPush with real
   relations; `Row.settings_seen` already exists. The pushes and
   pushIds parts of GOAWAY and CANCEL_PUSH are trivially empty until item 8.
3. Brief items 2 to 9 as written (request stream, QPACK, request rows
   ending, which closes `RequestEnding`, application sends, GOAWAY and
   close, push, the byte adapter, then `Obligations`,
   `StreamingObligations`, `Machines.Refines` and `Starts`).
4. Witness runs the brief asks for, once their events exist: a client GET
   with a dynamic entry and the Section Acknowledgment; a blocked section,
   the insert, `resume`; a server GOAWAY with an in-flight request; a
   control stream whose first frame is not SETTINGS.

## Spec changes

This round: the H3-1 change above (`StartupOutput` admits `.reset` and
`.stop`), commit 11af93222b, every spec module rebuilt with `--wfail`. DNS
decision 6 (the draw slot) is not this engine's.

## Numbers

`cargo bench -p fictionet-engine-http3 --bench engine` (divan and
bench-support, `taskset -c 2`), instructions per item at e45a30ecf8,
`Http3<128, 64, 128>` (10336 bytes; Row 5, Lower 32, Upper 40, Event 40):

| Workload | Per item |
|---|---|
| unknown-stream data chunk, 1 peer row live | 144 |
| the same, 8 peer rows | 178 |
| the same, 16 peer rows | 216 |
| one peer stream's six events, 8 rows live | 222 |
| one allocation's three events | 436 |
| a whole startup, every item taken (per call) | 5156 |

The growth with live rows is the linear `Rows::find` (item 1). The brief's
DATA-byte, HEADERS and QPACK workloads wait for those paths.

## Lean patterns that cost time here

- `{ h with ... }` for a `Core` of a changed state: give `unfilled` by
  `unfilled_of h.unfilled` (macro in `Ops.lean`).
- A translated `let (a, b) := (x, y)` (or a `match` on a pair) is not
  reduced by `simp only` and not by `rfl` (binds on `Result` do not
  unfold). Give the result as an explicit witness and prove the equation
  with full `simp [lemmas]`, or obtain the recursive call's result and
  close with `by rw [← e]; simp`.
- `Result` is coinductive in this Aeneas: `cases` on `ok x = ok y` fails;
  use `simp only [ok.injEq] at h; subst h`.
- Spec definitions built `by classical` (`retireCandidate`, `dispatch`,
  `startupPrefix`) need `classical` at the start of the proof so `decide`
  elaborates with the same instance.
- Name clashes break the translation: a Rust parameter named like a module
  (`rows`) and a free function named like a method in the same namespace.
- A loop in a `&self` method of the engine translates to a function of
  every field (`retire_candidate` had 35 parameters); put it in a free
  function over the rows (`first_retirable`).
- Build with `engine-http3-target/lake.sh <log> <targets>`; read errors with
  `engine-http3-target/errs.sh <log>`; Rust checks with
  `engine-http3-target/rust.sh <log> [aeneas]`; the gate with
  `engine-http3-target/gate.sh`.
