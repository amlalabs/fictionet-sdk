# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(3b1fbe3413) is merged in. The brief is the "HTTP/3" section of
`crm/ideas/rust-engines-review-fable-20261118.md`, with its header rules
and cross-engine findings. Round 4 ended at cacf981693.

## Where it stands

The Rust `Event` type has 27 of the spec's 58 `Event` constructors, so
every theorem below is partial in the sense of rule 1. The missing ones:
frame, dataChunk, pushId, sectionPrefix, sectionRequired, sectionComplete,
sectionTooLarge, encoder, decoder, malformed, resume, request, headers,
data, finishSending, promise, openPush, increasePush, cancelPush,
cancelReceivedPush, cancelRequest, stopReading, sendGoaway, encode,
feedback, sendUnknown, openUnknown, expirePush, retirePush,
tunnelFailure, and gracefulClose (removed in round 4: its refusal was
proved only through `Unfilled.sentGoaway`; it returns with GOAWAY).

Over those 27 the theorems are proved, both sides, over the whole Aeneas
translation (`engines/http3/verification/Http3EngineRefines/`):

- `prepare_prepared` (`Live.lean`): `prepare` gives `none` exactly when
  the spec has no `Step` (or a `RequestEnding` gap: FIN and RESET_STREAM
  on a request row), and `some (t, ch)` with a spec `Step` whose queue
  charge is `ch`; within capacity, `commit` reaches a related state.
- `handle_refines` (`Handle.lean`): `handle` is `Engine.submit`.
- `drive_dispatch` (`Drive.lean`): for every covered opportunity
  (`Covered`: lower and upper drains, and service turns where no decoder
  feedback is owed and no push awaits retirement), an offered event is
  one `handle` takes (`handle` returns `Ok`, the spec steps, `Rel`
  holds), and no offer means `dispatch` chose nothing or `handle`
  refuses its choice with the state unchanged. `ready_handle` proves
  `ready` and `handle` agree. The Rust `Opportunity` has no `Resume` or
  `Expire` (removed in round 4, same reason as gracefulClose).
- `new_starts` (`New.lean`): `Rel` to `initial`, `Output.Floor`, and now
  `ScalarValid` on the `some` side.
- Witness runs (`Runs.lean`, `Witness.lean`): `witness_run`/`example_run`
  (startup and the drain of the open request); `client_run` and
  `example_client_run` (control opens as 2, type and SETTINGS queued and
  drained, PeerOpen 3, Prefix 3 0: ends with localControl 2, peerControl
  3, streamIds [2, 3], nothing queued); `server_run` and
  `example_server_run` (control on 3, PeerOpen 0 request row, PeerOpen 2,
  Finish 2 before its type, `drive .Service` picks RetireStream 2 and
  `handle` takes it: ends with the control and request rows,
  messages = 1). `step_unique` gives the single successor of a step whose
  added commands no error alternative or wire choice can come from.
  `Core.floor` (capacity meets `Output.Floor`) is a new invariant.
- Request-row STOP_SENDING (`Terminal.lean`, `live_stop`): two-sided;
  `peer_code_spec` proves `peer_code` against `peerCode`/`codeMeanings`
  for every code.

Only the axioms propext, Classical.choice and Quot.sound.

Checks at cacf981693: cargo test, clippy -D warnings, fmt;
`cargo xtask aeneas --check core engine-http3`; `lake build --wfail` of the
whole package; main's gate `cargo xtask verify engines/http3/verification`
(record `engine-http3-target/verify-runs/1795013488161506950.json` names
this worktree at cacf981693).

## Fable round-3 findings: verdicts

1. One-sided step (`RequestEnding`): partly fixed. STOP_SENDING on a
   request row is written and proved (cacf981693); `.stop` left
   `RequestEnding`. FIN and RESET_STREAM on a request row are open: next
   item below.
2. Pinned-relation cases of `drive`: fixed by splitting (ef1ba4ad3a).
   `schedule_spec`/`drive_dispatch` take `Covered c a o`; the QPACK
   feedback and push-retirement service branches are hypotheses
   (`ServiceCovered`), not consequences of `Unfilled`. `Resume`,
   `Expire` and `GracefulClose` are gone from the Rust until their state
   exists.
3. Weak witness: fixed (81ae92515c), both runs as Fable specified, the
   server run with an engine-picked retirement through `drive`.
4. `Driven` weaker than its docstring: fixed (ef1ba4ad3a), stated as Fable
   wrote it, with the refusal reason kept on the `none` side.

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-http3.md`)

- **H3-1** (must-fix): confirmed and fixed in 11af93222b (round 3). The
  "progress from reachable pre-control states" part is open (below).

## Next, in this order

1. **Finish Fable finding 1: FIN and RESET_STREAM on a request row.**
   Spec: `receiveFinish` → `processFinish` (phase initial, server:
   `cancelStream … .requestIncomplete`), `receiveReset` (server: row
   stops receiving, phase abandoned, `abandon`, `.requestAborted id`).
   Both call `abandon` (RFC 9204 section 4.4.2), so they need:
   - Rust: `feedback: Deque<u64, LOWER>` (streams owed a Stream
     Cancellation), `Lower::StreamCancel { decoder, stream }`
     (`.decoder d (.streamCancel id)`, mandatory, charge 1),
     `Upper::Cancelled { stream, error, retry }` and
     `Upper::RequestAborted(stream)`, Row fields `receiving_abandoned`,
     `cancellation_notified`, `decoding_abandoned`; `row_retirable`
     gains `| cancellation_notified`.
   - `retry` is `decide (RetrySafe c r false)` = the owner's
     `c.http.idempotent []` (no request fields yet): a config bit with a
     `ConfigRel` field `(cfg.x = true ↔ c.http.idempotent [])` until
     item 3 brings fields and an owner callback.
   - Feedback flush: `sendOpportunity` is `flushFeedback (requestStartup
     s)`, `nextCritical` asks for the decoder when feedback is owed, a
     decoder `opened` is `flushFeedback (startup …)`, and `dispatch
     .service` offers `sendOpportunity` when the decoder exists and
     feedback is owed. Then `ServiceCovered` drops `feedback = []`.
   - Relation: fold `Output.deferred` into the mandatory charge
     (`Core.mandatory`, `ChargeOf`: `mandatoryCharge lower + deferred`;
     a flush then moves reservations without changing the charge, as
     `feedbackTransfer` does). `ChargeOf`'s last conjunct becomes
     `outstanding = 0` only. `Unfilled.qpack` becomes "every QPACK field
     but `feedback` is initial"; add `Core.feedbackHeld` (deque holds
     ids, `a.qpack.feedback = ids.map (·, 0) streamCancel`). Then delete
     `RequestEnding`, the `∨ RequestEnding` in `Prepared`/`Handled`, and
     `requestsOpen`'s `receivingOpen = true` part.
2. **Lookup in constant time** (Rust first). `Rows::find` scans; data
   chunk cost grows 144 → 216 instructions from 1 to 16 rows.
3. **Control stream** (RFC 9114 sections 7.2.4, 7.2.8, 6.2.1), as round 3
   wrote it: `Event::Frame` with an owned `Frame`, `receiveFrame`,
   `processFrame`, `controlFrame`; fills `peerSettings`,
   `settingsReceived`, `peerGoaway`, `peerMaximumPush`.
4. Brief items 2 to 9 (request stream, QPACK, application sends, GOAWAY
   and close, push, the byte adapter, then `Obligations`,
   `StreamingObligations`, `Machines.Refines` and `Starts`).
5. Progress from every reachable pre-control state (H3-1's open part).
6. The brief's witness runs once their events exist: a client GET with a
   dynamic entry and the Section Acknowledgment; a blocked section, the
   insert, `resume`; a server GOAWAY with an in-flight request; a control
   stream whose first frame is not SETTINGS.

## Spec changes

None this round. Round 3: H3-1 (`StartupOutput` admits `.reset` and
`.stop`). DNS decision 6 (the draw slot) is not this engine's.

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
