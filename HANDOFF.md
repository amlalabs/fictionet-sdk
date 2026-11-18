# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(4d4f8eb6c6) is merged in. The brief is the "HTTP/3" section of
`crm/ideas/rust-engines-review-fable-20261118.md` (round 3), with its
header rules and cross-engine findings.

## Round 3: what changed

The "Rust first" items of the brief are done in the Rust:

- **Per-event plan with `Output.reserve`.** `handle` is the spec's
  `Engine.submit`: `prepare` (pure) returns `None` when the spec has no step,
  else the `Transition` and the queue `Charge` after it; `reserve` checks the
  charge against `Config.capacity` exactly as `Output.reserve`; `commit` makes
  the transition. Refusals are `Output.refusal` (`Invalid`, `Busy`,
  `Pending`). Charges are counters (application, mandatory, upper), so the
  check is constant time. The old "two free slots each way" rule is gone.
- `new` refuses a configuration whose rows and capacity the types cannot
  hold, or whose capacity is below `Output.Floor` (`fits`): no push into a
  queue or the rows ever fails.
- **Engine-picked retirement.** `drive(Opportunity)` is the spec's
  `Engine.dispatch`: drains, the control-stream start, and the first finished
  row in spec order (`retireCandidate`).
- **Lookup.** `src/rows.rs`: rows in fixed slots, spec order in an array of
  slot numbers. `prepare` finds the row once and passes its position to
  `commit` in the `Transition`.
- `Deque` is in core (previous round). `Event::Drain` is the spec's `drain`;
  `pop_lower`/`pop_upper` go through it.

Proofs, rebuilt for the new layout (`engines/http3/verification/Http3EngineRefines/`):

- `Rows.lean`: every `rows.rs` function against a list of (id, row) pairs.
- `Model.lean`: `Core` relates every spec `Connection` field. The fields no
  event of this engine changes yet are related to their initial values in
  `Unfilled` (pushes, push permissions, peer SETTINGS, settingsReceived,
  GOAWAY both ways, goawayFloor, deferred control, push maxima, QPACK state,
  pushCount). `Rel = Core + Output.Bounded`. `Prepared` is the two-sided step
  statement: `none` means no spec `Step` (or one of the named gaps in
  `RequestEnding`); `some (t, ch)` gives a `Step`, `ChargeOf ch`, and, when
  the charge fits, `commit` to a related state.
- `Ops.lean`, `Steps.lean`: queue operations with charges, `step_core`,
  `no_step`, the connection error.
- `Clock.lean`: `Prepared` for tick, transportActivity, excessive,
  abortConnection, transportClosed, originInvalid, serviceUnavailable,
  gracefulClose, keepalive, idleClose.
- `Reads.lean`, `Startup.lean`, `Alloc.lean`: `Prepared` for sendOpportunity,
  openQpack, allocate, abandonAllocation. `Core.ticketFloor` (the next ticket
  is at least 3) was added for the application request tickets.
- `OpenFailed.lean`: `Prepared` for openFailed (critical and application).

## Not finished, in order

1. `Prepared` for the remaining events of this Rust `Event` type:
   opened (critical and application), peerOpen, prefix, unknownData,
   finish, reset, stop,
   retireStream, earlyOutcome, earlyRestarted, drain. The old proofs of the
   step side (commit `7822ab39ee`, `Http3EngineRefines/{Allocate,Opened,
   Allocation,Peers,Prefix,Terminal,Retire,Early}.lean`) show the reasoning;
   they were written against `handle = ready + dispatch` and core `Table`.
   Startup of a critical stream adds a row: the room comes from
   `Core.localRows` (`localRowSlots = 3`) and `Fits.rows`.
2. The top theorems over these: `prepare` (closed → only drain; not
   `InputReady` → none; else `prepare_live`), `reserve ↔ Output.Bounded`,
   `handle` (taken → `Step` and `Rel`; refused → state unchanged, and
   `Output.refusal` with no step or an unbounded successor), `drive` =
   `Engine.dispatch`, and `starts` for `new`. The witness run
   (`Http3EngineRun.lean`) was removed with the old proofs; redo it through
   `handle`.
3. Then the brief's list from item 1 (control stream: SETTINGS,
   GOAWAY, MAX_PUSH_ID, CANCEL_PUSH, reserved and unknown types), which
   needs the byte/field-carrying `Event` constructors and fills `Unfilled`.
   The Rust `Event` has 28 of the spec's 58 constructors (rule 1); the
   missing ones are frame, dataChunk, pushId, sectionPrefix,
   sectionRequired, sectionComplete, sectionTooLarge, encoder, decoder,
   malformed, resume, request, headers, data, finishSending, promise,
   openPush, increasePush, cancelPush, cancelReceivedPush, cancelRequest,
   stopReading, sendGoaway, encode, feedback, sendUnknown, openUnknown,
   expirePush, retirePush, tunnelFailure.
4. Brief items 2 to 9 as written.

## Spec changes

None this round. DNS decision 6 (draw slot) is not this engine's.

## Lean patterns that cost time here

- `{ h with ... }` for a `Core` of a changed state: give `unfilled` by
  `unfilled_of h.unfilled` (macro in `Ops.lean`); defeq on the substructure
  fails otherwise.
- Queue lemmas return `s'.config = s.config`; capacity bounds are stated on
  `capacity s.config` and need that equation to move to the next state.
- Give explicit `some (transition, charge)` witnesses; `⟨_, by simp ...⟩`
  leaves the transition unresolved.
- `cases hc` on a `CoreStep` with a fixed event: alternatives name only the
  non-index fields.
- `simp [Output.upper]` unfolds to a match; use the `upper_*` simp lemmas.
- Translated `!x` is `decide ¬x = true`; state `by_cases` on that exact form.
- Build with `engine-http3-target/lake.sh <log> <targets>`; read errors with
  `engine-http3-target/errs.sh <log>`.

## Numbers

`engine-http3-target/bench.sh` (perf stat difference of two iteration
counts, `taskset -c 2`; `Http3<128, 64, 128>`, critical rows and eight peer
rows live), round 3 against round 2:

| Workload | Round 2 | Round 3 |
|---|---|---|
| unknown-stream data chunk, per event | 123 | 167 |
| whole peer unidirectional stream (six events) | 1592 | 1313 |
| connection startup with every item taken | 3348 | 5549 |
| one local allocation (three events, three items) | 1421 | 1296 |

The data chunk pays for the plan (the `Option<(Transition, Charge)>`
return and the charge check); startup pays for `new` filling larger
queues (128 notification slots, as the floor needs `field_max + 2`) and the
rows order array. The divan move and the brief's DATA-byte, HEADERS and
QPACK workloads wait for those paths.
