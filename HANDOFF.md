# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(5d3e2f1069) is merged in. The brief is
`crm/ideas/lane-briefs-fable-20261118/http3.md` (Fable, 2026-11-18), with
the header rules of `crm/ideas/rust-engines-review-fable-20261118.md`.
This round ended at the commit that adds this file.

## Where it stands

The spec's `Event` has 56 constructors (the brief says 58; counted at
`verification/Http3EngineSpec.lean:2887`). The Rust `Event` has 26, one per
spec constructor. Every one of the 26 has a two-sided step theorem
(`prepare_prepared` in `Live.lean`, `handle_refines` in `Handle.lean`) over
`Rel`. Missing (no Rust, no theorem): frame, dataChunk, pushId,
sectionPrefix, sectionRequired, sectionComplete, sectionTooLarge, encoder,
decoder, resume, request, headers, data, finishSending, promise, openPush,
increasePush, cancelPush, cancelReceivedPush, cancelRequest, stopReading,
sendGoaway, encode, feedback, sendUnknown, openUnknown, expirePush,
retirePush, tunnelFailure, gracefulClose.

This round:
- 2d440ec525: the stopped round's work, finished. FIN before HEADERS and
  RESET_STREAM on a request row are two-sided (`RequestEnd.lean`,
  `Terminal.lean`); `RequestEnding` is gone. Owed Stream Cancellations live
  in a feedback deque, charged to the mandatory budget (`Output.deferred`)
  until the decoder stream sends them. The service branch that flushes them
  is a live case split (`startup_due_spec`). `Prepared` now also says commit
  keeps the configuration.
- 0e03e855cb: `Instance.lean`, the spec's `Interface.Engine` filled with the
  translated engine (`rustEngine`, states `Inst`: `running` with ghosts and
  `Rel`, `refused` for a configuration `new` refused, `beyond` for the
  spec successor of an input over capacity, which `Engine.step` never
  reaches). Proved: `rust_start`, `rust_startBounded`, `rust_startFloor`,
  `rust_prepareSound`, `rust_drive` (every opportunity), and
  `rust_prepareComplete` for `Representable` inputs under `Supports`.
  Spec change: `CoreStep.ignored` gains `lengthBound : VarInt bytes.length`
  (RFC 9000 section 16); Rust refuses `UnknownData` of 2^62 octets or more.
- c4c600cf92: `Event::Malformed` (brief 3a). Every fault `CodecFault` admits
  on a stream still read closes the connection (escalation, RFC 9114
  section 8; RFC 9204 section 2.2.3); others are refused. Two-sided
  (`live_malformed`).
- c61eabc1e3: `step_representable` (`Representable.lean`) covers every Rust
  event but `tick`.

Only the axioms propext, Classical.choice and Quot.sound.

Checks at the last commit: cargo test, clippy -D warnings, fmt;
`cargo xtask aeneas core engine-http3` and `--check`; `lake build --wfail`
of the whole package (build with `engine-http3-target/lakep.sh`, which
points the manifest at this worktree's private Aeneas library and restores
it); main's gate `cargo xtask verify engines/http3/verification` (record in
`engine-http3-target/verify-runs/` names this worktree).

## Brief corrections: status

1. Done. The running work is committed; `drive_dispatch` has no `Covered`
   hypothesis; the feedback branch of `.service` is a live split. The two
   service branches still ruled out by `Unfilled` (unreported inserts, push
   retirement) are `ServiceCovered`, derived from `Rel`, and go away with
   QPACK (3d) and push (3e).
2. Done: `Instance.lean`. `rust_obligations` itself is not stated: `write`
   is not the Rust writer (`rustEngine.write` refuses every command; no
   theorem claims otherwise), and `prepareComplete` holds only under
   `Representable`.
3. Waits on owner decision 6 (descriptor capacities in `Output.Capacity`).
4. Done (spec change above).
5. Open: no run takes HTTP input yet (needs 3a frames).
6. Open: `idempotent_empty` stays until 3b stores request fields.
7. Open: `peer_asked_rejected` is set only by 3c's `cancelRequest`.

## Brief's Lean statements: differences

- `State` has no `n`/`negotiated` fields: `a.negotiated` carries it.
- The instance's state is `Inst`, not `Option State`: `view` of a refused
  start must be `initial c n`, so it keeps `c` and `n`; and the spec's
  `commit` is total, so an over-capacity commit needs a state (`beyond`).
- `toRust` is `Classical.choose` over `EventRel` (`toRust_of` with
  `eventRel_unique`), not a computed map.
- `rel_unique` is not proved; the instance does not need it (the plan is
  built from the committed view).
- `Supports` is the brief's hypothesis, used only by `rust_prepareComplete`
  and `reachable_running`. It is provisional: owner decision 1 (how specs
  admit the Rust's sizes) is open, and the brief's decision 2 recommends (a).

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-http3.md`)

- **H3-1** (must-fix): confirmed and fixed in 11af93222b (round 3). Its open
  part, progress from every reachable pre-control state, is brief step 4.
- **Decision: SETTINGS size** (coordinator): confirmed as stated (RFC 9114
  sections 7.2.4.1 and 10.5); not implemented because the engine takes no
  frame yet. It belongs to 3a's SETTINGS receive.
- **Strict lints**: not due; main does not contain `rebuild/lints`.

## Next, in the brief's order

1. **Step 2, Rust first**: split `src/lib.rs` (about 2,700 lines) into
   `control.rs`, `receive.rs`, `send.rs`, `qpack.rs`, `push.rs`, `close.rs`,
   each with its own `Transition` sub-enum and `commit`; constant-time row
   lookup with the index carried from `prepare` to `commit`; all fields the
   31 missing constructors need, at initial values, in `Row`, `Http3`,
   `Lower`, `Upper` and `Rel`, with `Unfilled` shrunk to what no module owns.
   The octet storage (provider ranges for DATA, one fields arena; read
   `engines/http2/src/octets.rs` first and ask for it to move to core) waits
   on owner decision 6 for how deques are sized. `rel_unique` from here on.
2. **3a control stream**: `frame` on a control row (`receiveFrame`,
   `processFrame`, `controlFrame`), with the SETTINGS size cap; `sendGoaway`
   and `gracefulClose` together. Witness runs: a client takes the peer's
   SETTINGS; DATA as the first control frame closes with
   H3_MISSING_SETTINGS; a server sends GOAWAY, drains, takes
   `gracefulClose`. A witness for `malformed` belongs with these.
3. 3b request receive, 3c application sends, 3d QPACK dynamic table, 3e push
   (forks per the brief's table once step 2 lands).
4. Step 4: `write` against `WriteAllowed` with the `protocols/http3` writer;
   delete `Unfilled`; drop the `Representable` hypothesis; progress from
   reachable pre-control states (H3-1); then `rust_obligations`.
5. Step 5: `StreamingObligations`.

What waits on the owner: decision 6 (octet storage, step 2); decision 1
(input domains: `tick` with any later time has no `u64` event, and
`Supports`).

## For the QUIC adapter lane (brief, unchanged)

QUIC `opened` has no request ticket (pair in order); `reset`/`peerStopped`
carry raw codes; `connectionClosed` does not separate the seven
`CloseCause`s; QUIC `readable`, `writeBlocked`, `closed`, `Action.retire`
and HTTP/3 `transportActivity`, `Lower.keepalive` have no counterparts;
QUIC delivers `data id offset span`, HTTP/3's chunk and section events
come from the step 5 byte adapter.

## Numbers

Not rerun this round. The brief's DATA, HEADERS and `size_of` benchmarks at
`field_max` 16384 and 100 rows wait for those paths and step 2's storage.

## Lean patterns that cost time here

- `case ctor a b c =>` names the last fields: adding a constructor field
  shifts names; add `_`.
- `Result` is coinductive: no `match` on it in a definition; use
  `if h : ∃ o, f = ok o then Classical.choose h else ...`.
- `rw` of a config equation fails when another `Classical.choose` term's
  type mentions it: choose a pair in one existential instead.
- `dif_pos`, `if_neg` are deprecated (errors under `--wfail`): use
  `simp only [h, ↓reduceDIte]` or `split`.
- A translated `let (a, b) := ...` or a pair `match` does not reduce under
  `simp only`; state the function's result as an explicit equation proved
  by full `simp`, or change the Rust to avoid the pair (as in `service`).
- `Output.deferred (putStream ..)`: rewrite with `deferred_putStream` /
  `deferred_emit` (`Ops.lean`) before unfolding `putStream` or `emit`.
- Build with `engine-http3-target/lakep.sh <log> [targets]`; Rust checks
  with `engine-http3-target/rust.sh <log> [aeneas]`; the gate with
  `engine-http3-target/gate.sh`. The user systemd manager went down once
  under load (exit 137, then "Failed to connect to user scope bus"); wait
  for `systemctl --user is-system-running` and rerun.
