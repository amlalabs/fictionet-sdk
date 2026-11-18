# engine-ssh handoff (2026-11-18, end of round 16; "round 8" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable,
2026-11-18) in its order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch
of the same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 16
Main did not move (64c137f81d). No Rust or spec change; Lean only. Fable check of round 15:
no findings. Seven channel inputs gained a two-sided step theorem (brief step 3), each with
only `valid`, `Rel` and (where the world is called) `Laws`; axioms propext, Classical.choice,
Quot.sound:
- 4d363845bc, SshRefines/Data.lean: `sendData_refines` (codec checks through `sendable_spec`,
  `data_peer_spec` as an exact equation, the send-window debit), `deliverEof_refines`
  (`taken`/`not_taken`), `notice_room_spec`, `find_channel_eq`.
- bc7be84d3b, SshRefines/RingFront.lean: Ring `front_spec`, `front_mut_spec` (write-back holds
  `y :: rest` in the same slots). SshRefines/Read.lean: `read_refines` over both Rust
  branches (whole segment pops; a prefix is cut with the two bounded `Bytes::part` calls and
  the rest stays at the front with its code), `Wf.rewritten`.
- 81d8da5a19, SshRefines/Exit.lean: `programExit_refines`, `is_exit_spec`, `exitReport_iff`,
  `chanType_session`.
- 0b6a8a96b2, SshRefines/Close.lean: `close_channel_loop_spec` (induction over the pending
  requests: one CHANNEL_FAILURE per reply wanted, in order, request ring left empty),
  `close_channel_spec` (= `SshSpec.closeChannel` of the view under `readyBatchRoom`),
  `ready_batch_room_spec`, `Wf.replaced`, `closeChannel_refines`, `closeAfterExit_refines`.
- 1e1856363b, SshRefines/Retire.lean: `retire_refines` (Slab `remove_spec`; distinct numbers
  turn the erased place into `Admission.eraseKey` and keep every other number's requests),
  `Wf.removed`, `recycle_spec` (both branches of the spare-pool push: join when the pool has
  room, `push_full` when it is full; the pool is not in the view), list lemmas
  `filter_eq_eraseIdx`, `find?_eraseIdx_of_false`, `find?_eraseIdx_none`.

## Done in round 15
Main did not move (64c137f81d, already merged). Rust: only the doc comment of `Bytes::part`
(world.rs) now states its range; the translation is unchanged.
- 78dc4e1387, Fable check of round 14 (three findings, all statement-level):
  1. `Laws.part` holds only on the range the trait documents: `start ≤ stop ≤ length`. A
     range-sharing byte type (the tests' `Buf`) meets it. The callers (connection.rs:563,
     step.rs:562-602, 1202-1203) keep their arguments in range; their step proofs must show it.
  2. `transition_draws`: the refusal escape is narrowed to the refusal of an X11 request
     (`X11Request i`). `step_enabled`: for every other input, whether a step exists does not
     depend on the draws, so every other refusal is the same transition under every valid
     source. The doc of `draws_distinct` says a refused X11 request's index is read again by
     the next X11 request (its fake cookie was never sent). Theorem-only option of the finding;
     the spec option (a `Config.Valid` clause making X11 validity independent of the cookie)
     was not taken.
  3. `step_draws_local` and `transition_draws_local`: every step and every transition from `s`,
     refusals included, is the same under every draw source that agrees with `c` at
     `(c.connection, s.randomIndex)` (`AgreeAt`). `DrawsAt` now also carries `LocalAt`, proved
     for freshOffer, beginExchange, localRequest(Value), receiveDh and receiveKexinit and
     carried through receive, sentEffects, both flushes, tick and transmitted.
- b0fcf70206, brief step 2 (shared layer), new files:
  - SshRefines/Slab.lean: `get_spec` (`slotItem`), `get_mut_spec` (write-back replaces one
    slot, keeps order and count; `SlabHolds.write`), `key_at_spec`, `position_spec`
    (`FirstPlace`), `insert_spec` (free key with room appends key and item), `remove_spec`
    with `remove_loop_spec` (`eraseIdx` of keys and items; a key not held leaves the slab).
  - SshRefines/Channels.lean: `channel_view`, `opening_view` (the spec's search of the view
    by number is the item in slot `id`), `find_channel_spec`, `find_opening_spec`,
    `put_channel_view` (same number and request rings: `SshSpec.putChannel`),
    `put_channel_view_requests` (changed request rings: `requestsIn`/`requestsOut` change at
    that number only), `written_holds`, `written_keys`, `requestsIn_slot`, `requestsOut_slot`.
- 2bfbf146d1, 46f0e33b6a, brief step 3 (SshRefines/Commands.lean): `endOutput_refines`,
  `grantWindow_refines`, both with only `valid` and `Rel`. Shared pieces for the other
  commands: `Wf.written`, `sending_channel_spec`, `open_channel_spec`, `slab_eq`,
  `written_same` (a refusal that writes the channel back unchanged leaves the state).
  The two proofs go through `refused`/`taken`, which is what `command_refines` unfolds to.

## Fable check findings (2026-11-18)
Round 12's list: 1-3 fixed (3291eb5d5b, 6a2ec9827f). OPEN:
- 3 (rekey-due tick witness): needs a run with send keys; closes with brief step 4
  (`flushTransport_refines`).
- 4 (witness runs take no peer input): the runs are on `worldOf config`; extend `run_example`
  after identify with PeerIdentification, SendGeneric (.Ignore) and Rekey, o₂ as
  `.transport (some (.identification ...))`, o₄ as the DISCONNECT 11 packet; `transmitted`
  and `banner` witnesses need `flushTransport` (brief step 4) or a directly built related
  state with `Rel`. Closes with brief steps 4 and 5.
Round 13's list: fixed (462b7f51ba, bc4b4f6830). Round 14's list: fixed (330d400a9a).
Round 15's list (check of the round 14 range): 1, 2, 3 fixed in 78dc4e1387 (above).
Check of round 15 (before round 16): no findings.

## Verdicts on review findings
- SSH-1, SSH-2, SSH-3 (Astra): confirmed and fixed in round 6 (e9e8bbf7a7); round 7 narrowed
  SSH-1's `requestFull` (cc031368bf). Unchanged.
- Fable finding 4 of round 11 (`bufferFull` too wide): confirmed and fixed, 0ff2bd9bb3.
- E2E-SPEC-1, E2E-SPEC-2, W-3: confirmed and fixed, 572e5326ed.
- E2E-4: confirmed, open (packet adapter, owner decision 9: after the engine).
- W-4: confirmed, open until a Rust work bound exists (charge `Ring::clear` at teardown).
- SSH-D1: confirmed in part, open. The spare-row problem of `splitData`/`split_data` goes with
  decision 7 option B in the flushService step. RFC 4254 erratum 3878 waits on the owner.
- SSH-D2: confirmed and fixed, 483265b8e7 and 79e232bf13.
- SSH-D3: confirmed and already fixed (0ff2bd9bb3).
- SSH-S1 (channel slot contract first): confirmed; done for the slab (b0fcf70206: get,
  get_mut with write-back, insert, remove, key_at, position; lookup and write-back lifted to
  the view). Round 16: Ring `front`/`front_mut` (bc7be84d3b), removal lifted to the view and
  the spare-recycling branches (`retire_refines`, `recycle_spec`, 1e1856363b). Reuse of a
  slot by a new channel is `remove_spec` then `insert_spec` at the freed key (openLocal,
  answerOpen). Ring `push_front` and Ordered are not done yet.
- SSH-S2 (one command wrapper, one split lemma): confirmed; command skeleton done and used
  (endOutput, grantWindow); the split lemma belongs to decision 7 option B (flushService).
- SSH-S3: done (rounds 13 and 14).
- SSH-H1 (hourly review 13:18, preamble bridge): already done; `preamble_refines` is proved
  (round 13, Preamble.lean, PreambleScan.lean) by exactly that head check and induction.
- SSH-H2 (hourly review 13:18, `vecOf` and constant world results): confirmed in part.
  The constant DH/hash/sign results are gone (`worldOf c`, 79e232bf13). `vecOf` returns an
  empty vector only for a list longer than `Usize.max`; `Laws.offer` states
  `kex m k = c.offer e` exactly and `laws_worldOf` proves it under `Supported c` (offers fit),
  so no information is lost for a supported configuration. The constructor-derived run
  showing the peer's identification and KEXINIT bytes is open with Fable round 12 finding 4
  (brief steps 4 and 5).
- SSH-H1 (hourly review 14:41, read as the first customer of the write-back lemma): confirmed
  and done in part, round 16 (bc7be84d3b). `read_refines` proves both branches through the
  slab write-back and `front_mut_spec`, with the two bounded `part` calls, the retained code,
  the receive window untouched (`Wf.rewritten`, `put_channel_view`: only `buffered` changes)
  and every other channel framed. An empty buffer is refused (application command), while an
  EOF poll on a nonempty buffer waits (`deliverEof_refines`: no step). Open: deriving
  `SshReadRelease.read_most`'s decrease from the Rust transition and the two-read witness run
  with a pending EOF go with the witness runs (brief, "Witness runs", the channel run).
- CROSS-H1 (hourly 14:41, HTTP/3 room proof shape for MPTCP): not for this lane (MPTCP).
- CROSS-H1 (hourly, keep coverage premises out of the exported reachability): noted for the
  closing step (brief step 7): `rust_reachable_rel` must induct over the plain run with no
  coverage premise.
- Lints: rebuild/lints is not in main (checked this round); nothing to do yet.
- channelLimit reconciliation (check5): one definition, `Config.channelLimit`, with this
  lane's `channelRoom` and `TableBounds` (done in round 13's merge; unchanged).
- Every finding in reviews-62b/findings/rebuild-engine-ssh.md has a verdict above.

## Checks at 46f0e33b6a
- Rust: only a doc comment changed. cargo test, clippy -D warnings, fmt, `cargo xtask aeneas`
  (unchanged output) and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4320 jobs, pass. `#print axioms` of
  `step_draws_local`, `transition_draws_local`, `step_enabled`, `transition_draws`,
  `draws_distinct`, `endOutput_refines`, `grantWindow_refines`, `put_channel_view`,
  `find_channel_spec`, `remove_spec`: propext, Classical.choice, Quot.sound only.
- specs/endtoend imports no changed file (SshDraws, SshRefines are not imported there).
- Gate (gate.sh, local, private Aeneas, worktree engine-ssh, at 46f0e33b6a): FAILED in
  infrastructure before building anything, as in rounds 13 and 14: "Lake did not complete
  its protocol; Lake failed", startup.log in engine-ssh-target/lake-workspaces/
  e05d9acda1ebe5dc. Record verify-runs/1795043076788793513.json (names this worktree's
  private Aeneas). Needs the coordinator; the same package builds with plain
  `lake build --wfail`.

## Checks at 1e1856363b (round 16)
- Rust unchanged. cargo test, clippy -D warnings, fmt and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4332 jobs, pass. `#print axioms` of
  `sendData_refines`, `deliverEof_refines`, `read_refines`, `programExit_refines`,
  `close_channel_spec`, `closeChannel_refines`, `closeAfterExit_refines`, `retire_refines`:
  propext, Classical.choice, Quot.sound only.
- No spec file changed, so specs/endtoend is unaffected (it imports no SshRefines file).
- Gate (gate.sh, local, private Aeneas of this worktree, at 1e1856363b): FAILED in
  infrastructure before building anything, as in rounds 13 to 15: "Lake did not complete its
  protocol; Lake failed", startup.log (engine-ssh-target/lake-workspaces/e05d9acda1ebe5dc)
  is empty. Record verify-runs/1795044407513567272.json names this worktree's private
  Aeneas (engine-ssh/gate-aeneas). The same package builds with plain `lake build --wfail`.
  Needs the coordinator.

## Spec inputs (33)
- Rust and a two-sided step theorem (23): identify, preamble, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice, endOutput, grantWindow, sendData,
  deliverEof, read, programExit, closeChannel, closeAfterExit, retire.
- Rust only (10): receive, process, flushTransport, flushService, answerOpen, answerGlobal,
  answerRequest, openLocal, globalRequest, channelRequest.
- Neither: none.

## Next, in the brief's order
1. Correction 4 leftovers: the Fable round 12 finding 4 witness runs (with steps 4 and 5).
   `Fits` premises of `Laws` are discharged in the step proofs (the hash is 20 octets by
   `Config.Valid`; a host key, signature or KEXINIT payload needs a machine-limit run
   hypothesis of decision 1 beside `TickFits`/`ReportFits`/`DrawFits`, or a `Supported`
   field when it is a configuration constant). The `Laws.part` range is shown at each caller
   (done for step.rs read, `read_refines`; connection.rs:563 and step.rs split_data remain).
2. Shared layer leftovers: Ring `push_front_spec` (flushService's split); Ordered `push`,
   `get`, `get_mut`, `remove` (forwards: globalRequest, answerGlobal); the
   `spare.len + channels.len ≤ channel_limit` bound in `Wf` (only needed if a proof needs a
   recycle push to succeed; `recycle_spec` covers both branches, so retire did not); push
   lemmas per fixed ring from the spec's reachable bound (as `Rel.room`, Bounds.lean:30).
3. Commands left, cheapest first: globalRequest, channelRequest (`request_peer`,
   `localRequestValue`, X11 draws: `DrawsAt`), openLocal (`insert_spec`, `allocate_spec`
   against `Admission.firstFree`), answerGlobal, answerRequest
   (`put_channel_view_requests`), answerOpen (spare pool, `remove_spec`/`insert_spec`).
   Pattern: Data.lean's sendData (application command) and deliverEof (`taken`/`not_taken`):
   `no` lemma by `generalize hi : input = i`; `generalize hs : slotItem ..` before `cases`;
   `chId ▸ st`. Lessons: a `match` on an `Option` argument in the translation is not
   rewritten by a lemma stating the same `match` (matchers differ): `cases` the argument
   inside the `by` that unfolds the step; `first | (simp [..]; done) | exact absurd ..` when
   an alternative can fail to elaborate; struct-instance updates of `Wf` with a `spare` field
   need one field per line and no trailing commas.
4. Transport: `sent_effects_spec`, `flushTransport_refines`, `flushService_refines` (taken
   side and `outputFailure` now; refusal side after decision 1 / decision 7 option B), then
   receive. Process after that. Then closing (brief step 7), then the adapter (E2E-4).
5. Open finding items: the rekey-due tick witness, the run_example extensions and the
   transmitted and banner witnesses, E2E-4, W-4.
6. Waits on the owner: RFC 4254 erratum 3878 (SSH-D1).
7. specs/endtoend should state that composed connections have different
   `Config.connection` (the hypothesis `draws_distinct` leaves to the composition). That
   package belongs to another lane.
8. Benchmarks unchanged (receive 862, flood 825, send 679 instructions per message).

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).
- `sending_channel`'s doc comment in step.rs says "confirmed" but the code does not check it,
  and the spec's endOutput does not require it; the doc is wrong, the code matches the spec.

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange).

## Rules followed and tooling notes
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch (each cds into the
worktree before sourcing cand6j-env.sh): lakeb.sh (one target), lakeall.sh (whole package),
lakeend.sh (specs/endtoend), laketrace.sh (specs/tracecheck), leanfile.sh (one file against
built imports, errors only), leanw.sh (the same, errors and warnings: `--wfail` fails on
warnings), gate.sh, rustchecks.sh, translate.sh. Do not wait on `pgrep lake`.
- Nested `by` blocks inside `first | exact ...` alternatives do not backtrack; use tactic
  alternatives.
- `Result` is coinductive in this Aeneas: `ok` is not a constructor (no `cases` on
  `ok a = ok b`, use `Result.ok_injective`; no `match ... | .ok t`).
- `split`/`split_ifs`/`simp` hit their step limits on the large translated if-trees; follow
  a path with `rw [ite_eq_left h, ite_eq_right h']`. Full `simp` reduces Aeneas'
  tuple-pattern `let (a, b, c) ← ...` after `bind_ok`; `simp only` and `split` do not.
- In a `macro` quotation, `step.` names do not parse (Aeneas' `step` tactic keyword).
- `cases h : slotItem ..` fails (dependent elimination through the match); use
  `generalize hs : slotItem .. = item at ..` and `cases item`.
- `if_pos`/`if_neg`/`ite_cond_eq_*` are deprecated here; use `simp only [eq_false h,
  eq_true h', ↓reduceIte]` or `split_ifs <;> first | rfl | omega`.
- Simp turns `x > WINDOW_LIMIT` into the `.val` comparison: pass the bound as a `.val` fact.
- A refusal after `simp [hc]` with `hc : ¬ s.closed` leaves `{ s with closed := false } = s`;
  pass `eta` (proved by `cases s; simp_all`).
- Two `get_spec`s exist (Ring in Sending.lean, Slab in SlabProofs); name `SlabProofs.get_spec`.
