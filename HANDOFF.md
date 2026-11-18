# engine-ssh handoff (2026-11-18, end of round 14; "round 6" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable,
2026-11-18) in its order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch
of the same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 14
Main did not move (64c137f81d, already merged). No Rust change this round.
- 330d400a9a, Fable check of round 13 (three findings):
  1. `run_draws_increase` has its old statement again (a step that moved the counter reads
     below every later counter; no hypothesis on the later step). The closed case is its own
     theorem, `run_closing_last` (a step that closed a live connection is followed by no
     `MayDraw` step). `draws_distinct` follows from the two.
  2. `step_draws`: every `EngineStep` is `MayDraw` (moved the counter, or closed a live
     connection) or is the same step under every other source of cookies, exponents and fake
     X11 cookies (`withDraws`). `transition_draws`: the same for `Transition`; a refusal is
     kept apart (state unchanged, no draw consumed; whether an X11 request fits can depend on
     its fake cookie's length) and the replaced sources must be valid. Function level:
     `DrawsAt` for receiveDh, receiveKexinit, receive, sentEffects, both flushes, tick and
     transmitted. `receiveDh_draw`'s first case and `localRequest_noX11` state independence
     from all three sources (`NoDraw`). The live premise of the closing case comes from the
     step guards (every drawing step requires `s.closed = false`), not from `receiveDh`,
     which does not check it.
  3. `ReadRun.idle_not_conforming`: the read run up to `u1` (index 38: buffer full, read of
     channel 0 enabled, notice room checked at `u1`), then only transport drains. It is a
     `Run` and not a `ConformingRun`, so the fairness clause rejects the run that never reads.
- 5f4f1b23fc, 79e232bf13, correction 4 (the configuration's world), SshRefines/World.lean:
  `Octets` (byte lists that fit in memory) with `octetsBytes` (no `take`); `worldOf c`, every
  World method the configuration function its doc comment names (no fixed values);
  `accountsOf` over `Store := Bytes → Option Account` (set_password = RFC 4252 section 8's
  update); `modelOf c`; `Supported c` (identification, offers, payload limit: the machine
  limits of decision 1 for configuration constants). `Laws` (Steps.lean) now takes the
  accounts instance and has one field per World, Accounts and Bytes method; `groupPrime`,
  `exponent` and `field` are defined there once. A method that returns a byte string the
  configuration computes from its arguments states it under `Fits` (fits in memory).
  `laws_worldOf c valid supported` proves all fields. Run.lean and TickRun.lean run on
  `worldOf config`; `config_supported` proves the example configuration supported.
  run_example, refusal_example, tick_example build.

## Fable check findings (2026-11-18)
Round 12's list:
1. ConformingRun weakening: fixed, 3291eb5d5b.
2. `draw_indices_distinct` vacuous: fixed, 3291eb5d5b.
3. `tick_example`: fixed for the timeout branch, 6a2ec9827f. OPEN: the rekey-due tick needs a
   run with send keys; brief step 4 (`flushTransport_refines`) closes it.
4. Witness runs take no peer input: OPEN. The runs are now on `worldOf config` (correction 4
   done), so the remaining blocker is the receive and flush proofs. Extend `run_example` after
   identify with PeerIdentification, SendGeneric (.Ignore) and Rekey, o₂ as
   `.transport (some (.identification ...))`, o₄ as the DISCONNECT 11 packet; `transmitted`
   and `banner` witnesses need `flushTransport` (brief step 4) or a directly built related
   state with `Rel`.
Round 13's list: 1 and 2 fixed (462b7f51ba, bc4b4f6830).
Round 14's list (check of the round 13 range): 1, 2 and 3 fixed, 330d400a9a (above). The
pattern of finding 3 also holds for `Schedule.conforming_session`; `idle_not_conforming` is
the negative counterpart for the fairness clause both rely on.

## Verdicts on review findings
- SSH-1, SSH-2, SSH-3 (Astra): confirmed and fixed in round 6 (e9e8bbf7a7); round 7 narrowed
  SSH-1's `requestFull` (cc031368bf). Unchanged.
- Fable finding 4 of round 11 (`bufferFull` too wide): confirmed and fixed, 0ff2bd9bb3.
- E2E-SPEC-1, E2E-SPEC-2, W-3: confirmed and fixed, 572e5326ed.
- E2E-4: confirmed, open (packet adapter, owner decision 9: after the engine).
- W-4: confirmed, open until a Rust work bound exists (charge `Ring::clear` at teardown).
- SSH-D1: confirmed in part, open. The spare-row problem of `splitData`/`split_data` goes with
  decision 7 option B in the flushService step (emit a fitting prefix in place with a cursor,
  prove progress with room for one record and after a rekey). RFC 4254 erratum 3878 (window
  debit including the 4-byte length) waits on the owner: protocol spec or an Observed layer.
- SSH-D2: confirmed and fixed, 483265b8e7. The witness world's always-true `dh_in_range`
  is gone: `worldOf c` computes 1 < x < p - 1 and `Laws.dhInRange` states it (79e232bf13).
- SSH-D3: confirmed and already fixed (0ff2bd9bb3; sequence numbers are UInt32/u32 modulo
  2^32 across rekeys).
- SSH-S1 (speed review: prove the channel slot contract before command bodies): confirmed as
  the brief's step 2 (Slab get/get_mut/insert/remove/key_at with write-back, `find_channel_spec`,
  `put_channel_view`); not started. Its reuse/closed-predecessor cases go in that step.
- SSH-S2 (one command wrapper, one split lemma): confirmed; `command_returns` exists
  (SshRefines/Returns.lean). `command_refines` is brief step 2; the split lemma belongs to
  decision 7 option B in the flushService step.
- SSH-S3 (state the world laws, close preamble separately): done. Preamble in round 13;
  the world laws in round 14 (5f4f1b23fc, 79e232bf13).
- Lints: rebuild/lints is not in main (merge-base checked again in round 14); nothing to do yet.
- channelLimit reconciliation (check5): one definition, `Config.channelLimit`, with this
  lane's `channelRoom` and `TableBounds` (done in round 13's merge; unchanged).
- Every finding in reviews-62b/findings/rebuild-engine-ssh.md has a verdict above; round 14
  re-read the file and found none new.


## Checks at ecdee98806
- No Rust change this round. cargo test, clippy -D warnings, fmt, `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4314 jobs, pass. specs/endtoend SshEndAll: 7588
  jobs, pass. `#print axioms` of `step_draws`, `transition_draws`, `run_draws_increase`,
  `run_closing_last`, `draws_distinct`, `idle_not_conforming`, `laws_worldOf`, `run_example`,
  `refusal_example`, `tick_example`: propext, Classical.choice, Quot.sound only.
- Gate (gate.sh, local, private Aeneas, worktree engine-ssh): FAILED again in infrastructure
  before building anything: "Lake did not complete its protocol; Lake failed", startup.log
  empty (engine-ssh-target/lake-workspaces/e05d9acda1ebe5dc). Record verify-runs/
  1795041179102862362.json. Same failure as round 13; needs the coordinator.

## Spec inputs (33)
- Rust and a two-sided step theorem (14): identify, preamble, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice.
- Rust only (19): receive, process, flushTransport, flushService, answerOpen, answerGlobal,
  answerRequest, openLocal, globalRequest, channelRequest, sendData, endOutput, closeChannel,
  grantWindow, read, deliverEof, programExit, closeAfterExit, retire.
- Neither: none.

## Next, in the brief's order
1. Correction 4 leftovers: the Fable round 12 finding 4 witness runs (they need receive and
   flushTransport, so they land with steps 4 and 5). `Fits` premises of `Laws` are
   discharged in the step proofs from the values at hand (the hash is 20 octets by
   `Config.Valid`; a host key, signature or KEXINIT payload needs a machine-limit run
   hypothesis of decision 1, stated once beside `TickFits`/`ReportFits`/`DrawFits`, or a
   `Supported` field when it is a configuration constant).
2. Shared layer (brief step 2): Slab/Ring/Ordered specs (`get`, `get_mut` with write-back,
   `insert`, `remove`, `key_at`, `position`, `front`, `front_mut`, `push_front`, Ordered
   `push/get/get_mut/remove`), `find_channel_spec`, `put_channel_view` (two forms),
   `find_opening_spec`, `spare + channels ≤ channel_limit` in `Wf`, push lemmas per fixed
   ring. `command_refines` is done (ecdee98806, Steps.lean): each command gives its guard
   as one Boolean, a lemma that the Rust's early returns compute it, and the taken step.
3. The forks: Commands (15 inputs), Transport (flushes with decision 7 option B and SSH-D1's
   in-place prefix, receive), Process. Then closing under decision 1, then the adapter
   (E2E-4).
4. Open finding items: the rekey-due tick witness, the run_example extensions and the
   transmitted and banner witnesses, E2E-4, W-4.
5. Waits on the owner: RFC 4254 erratum 3878 (SSH-D1).
6. specs/endtoend should state that composed connections have different
   `Config.connection` (the hypothesis `draws_distinct` leaves to the composition). That
   package belongs to another lane.
7. Benchmarks unchanged (receive 862, flood 825, send 679 instructions per message).

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange).

## Rules followed and tooling notes
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch (each cds into the
worktree before sourcing cand6j-env.sh): lakeb.sh (one target), lakeall.sh (whole package),
lakeend.sh (specs/endtoend), laketrace.sh (specs/tracecheck), leanfile.sh (one file against
built imports), gate.sh, rustchecks.sh, translate.sh. Do not wait on `pgrep lake`.
- Nested `by` blocks inside `first | exact ...` alternatives do not backtrack; use tactic
  alternatives.
- `Result` is coinductive in this Aeneas: `ok` is not a constructor (no `cases` on
  `ok a = ok b`, use `Result.ok_injective`; no `match ... | .ok t`).
- `split`/`split_ifs`/`simp` hit their step limits on the large translated if-trees; follow
  a path with `rw [ite_eq_left h, ite_eq_right h']`. Full `simp` reduces Aeneas'
  tuple-pattern `let (a, b, c) ← ...` after `bind_ok`; `simp only` and `split` do not.
- In a `macro` quotation, `step.` names do not parse (Aeneas' `step` tactic keyword).
