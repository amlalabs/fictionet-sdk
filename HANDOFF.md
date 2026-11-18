# engine-ssh handoff (2026-11-18, end of round 13; "round 5" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable,
2026-11-18) in its order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch
of the same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 13
- c7498f7dc0: merged main 64c137f81d (51 commits; round 12's handoff wrongly said it was
  already merged). Clean merge, nothing under engines/ssh, protocols/ssh or specs/endtoend
  changed. main's new specs/tracecheck SshTrace (imports the protocol spec) builds on this
  branch, including the narrowed `dhValueOk`. channelLimit: still one definition
  (`Config.channelLimit`, check5's, with this lane's `channelRoom` and `TableBounds`).
- bc4b4f6830, Fable check finding 2 (draws stated over counter moves, not reads):
  `receiveDh_draw` now has three cases: no exponent read (the result is the same under every
  exponent source, `withExponent`), read then disconnect on an f outside 1 < f < p-1 (result
  closed), or read with the counter moved and the reply queued. `localRequest_noX11`: a
  non-X11 request reads no cookie. `closed_no_draw`, `transition_closed`, `run_closed_stays`:
  a closed state stays closed and no step from it moves the counter. `MayDraw s t` (counter
  moved, or a live connection closed); `run_draws_increase` and `draws_distinct` now quantify
  over `MayDraw` steps (the old hypothesis is its left case), so a closing draw is followed
  by no draw. The dead-branch option (prove f in range) needs primality of the group primes,
  so the second fix of the finding was taken.
- 462b7f51ba, Fable check finding 1 (no run met full_wait_ends' hypotheses together):
  SshSatisfiable/ReadRun.lean, a run through s37, "world" arriving on the full channel (u1,
  `process` waits), a read of "hello" (u2), `process` buffering "world" (u3), a read of
  "world" (u4), seven notice drains, a local disconnect 11, then transport drains.
  `read_wait_witness`: ConformingRun, NoticesDrain, bufferFull true at index 38 with no
  process step, the read there taken (not refused), and at index 39 bufferFull false while
  the connection is open. `read_wait_ends` applies `full_wait_ends` to it. In Schedule.lean,
  `Executed` requires an observation other than `.refused`, and `mandatory_work_executed` and
  `session_contracts` include `Executed (.read 0)` (index 37).
- 5a64fd5ab0, 528f34b6b9, correction 6: `preamble_refines` (SshRefines/Preamble.lean).
  PreambleScan.lean (no translation import): `lead` (RFC 3629's table by lead byte), `scan`
  (the Rust loop over the spec's bytes), `scan_eq` (scan = validUtf8 && no LF && no CR).
  Preamble.lean: `utf8_tail_spec`, `utf8_lead_spec` (the translated utf8_lead is a duplicated
  if-tree too large for `split`/`simp`; each row follows its path with ite_eq_left/right),
  `preamble_ok_loop_spec` (strong induction on the bytes left), `starts_ssh_spec`,
  `preamble_ok_spec`, `preamble_premises` (through `Utf8.validUtf8_iff_fromUTF8`),
  `preamble_refines` (hypotheses valid, Rel, Laws).

## Fable check findings (2026-11-18)
Round 12's list:
1. ConformingRun weakening: fixed, 3291eb5d5b.
2. `draw_indices_distinct` vacuous: fixed, 3291eb5d5b.
3. `tick_example`: fixed for the timeout branch, 6a2ec9827f. OPEN: the rekey-due tick needs a
   run with send keys; it waits for `flushTransport_refines` (brief step 4) and correction 4.
4. Witness runs take no peer input: OPEN, placed after correction 4 (the brief requires
   witness runs from `worldOf config`; `Run.worldInst` returns junk for hash, dh_public,
   dh_in_range, material). Extend `run_example` after identify with PeerIdentification,
   SendGeneric (.Ignore) and Rekey, o₂ as `.transport (some (.identification ...))`, o₄ as the
   DISCONNECT 11 packet. `transmitted` and `banner` witnesses need `flushTransport` (step 4) or
   a directly built related state with `Rel`.
Round 13's list (check of e9be7824e5..904c1100cd):
1. full_wait_ends hypotheses never met together: fixed, 462b7f51ba (above).
2. draws_distinct about counter moves: fixed, bc4b4f6830 (above).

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
  goes with correction 4.
- SSH-D3: confirmed and already fixed (0ff2bd9bb3; sequence numbers are UInt32/u32 modulo
  2^32 across rekeys).
- SSH-S1 (speed review: prove the channel slot contract before command bodies): confirmed as
  the brief's step 2 (Slab get/get_mut/insert/remove/key_at with write-back, `find_channel_spec`,
  `put_channel_view`); not started. Its reuse/closed-predecessor cases go in that step.
- SSH-S2 (one command wrapper, one split lemma): confirmed; `command_returns` exists
  (SshRefines/Returns.lean). `command_refines` is brief step 2; the split lemma belongs to
  decision 7 option B in the flushService step.
- SSH-S3 (state the world laws, close preamble separately): preamble done this round;
  the world laws are correction 4, next.
- Lints: rebuild/lints is not in main (checked with merge-base); nothing to do yet.

## Checks at 528f34b6b9
- cargo test, clippy -D warnings, fmt, `cargo xtask aeneas --check` (up to date): pass.
- `lake build --wfail` of the whole package: 4312 jobs, pass. specs/endtoend SshEndAll and
  specs/tracecheck SshTrace: pass. `#print axioms` of `preamble_refines`,
  `preamble_ok_loop_spec`, `utf8_lead_spec`, `draws_distinct`, `run_draws_increase`,
  `closed_no_draw`, `read_wait_witness`, `read_wait_ends`, `conforming_read`: propext,
  Classical.choice, Quot.sound only.
- Gate (gate.sh, local, private Aeneas): FAILED twice in infrastructure, before building
  anything: "engines/ssh/verification: verification infrastructure: Lake did not complete
  its protocol; Lake failed" in the gate's own Lake workspace
  (engine-ssh-target/lake-workspaces/e05d9acda1ebe5dc), right after "mathlib: running
  post-update hooks". Records verify-runs/1795038619038482486.json and
  1795038748357243107.json (this worktree). It passed at 483265b8e7, before the merge of
  main, so the cause is the gate setup that came with main, not this package; not repaired
  here (the shared library is read-only). Report to the coordinator; rerun once fixed.

## Spec inputs (33)
- Rust and a two-sided step theorem (14): identify, preamble, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice.
- Rust only (19): receive, process, flushTransport, flushService, answerOpen, answerGlobal,
  answerRequest, openLocal, globalRequest, channelRequest, sendData, endOutput, closeChannel,
  grantWindow, read, deliverEof, programExit, closeAfterExit, retire.
- Neither: none.

## Next, in the brief's order
1. Correction 4, in one commit before any fork:
   - `Octets := { l : Ssh.Bytes // l.length ≤ Usize.max }` as the byte type, with a
     `world.Bytes Octets` instance whose `as_ref` maps without `take`; `modelOf c` reads
     bytes as `.val`, numbers as Int, materials as `SshSpec.Material`, accounts through
     `c.accounts` (replaces `Run.model`'s `take Usize.max`).
   - `worldOf c : world.World Unit Octets Int SshSpec.Material`, every method the
     configuration's function: identification/ident_valid/ident_body/offer/cookie/host_key/
     change_prompt/fake_x11_cookie as now; `kex_payload` = `c.codec` encoding of the KEXINIT;
     `dh_public g draw` = `c.crypto.modPow 2 (c.crypto.exponent c.connection draw q) p`;
     `dh_shared g draw e` = `c.crypto.modPow e (exponent ...) p`; `dh_in_range g x` =
     `1 < x < p - 1` (RFC 8268 section 4); `hash` = `c.crypto.sha1` of the fields;
     `sign`/`verify` = `c.crypto.sign`/`verify`; `material` = `deriveMaterial c.crypto`;
     `negotiated` = the material's negotiated record; the policy methods (service_available,
     plans, normalize_*, password_*, hostbased_*, host_*, auth_algorithm,
     transport_service_permitted, supported_channel, authorize_*, environment_allowed,
     privileges_dropped, signals_supported, authorize_forward, listener_matches,
     port_available) = the same-named `Config` fields; send_valid/encoded_size/
     send_payload_limit/bound_port_data/parse_bound_port = `c.codec`.
   - `accountsOf c : world.Accounts` over `c.accounts` (known, expired, privileged,
     password_is, key_authorized, set_password).
   - `Laws` (Steps.lean:22) gains one field per remaining method, each "returns ok and the
     model reads the configuration's function of the modeled arguments" (for example
     `hash : ∀ fs, ∃ b, wi.hash w fs = ok b ∧ m.bytes b = c.crypto.sha1 (fs.map (field m))`,
     `dhInRange : ∀ g x, wi.dh_in_range w g x = ok (decide (1 < x ∧ x < p g - 1))`), and
     `laws_worldOf c valid` proves all of them. Re-point `Run.lean`'s witness runs and
     `TickRun.lean` at `worldOf config`; check every existing `*_refines` still builds.
   - Then round 12's Fable finding 4 witness runs on `worldOf config`.
2. Shared layer (brief step 2): Slab/Ring/Ordered specs (`get`, `get_mut` with write-back,
   `insert`, `remove`, `key_at`, `position`, `front`, `front_mut`, `push_front`, Ordered
   `push/get/get_mut/remove`), `find_channel_spec`, `put_channel_view` (two forms),
   `find_opening_spec`, `spare + channels ≤ channel_limit` in `Wf`, `command_refines`, push
   lemmas per fixed ring.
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
