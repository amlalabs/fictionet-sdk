# engine-ssh handoff (2026-11-18, end of round 12; "round 4" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. main (64c137f81d) was already merged at the start of this round, so
no merge. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable, 2026-11-18) in its
order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch of the same name
(2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 12
- 3291eb5d5b, Fable check finding 1 (ConformingRun let the inbox stall behind one unread
  channel): `Work.read id`, `workOf (.read id _) = some (.read id)`. `ConformingRun` now needs
  the work input to run: a refused input of the class (for example a read of zero octets) does
  not discharge it. All existing conforming runs still prove. New SshReadRelease.lean:
  `full_wait_ends` (valid config, ConformingRun, `NoticesDrain` = notice room recurs, which a
  read needs for its `.data` notice; from `bufferFull = true` the run reaches `bufferFull =
  false` or `closed = true`). The proof covers every EngineStep constructor (`step_steady`).
- Same commit, Fable finding 2 (`draw_indices_distinct` was pair injectivity): deleted. New
  SshDraws.lean: `freshOffer_cookie`, `beginExchange_draw`, `localRequestValue_x11`,
  `localRequest_randomIndex`, `receiveDh_draw` (the reply's f is `modPow 2 (exponent
  connection randomIndex q) p` at the old counter), `step_randomIndex` and
  `transition_randomIndex` (every step keeps the counter or moves it by exactly one),
  `run_draws_increase`, `draws_distinct` (two drawing steps use the same index only in the
  same run at the same step; across runs only if the connections are equal). The hypothesis
  that two live connections have different `Config.connection` belongs to the composition in
  specs/endtoend (not this lane's files).
- 6a2ec9827f, Fable finding 3: `tick_example` ticks 600000 ms from the constructor state through
  `tick_refines` and concludes `closed = true` and last notice `.disconnected 14`.
- 483265b8e7, Astra SSH-D2: DH public values must satisfy 1 < x < p-1 (RFC 8268 section 4,
  which amends RFC 4253 section 8). Protocol spec `dhValueOk` (protocols/ssh, quoted from RFC
  8268), engine spec `receiveDh` (e and f), its SshWork copy, Rust `World::dh_in_range` doc,
  the test and bench worlds. New Rust test `dh_values_outside_the_open_range_fail` (1 and
  p-1 fail with reason 3, 2 and p-2 pass). The translation is unchanged (the engine calls
  `dh_in_range`). Whole package and specs/endtoend SshEndAll rebuilt.

## Fable check findings (2026-11-18)
1. ConformingRun weakening: fixed, 3291eb5d5b (see above).
2. `draw_indices_distinct` vacuous: fixed, 3291eb5d5b.
3. `tick_example` only let time pass: fixed for the timeout branch, 6a2ec9827f. OPEN: the
   rekey-due tick needs a run with send keys, so it waits for `flushTransport_refines` (brief
   step 4) and the configuration's world (correction 4).
4. Witness runs take no peer input: OPEN. `run_example` is to be extended after identify with
   PeerIdentification (a valid "2.0" line, `peerIdentification = some _`), SendGeneric (.Ignore)
   and Rekey (KEXINIT in `transportReady`, `randomIndex = 1`), with o₂ stated as
   `.transport (some (.identification config.identification))` and o₄ as the DISCONNECT 11
   packet. Placed after correction 4 (the brief requires witness runs from `worldOf config`;
   `Run.worldInst` returns junk for hash, dh_public, dh_in_range, material). `transmitted` and
   `banner` witnesses need a run through `flushTransport` (brief step 4) or a directly built
   related state with `Rel`.

## Verdicts on review findings
- SSH-1, SSH-2, SSH-3 (Astra): confirmed and fixed in round 6 (e9e8bbf7a7); round 7 narrowed
  SSH-1's `requestFull` (cc031368bf). Unchanged.
- Fable finding 4 of round 11 (`bufferFull` too wide): confirmed and fixed, 0ff2bd9bb3.
- E2E-SPEC-1, E2E-SPEC-2, W-3: confirmed and fixed, 572e5326ed.
- E2E-4: confirmed, open (packet adapter, owner decision 9: after the engine).
- W-4: confirmed, open until a Rust work bound exists (charge `Ring::clear` at teardown).
- SSH-D1 (Astra, decisions review): confirmed in part, open.
  - Confirmed: `splitData` (spec premise `readyRoom`) and Rust `split_data` (`ready_room`) need
    a spare ready row, so a full ready queue whose head no longer fits after a rekey cannot
    progress; `outputFailure` excludes data. This belongs to decision 7 (splitData, option B)
    in the flushService step (brief step 4): emit a fitting prefix in place with a cursor, so
    no extra row is needed, and prove progress with room for one record and after a rekey.
  - Needs an owner decision, not implemented: RFC 4254 erratum 3878 (Verified, editorial,
    2015) says the window is decremented by the data length "length field included" (the
    4-byte string length). The spec and Rust debit data octets only, which is what deployed
    implementations do. Adopting the erratum changes window accounting in both directions
    (a peer that sends exactly the window would exceed it under the erratum's reading), so
    whether it goes in the protocol spec, or the data-only reading goes in an Observed layer,
    is the owner's call (owner rule: deviations are a compositional layer).
- SSH-D2 (DH endpoint values): confirmed and fixed, 483265b8e7. The Lean witness
  world's always-true `dh_in_range` goes with correction 4 (`worldOf`, Laws field
  `dh_in_range` as `1 < x < p - 1`).
- SSH-D3: confirmed and already fixed. `bufferFull` holds only for data `process` would append
  (0ff2bd9bb3), with witnesses `full_over_window` and `full_after_eof` (a full channel and an
  invalid post-EOF packet still reach the protocol error). Sequence numbers are `UInt32` in
  the spec (`receiveSequence`, `sendSequence`, wrapping `+ 1`) and `u32` in Rust, so they stay
  modulo 2^32 across rekeys; the no-overflow assumption of decision 1 applies only to `now`,
  `transmitted` and `randomIndex`. The rest of D3 is the brief's order (shared layer, then
  receive/process, then the session trace).
- channelLimit reconciliation: one definition since round 5. Nothing new in main.

## Checks
- At the D2 commit: cargo test (all pass, including the new DH test), clippy -D warnings, fmt,
  `cargo xtask aeneas --check` (up to date), `lake build --wfail` of the whole package (4306
  jobs), specs/endtoend SshEndAll. `#print axioms` of `full_wait_ends`, `step_randomIndex`,
  `receiveDh_draw`, `draws_distinct`, `tick_example`: propext, Classical.choice, Quot.sound.
- main's gate (`cargo xtask verify engine-ssh engines/ssh/verification`, local, private Aeneas):
  exit 0 at 483265b8e7; engines/ssh/verification and specs/endtoend build. Record
  engine-ssh-target/verify-runs/1795036305394628994.json names this worktree.

## Spec inputs (33)
- Rust and a two-sided step theorem (13): identify, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice.
- Rust only (20): preamble, receive, process, flushTransport, flushService, answerOpen,
  answerGlobal, answerRequest, openLocal, globalRequest, channelRequest, sendData, endOutput,
  closeChannel, grantWindow, read, deliverEof, programExit, closeAfterExit, retire.
- Neither: none.

## Next, in the brief's order
1. Gate (`gate.sh`) after each spec change (it passed at 483265b8e7).
2. preamble_refines (correction 6): a Lean `utf8_lead_spec` (the nine table rows), the loop
   lemma `preamble_ok_loop text len pos = ok (validUtf8 (drop pos) && 10 ∉ drop pos && 13 ∉
   drop pos)` by strong induction on `len - pos`, `starts_ssh_spec`, then `preamble_refines` in
   Sends.lean like `banner_refines`, through `validUtf8_iff_fromUTF8`.
3. Correction 4: `Octets`, `worldOf c`, `accountsOf c`, `modelOf c`, `laws_worldOf`; one `Laws`
   field per method of `world::World`, `world::Accounts`, `world::Bytes` (DH fields through
   `Crypto.modPow` and `Config.connection`; `dh_in_range` as `1 < x < p - 1`); replace
   `model.bytes := take Usize.max`. Then Fable finding 4's witness runs on `worldOf config`.
4. Shared layer (brief step 2): Slab/Ring/Ordered specs, `find_channel_spec`,
   `put_channel_view`, `find_opening_spec`, `spare + channels ≤ channel_limit` in Wf,
   `command_refines`, push lemmas.
5. The forks: Commands (15 inputs), Transport (flushes with decision 7 option B and SSH-D1's
   in-place prefix, receive), Process. Then closing under decision 1, then the adapter (E2E-4).
6. Owner decision needed: erratum 3878 (SSH-D1, above).
7. W-4 open until a Rust work bound exists.
8. Benchmarks unchanged (receive 862, flood 825, send 679 instructions per message).
9. Lints: rebuild/lints is not in main.

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange).

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch (each cds into the
worktree before sourcing cand6j-env.sh): lakeb.sh (one target), lakeall.sh (whole package),
lakeend.sh (specs/endtoend targets), leanfile.sh (one file against built imports), gate.sh,
rustchecks.sh, translate.sh. Do not wait on `pgrep lake`: other lanes' builds match it.
Nested `by` blocks inside `first | exact ...` alternatives do not backtrack on failure; use
tactic alternatives (`(left; simp; done)`).
