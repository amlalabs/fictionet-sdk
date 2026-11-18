# engine-ssh handoff (2026-11-18, end of round 8; "round 3" of the 2026-11-18 chain)

Branch rebuild/engine-ssh, merged with main eaa84bddbf (a4fe961a8f). Work follows
crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable, 2026-11-18) in its order. Owner decisions:
crm/ideas/lane-decisions-20261118.md (all twelve made). The old branch of the same name
(2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 8
- 0ff2bd9bb3, brief correction 2 (Fable finding 4, RFC 4254 5.2, 5.3, 6.6): `bufferFull` holds
  only for data `process` would append: head admitted, connection service active, and
  `appendsData` (confirmed, no EOF or CLOSE received, within ownMax, some data inside the
  window). Rust `buffer_full` / `buffer_full_for` match. Re-proved `inv_receiveData`,
  `inv_receiveChannel`, `DataRoom`, `inv_process`, `bufferFull_cases`, `full_releases`.
  Witnesses (SshSatisfiable/Limits.lean): `full_over_window` restated (bufferFull false,
  `process` and `excessError` both enabled, both disconnect with reason 2), new `full_after_eof`
  (full buffer, EOF received, more data: `process` enabled, disconnects with reason 2). Rust
  tests for the three cases.
- Same commit, brief correction 6: SshRefines/Utf8.lean proves `validUtf8_iff_fromUTF8`
  (RFC 3629's table = Lean core's `String.fromUTF8?`), no translation imported. The Rust
  `preamble_ok` checks one RFC 3629 sequence per step (`utf8_lead`, `utf8_tail`).
  `preamble_refines` is NOT proved (see Next, item 1).
- 8914fc9377 + 5111198c77, brief correction 1: merged main (5d3e2f1069). specs/endtoend:
  `SshEndEngine.check` for `.process` now also tests `!bufferFull config s && !requestFull config
  s`, and `check_sound` passes both premises. No end-to-end statement changed. SshEndEngine,
  SshEndHistory, SshEndAdapter, SshEndRelease and SshEndControl built on that merge (the control
  runs pass with globalLimit = requestLimit = 1, so `SshSatisfiable.Config` keeps them).
- 572e5326ed, brief correction 3 (findings W-3, E2E-SPEC-1, E2E-SPEC-2), see Verdicts.
  `Crypto.modPow` (with `modPow_eq`), `Config.connection`, `draw_indices_distinct`; `receiveDh`
  checks e before any exponentiation; Rust `dh_reply` checks e before `dh_public`. Example
  client e = 4 = g^2. Re-proved: SshReceiveKeys.dh_keys, SshMemory.Kex.kex_receiveDh,
  SshTransportCapacity, SshOutputCapacity.quiet_dh, SshReadyCapacity, SshWork.Offer.own_dh,
  SshWork.Reach.key_dh, SshWork.Receive.receiveDhW_value / _work, the protocol run
  (SshSatisfiable/Protocol.lean: K = 16, digest over (4, 4, 16)).
- e33aa9f180, brief correction 5: SshRefines/Returns.lean, `answered` and `command_returns`
  (every application command and drain gets `some` observation; `refuses` takes it as
  `returns`).
- a4fe961a8f: merged main eaa84bddbf (benches, core recvbuf, DNS); no SSH file changed.

## Verdicts on review findings
- SSH-1, SSH-2, SSH-3 (Astra): confirmed and fixed in round 6 (e9e8bbf7a7); round 7 narrowed
  SSH-1's `requestFull` (cc031368bf). Unchanged.
- Fable finding 4 (`bufferFull` too wide): confirmed and fixed, 0ff2bd9bb3.
- E2E-SPEC-1 (draws repeat across connections): confirmed (cookie, exponent and fake X11
  cookie were indexed by `randomIndex` alone, which starts at 0). Fixed, 572e5326ed:
  `Config.connection`, draws indexed by `(c.connection, s.randomIndex)`. Owner decision 1 does
  not touch the index, so it was done alone.
- E2E-SPEC-2 (example e = 2 = g^1 fails ClientDhOk): confirmed and fixed, 572e5326ed.
- W-3 (DH powers before the peer check): confirmed and fixed, 572e5326ed.
- E2E-4 (`Interface.Engine.payloads` has no error result): confirmed
  (`payloads : List Material → List Nat → Bytes → List Bytes`). Open: it belongs to the packet
  adapter, which owner decision 9 schedules after the SSH engine finishes.
- W-4 (work bound in Rust must charge teardown): confirmed. Rust `stop` clears three rings with
  `Ring::clear`, one pop per occupied slot (at most inboxLimit + readyLimit + transportLimit).
  Open: no Rust work theorem exists yet; charge it there when one is stated.
- channelLimit reconciliation: one definition since round 5 (check5's `Config.channelLimit`
  and `receiveOpen` branch plus this branch's `0 < channelLimit`; `reachable_channel_bound` and
  `reachable_channels` both kept). Nothing new in main.

## Checks
- At 572e5326ed / e33aa9f180: cargo test, clippy -D warnings, fmt, `cargo xtask aeneas
  --check`, `lake build --wfail` of the whole engines/ssh/verification package (4300 jobs, no
  sorry). Axioms of every `*_refines`, `command_returns`, `validUtf8_iff_fromUTF8`: propext,
  Classical.choice, Quot.sound.
- NOT yet run to completion this round: main's gate and specs/endtoend after 572e5326ed. The
  env switched mid-round to a private Aeneas checkout (aeneas-private/...engine-ssh), which
  rebuilds every core translation. Three end-to-end builds and the gate were OOM-killed by the
  shared slice (the gate scope peaked at 16G, under its own 20G cap; journalctl shows
  'oom-kill'). Before that, SshEndEngine/History/Adapter/Release/Control built on the first
  merge. First thing next round: `gate.sh` (it builds specs/endtoend too). Stale generated
  manifests that pinned engine-ssh-target/lean-backend were moved (not deleted) to
  manifest-backups/engine-ssh-<stamp>/ so the gate stops refusing the private library.

## Spec inputs (33)
- Rust and a two-sided step theorem (13): identify, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice.
- Rust only (20): preamble, receive, process, flushTransport, flushService, answerOpen,
  answerGlobal, answerRequest, openLocal, globalRequest, channelRequest, sendData, endOutput,
  closeChannel, grantWindow, read, deliverEof, programExit, closeAfterExit, retire.
- Neither: none.

## Next, in the brief's order
1. preamble_refines (correction 6). Needed: a Lean `utf8_lead_spec` (the nine table rows),
   the loop lemma `preamble_ok_loop text len pos = ok (validUtf8 (drop pos) && 10 ∉ drop pos
   && 13 ∉ drop pos)` by strong induction on `len - pos` (one step per sequence; CR and LF are
   single bytes, so only lead bytes need the check), `starts_ssh_spec` (`take 4 = "SSH-"`),
   then `preamble_refines` in Sends.lean like `banner_refines`, using
   `validUtf8_iff_fromUTF8`.
2. Correction 4: `Laws` has fields only for methods the proved steps call, and
   `Run.worldInst` returns junk for the rest (`hash := []`, `dh_public := 2`,
   `material := emptyMaterial`). Write `Octets`, `worldOf c`, `accountsOf c`, `modelOf c` and
   `laws_worldOf` (brief, Lean statements item 1), one `Laws` field per method of
   `world::World`, `world::Accounts`, `world::Bytes`. The DH fields: `dh_public w g d` reads as
   `c.crypto.modPow 2 (c.crypto.exponent c.connection d (q g)) (p g)`, `dh_shared` likewise
   with e, `dh_in_range` as `1 ≤ x < p`. Replace `model.bytes := take Usize.max`.
3. Shared layer (brief step 2): Slab get/get_mut/insert/remove/key_at/position specs, Ring
   front/front_mut/push_front, Ordered push/get/get_mut/remove, `find_channel_spec`,
   `put_channel_view`, `find_opening_spec`, `spare.len + channels.len ≤ channel_limit` in Wf,
   `command_refines`, push lemmas with room from the reachable bounds.
4. Then the forks of the brief's table: Commands (15 inputs), Transport (flushes, receive),
   Process.
5. Owner decision 7 (splitData, option B) is made: add to `Config.Valid` that data encodes in
   at most its length plus 13 octets, add the premise that the whole message does not fit, and
   fix the cut at `sendPayloadLimit − 13`; the Rust computes the cut from
   `send_payload_limit`. Not done yet: it belongs with the flushService proof (brief step 4).
6. Owner decision 1 (supported domain, machine limits as a hypothesis on the run, fail-closed
   refusal): for the closing theorem (brief step 7). TickFits, ReportFits and DrawFits become
   that hypothesis.
7. Adapter (E2E-4 with it) after the engine (owner decision 9).

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange).

## Measured (unchanged since round 6; perf instructions:u, R = 20000)
receive-1/1460 862, flood-1/1460 825, send-1/1460 679 instructions per message. Ssh is 984
bytes. Benchmarks move to divan (now in main) in a later round.

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch (each cds into the
worktree before sourcing cand6j-env.sh): lakeb.sh (one target), lakeall.sh (whole package),
lakeend.sh (specs/endtoend targets), leanfile.sh (one file against built imports), gate.sh,
rustchecks.sh, translate.sh. Do not import Mathlib modules the package does not already use.
