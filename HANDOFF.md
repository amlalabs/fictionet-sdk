# engine-ssh handoff (2026-11-18, end of round 20; "round 12" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable,
2026-11-18) in its order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch
of the same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 20
Main did not move (64c137f81d, already merged). Fable check of round 19: no findings. Review
findings: reviews-62b/findings/rebuild-engine-ssh.md has no section newer than the 14:41
hourly review; every finding already has a verdict below. No Rust change. Axioms of every new
theorem: propext, Classical.choice, Quot.sound.
- 9935757e31, SshRefines/Dh.lean (the DH answer that receive and flushTransport share):
  `group_of_spec` (the group's prime is `SshSpec.groupPrime`), `session_or_spec`,
  `dh_reply_spec` (KEY_EXCHANGE_FAILED exactly when e or f is out of range, RFC 8268 section
  4; otherwise host key, f, signature, session identifier and keys are the spec's),
  `receiveDh_answers`, `receiveDh_bad`, `answer_dh_spec`, `receive_dh_spec` (every branch of
  `SshSpec.receiveDh`: held, answered, protocol error). The spec's intermediate values are
  named in `namespace Dh` (prime, secret, ours, shared, host, hash, session, signature,
  answered). Machine limits of an answer (owner decision 1): `Dh.AnswerFits` (draw counter,
  identification bodies, our KEXINIT payload, host key, signature fit), asked only when the
  spec answers (`Dh.Answers`).
- 8fa1ed231b, spec side (SshMemory, this lane's package): `SshSpec.Memory.transportKind`
  (KEXINIT, KEXDH_REPLY, NEWKEYS, UNIMPLEMENTED, IGNORE, DEBUG) and `reachable_kinds`: the
  transport queue holds nothing else in any reachable state (induction over every
  transition). `Svc` gained the matching sixth conjunct; `svc_transport` takes the appended
  message's kind (`genericSend_kind`). Why: the Rust `sent_effects` of a global or channel
  request pushes into fixed rings; with `reachable_kinds` a transport flush only sends a
  transport message. SshEngineSpec.lean is unchanged; specs/endtoend imports no SshMemory file.
- d1a788b3ee, SshRefines/Flush.lean: `finish_exchange_spec`, `sent_newkeys_spec`,
  `sent_reply_spec`, `sent_kexinit_spec` (a held KEXDH_INIT is answered through
  `receive_dh_spec`), `sent_nothing_spec`, `sent_transport_spec` (every transport message),
  `transport_number_spec`, `Rel.dhRoom` and `Rel.kexinitFresh` (room for the reply and NEWKEYS
  from `KexOk` and `TransportBounded`), `Dh.HeldFits.answer`, and **`flushTransport_refines`**,
  both sides: `EngineStep.flushTransport`, `transportOutputFailure` (reason 3 for 20..49, else
  2), and no step (closed, unaccounted, empty, no output or notice room, held back by the
  exchange). Hypotheses: `valid`, `Rel`, `Laws`, and two machine limits of decision 1 on the
  spec state: `Dh.HeldFits c a` (answering a held KEXDH_INIT) and `EpochFits a`
  (`a.sendEpoch + 1 < 2^64`). Both go to the closing run hypothesis.
- 5ec9a0961c, SshRefines/SentService.lean (toward flushService): `sent_pause_spec`,
  `sent_disconnect_spec`, `sent_success_spec`, `sent_failure_spec` (both branches;
  `FailureFits`: the failure counter below 2^64, asked only without partial success).

## Done in round 19
Main did not move (64c137f81d, already merged). Axioms of every new theorem: propext,
Classical.choice, Quot.sound.
- afead177f0, Fable check of round 18 (both statement-level, both fixed by strengthening):
  1. Terminal modes: `World::terminal_modes` (new) returns the known modes only, in order;
     `Notice::Terminal` holds `Vec<TerminalMode>` and the view maps it field by field
     (`View.mode`, no spec function inside). `Laws.terminalModes` (no premise): the result is
     `(c.codec.terminalModes b).filter (c.knownTerminalMode ·.1)`. It fits by the new codec
     law `Codec.terminalModes_length` (RFC 4254 section 8: each mode is an opcode byte and a
     uint32), proved for the example codec (`decodeModes_length`). `worldOf`/`laws_worldOf`
     answer it. specs/endtoend builds unchanged.
  2. `OrderedProofs.remove_outside` (a position past the last item: `none`, list kept) and
     `remove_any` (every position: `xs[pos]?` and `xs.eraseIdx pos`).
- 9457fba5fc, brief step 3, openLocal: Rust `on_open_local` now calls `spend_x11` (one copy
  of the grant loop). SshRefines/OpenLocal.lean: `channel_room_spec`, `number_used_spec`,
  `allocate_loop_spec`, `allocate_spec` (= `SshSpec.allocate`, core `Admission.firstFree`),
  `x11_grant_at_spec`, `x11_grant_loop_spec`, `x11_grant_spec` (= `SshSpec.x11Grant` at its
  key), `spend_x11_spec` (view = `spent`, the X11 part of openLocal and receiveOpen),
  `outgoing_loop_spec`, `outgoing_open_allowed_spec`, `openLocal_refines` (`valid`, `Rel`,
  `Laws`; both sides).
- (commit after 9457fba5fc), brief step 3, answerGlobal. Rust: `forward_result` joins its
  refusal tests without short circuits (one branch; the translation had duplicated the
  continuation per test); `authorize_forward` is asked even when the port alone refuses.
  Spec: `Codec.boundPortData_length` (RFC 4254 section 7.1: the data is the bound uint32),
  proved for the example codec; `Laws.boundPortData` lost its `Fits` premise.
  SshRefines/AnswerGlobal.lean: `same_forward_spec`, `local_forward_loop_spec`,
  `local_forward_spec`, `drop_loop_spec` (= the spec's `filter`), `granted_spec`,
  `privileged_spec`, `refusal_eq`, `forward_result_spec` (= `SshSpec.forwardResult`, every
  request and answer), `answerGlobal_refines`. The last takes, besides `valid`, `Rel`,
  `Laws`, two machine limits of owner decision 1 stated on the spec state (as
  `channelRequest_refines` takes `cookieFits`): `userFits` (the authenticated user's
  normalized name fits in memory; the Rust normalizes it to look up the account) and
  `forwardsFit` (the local listener list is shorter than `Usize.max`, so one more can be
  pushed). Both go to the closing step's run hypothesis (brief step 7).

## Done in round 18
Main did not move (64c137f81d, already merged). No Rust or spec change. Axioms of every new
theorem: propext, Classical.choice, Quot.sound.
- a055d75bc6, Fable check of round 17 (both statement-level, both fixed by strengthening):
  1. `channelRequest_refines` takes the draw bound only for an X11 request:
     `draw : IsX11 request → DrawFits a` (the Rust draws only for `ChanReq::X11Req`,
     step.rs:1044). `DrawFits`'s doc names the X11 draw.
  2. `Laws.fakeX11Cookie` is guarded again (`Fits (fakeX11Cookie connection i) → ∃ b, ...`) and
     `World.Supported` lost its `fakeX11Cookie` field (`config_supported` follows).
     `channelRequest_refines` takes `cookieFits : IsX11 request → Fits (c.crypto.fakeX11Cookie
     c.connection a.randomIndex)` and asks the world for a cookie only for X11 (the Rust calls
     `fake_x11_cookie` only there); any other request uses a placeholder from `Laws.empty`
     that the Rust value never reads (`requestValue_view` takes `IsX11 x → ...`).
- cd1b3ba167, SshRefines/Answer.lean: `answerRequest_refines` (`valid`, `Rel`, `Laws`), both
  sides. Refusals: closed, no ready or notice room, no channel, closing, and an empty request
  queue (`pop_nil`, `written_same`: the Rust's write-back leaves the state). Taken: the request
  leaves the ring (`pop_spec`, `Wf.replaced`, `put_channel_view_requests`, `putChannel_held`),
  `request_allowed_spec` (= `SshSpec.requestAllowed`), `Laws.authorizeRequest`, and
  `apply_request_spec` (= `SshSpec.applyRequest` of the view: start budget, X11, xon-xoff, the
  terminal notice with `dimension_spec`; `putChannel_putChannel` for the spec's double write);
  all four ways out (effect or not, reply or not).
- d317445570, SshRefines/Ordered.lean (brief step 2, SSH-S1): `OrderedProofs.get_spec`,
  `push_spec` (in place or growing), `remove_loop_spec` (the swap loop), `remove_spec`
  (`xs.eraseIdx pos`). `Ordered::get_mut` has no caller in the Rust, so no theorem.

## Done in round 17
Main did not move (64c137f81d, already merged). No Rust or spec change. Three more inputs have
a two-sided step theorem (brief step 3); axioms propext, Classical.choice, Quot.sound:
- 3ee9c95f20, SshRefines/Global.lean: `globalRequest_refines` (`valid`, `Rel`, `Laws`), with
  `pending_global_replies_spec` (both counting loops are `SshSpec.pendingGlobalReplies`).
  New `Wf` field `disjoint`: no channel and no pending open share a number (RFC 4254 5.1);
  `Wf.written`, `Wf.rewritten`, `Wf.replaced`, `Wf.removed` and `new_builds` re-establish it
  (`disjoint_set`).
- 9044855876, SshRefines/Open.lean: `answerOpen_refines` (`valid`, `Rel`, `Laws`), the first
  proved step that creates a channel. The open leaves its slab (filter by number =
  `eraseIdx`), the channel is built from `channel_storage` (spare pool or new rings,
  `channel_storage_spec`, `new_channel_spec`, `fresh_view` = `SshSpec.newChannel`) and inserted
  at the freed number (`insert_spec`; free by `Wf.disjoint`, room by `nodup_room`). The new
  state keeps every `Wf` field, `channelRings` and `channelKeys` of the new channel included.
  Slab lemmas: `own_of_keys`, `keys_of_own`, `own_eraseIdx`, `key_inside`,
  `slot_of_mem_openings`.
- e57b6760e8 (statement change, for the next Fable check): `Laws.fakeX11Cookie` no longer
  has a `Fits` premise; `World.Supported` gained `fakeX11Cookie : ∀ i, (c.crypto.fakeX11Cookie
  c.connection i).length ≤ Usize.max` (decision 1: configuration values fit in memory),
  proved for the example configuration (`config_supported`) and used by `laws_worldOf`. Why:
  the Rust computes the cookie of an X11 request before its send check, so the law must
  answer every draw, as `Laws.offer` does. The theorems now assume a world that returns every
  cookie of the configuration; `worldOf c` does so exactly when `Supported c`.
- e845e1d41d, SshRefines/Request.lean: `channelRequest_refines` (`valid`, `Rel`, `Laws`,
  `DrawFits`): `request_peer_spec` (= `outgoingRequestAllowed` and `confirmed`,
  `outgoingRequestAllowed_eq`), `is_notice_spec`, `is_program_spec`, `is_session_spec`,
  `requestValue_view` (= `SshSpec.localRequestValue`); both the X11 path (notice, draw index)
  and the others.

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
Check of round 16 (before round 17), one finding, a witness finding, not statement-level:
- 1 (no witness for the channel-holding branch of sendData, deliverEof, read, programExit,
  closeChannel, closeAfterExit, retire): OPEN. Part done: `answerOpen_refines` (9044855876)
  shows, from every related state, that a channel the Rust creates meets `Wf.channelRings`
  (buffer slots = `buffer_limit`, request slots = `request_limit`) and `Wf.channelKeys`, which
  the finding listed as unconfirmed. The channel run itself closes with brief steps 5 and 6
  (receive, process: the peer's CHANNEL_OPEN and CHANNEL_DATA) under "Witness runs, the
  channel run": open a session, receive CHANNEL_DATA, read a strict prefix then the rest, EOF
  and deliverEof, programExit, closeAfterExit, receive CLOSE, retire. The interim lemma (an
  engine state with a buffered channel and `Rel` to a reachable spec state) was not built: `Rel`
  carries `reach`, the cheapest reachable spec state with a channel is
  `SshSatisfiable.Session.s37` (after key exchange and authentication), and an engine state
  whose view is exactly that needs an inverse of `view` for every field; that work is thrown
  away once the channel run exists.
Check of round 17 (before round 18), two statement-level findings: both fixed in a055d75bc6
(see "Done in round 18"): the draw bound and the cookie bound are now premises of the X11
branch only, `Laws.fakeX11Cookie` is guarded by `Fits` again, and `World.Supported` has no
cookie field.
Check of round 18 (before round 19), two statement-level findings, both fixed by
strengthening in afead177f0: (1) the pty-req notice now carries the world's known modes and
the view has no decode/filter inside (`Laws.terminalModes`); (2) Ordered `remove` has
`remove_outside` and the both-sides `remove_any`. No witness finding this time. Note for the
next check: the DEBUG `Display` notice has the same shape finding 1 had (the view applies
`c.codec.filterDisplay`); fix it the same way (a world `filter_display`, with a codec length
law if the filter keeps the length) before `receive_refines`, which is where it is pushed.
Check of round 19 (before round 20): no findings.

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
- Every finding in reviews-62b/findings/rebuild-engine-ssh.md has a verdict above (checked
  again in round 17: the file has no section newer than the 14:41 hourly review).
- SSH-S1 progress (round 17): slab insert at a freed number lifted to the view
  (`answerOpen_refines`). Round 18: Ordered `get`, `push`, `remove` (d317445570); a channel's
  request ring popped and written back (`answerRequest_refines`). Ring `push_front` not done.
- Round 18: reviews-62b/findings/rebuild-engine-ssh.md has no section newer than the 14:41
  hourly review; every finding in it has a verdict above.
- Round 20: the findings file still has no section newer than the 14:41 hourly review; every
  finding has a verdict above. The check5 `Config.channelLimit` reconciliation stands (one
  definition, done in round 13).

## Checks at 5ec9a0961c (round 20)
- Rust unchanged. cargo test, clippy -D warnings, fmt and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4364 jobs, pass. `#print axioms` of
  `flushTransport_refines`, `sent_transport_spec`, `receive_dh_spec`, `reachable_kinds`,
  `sent_success_spec`, `sent_failure_spec`: propext, Classical.choice, Quot.sound only.
- SshEngineSpec.lean unchanged; specs/endtoend imports no SshMemory or SshRefines file.
- Gate (gate.sh, local, private Aeneas of this worktree, at 5ec9a0961c): FAILED in
  infrastructure before building, as in rounds 13 to 19: "Lake did not complete its protocol;
  Lake failed", startup.log empty. Record verify-runs/1795052326764689643.json names this
  worktree's private Aeneas (engine-ssh/gate-aeneas). Needs the coordinator.

## Checks at 67fde6d20c (round 19)
- cargo test, clippy -D warnings, fmt, `cargo xtask aeneas` and `--check`: pass.
- `lake build --wfail` of the whole package: 4356 jobs, pass. specs/endtoend (spec changed:
  two Codec laws): 7588 jobs, pass, no edit there. `#print axioms` of `openLocal_refines`,
  `answerGlobal_refines`, `forward_result_spec`, `allocate_spec`, `spend_x11_spec`,
  `outgoing_open_allowed_spec`, `remove_outside`, `remove_any`, `laws_worldOf`,
  `answerRequest_refines`: propext, Classical.choice, Quot.sound only.
- Gate (gate.sh, local, private Aeneas of this worktree, at 67fde6d20c): FAILED in
  infrastructure before building, as in rounds 13 to 18: "Lake did not complete its protocol;
  Lake failed", startup.log empty. Record verify-runs/1795050607090925298.json names this
  worktree's private Aeneas (engine-ssh/gate-aeneas). Needs the coordinator.
- Review findings: reviews-62b/findings/rebuild-engine-ssh.md has no section newer than the
  14:41 hourly review; every finding has a verdict below. Main did not move (64c137f81d).

## Checks at d317445570 (round 18)
- Rust unchanged. cargo test, clippy -D warnings, fmt and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4342 jobs, pass. `#print axioms` of
  `channelRequest_refines`, `answerRequest_refines`, `OrderedProofs.get_spec`, `push_spec`,
  `remove_spec`: propext, Classical.choice, Quot.sound only.
- No spec file changed; specs/endtoend imports no SshRefines file.
- Gate (gate.sh, local, private Aeneas of this worktree, at d317445570): FAILED in
  infrastructure before building anything, as in rounds 13 to 17: "Lake did not complete its
  protocol; Lake failed", startup.log (engine-ssh-target/lake-workspaces/e05d9acda1ebe5dc) is
  empty. Record verify-runs/1795047330651611567.json names this worktree's private Aeneas
  (engine-ssh/gate-aeneas). Needs the coordinator.

## Checks at e845e1d41d (round 17)
- Rust unchanged. cargo test, clippy -D warnings, fmt and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package: 4338 jobs, pass. `#print axioms` of
  `globalRequest_refines`, `pending_global_replies_spec`, `answerOpen_refines`,
  `channelRequest_refines`: propext, Classical.choice, Quot.sound only.
- No spec file changed; specs/endtoend imports no SshRefines file.
- Gate (gate.sh, local, private Aeneas of this worktree, at e845e1d41d): FAILED in
  infrastructure before building anything, as in rounds 13 to 16: "Lake did not complete its
  protocol; Lake failed", startup.log (engine-ssh-target/lake-workspaces/e05d9acda1ebe5dc) is
  empty. Record verify-runs/1795045770099313453.json names this worktree's private Aeneas
  (engine-ssh/gate-aeneas). Needs the coordinator.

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
- Rust and a two-sided step theorem (30): identify, preamble, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice, endOutput, grantWindow, sendData,
  deliverEof, read, programExit, closeChannel, closeAfterExit, retire, globalRequest,
  answerOpen, channelRequest, answerRequest, openLocal, answerGlobal, flushTransport (round 20).
- Rust only (3): receive, process, flushService.
- Neither: none.

## Next, in the brief's order
1. Correction 4 leftovers: the Fable round 12 finding 4 witness runs (with steps 4 and 5).
   flushTransport is now proved, so the transmitted and banner witnesses and the rekey-due
   tick witness wait only on receive (a run with send keys needs the peer's KEXINIT,
   KEXDH_INIT and NEWKEYS received). `Fits` premises of `Laws`: identBody, kexPayload, hostKey
   and sign are now discharged in `dh_reply_spec` from `Dh.AnswerFits`/`Dh.HeldFits` (decision
   1, on the spec state). The `Laws.part` range at connection.rs:563 (process) and step.rs
   split_data (flushService) remains.
2. Shared layer leftovers: Ring `push_front_spec` (flushService's split); the
   `spare.len + channels.len ≤ channel_limit` bound in `Wf` (only if a proof needs a recycle
   push to succeed); push lemmas per fixed ring from the spec's reachable bound (as
   `Rel.room`, `Rel.dhRoom`); `remote_port` and `drop_remote_forwards` (receive side; the
   local-listener loops of AnswerGlobal.lean are the pattern).
3. Commands: all 15 channel commands are proved. Lessons (rounds 19, 20): `simp [hc]` with
   `hc : ¬ s.closed = true` rewrites `s.closed` inside every struct literal, so pass an `eta`
   lemma for the literal (Flush.lean, the taken branch); `simp [h]` with `h : x.field = v`
   rewrites inside an `{ x with .. }` literal too, so state the Rust equation with the literal
   on both sides and rewrite it to the state afterwards (Dh.lean, `receive_dh_spec`); a
   struct instance continued on a new line needs its fields at one column; Aeneas tuple
   `let (a, b) ← ..` needs full `simp`, so pick the literal result as the witness and prove
   the equation `by simp`; `case` tags after `cases m <;> simp at hm` can mismatch, so prefer
   `all_goals first | ...`; an `exact f (g rfl h)` can unify the wrong implicit, so give
   `(s := s)` or use `refine f ?_; exact ..`.
4. Transport, in order:
   - flushService: the remaining `sentEffects` arms of service messages: GlobalRequest
     (`sent_global`: `global_out` push, room from the spec's pending-global accounting,
     `pending_global_replies_spec` in Global.lean, and `remote_forwards` Ordered push with a
     `Usize` machine limit), ChannelRequest (`sent_channel_request`: `live_by_peer`,
     `channel_at`/`get_mut` write-back, `requests_out.push_growing`, X11 flags), ChannelClose,
     ChannelOpen (`mark_open_sent`, openings slab `get_mut` by number), ChannelOpenConfirmation
     (`find_channel`, notice push). Done: pause, disconnect, success, failure
     (SentService.lean); the transport arms (Flush.lean). Then `sent_service_spec` (all
     service messages; `ready.all nonKex` from `reachable_ready_nonKex`), then
     `flushService_refines`: taken side, `outputFailure`, and the refusal side, which needs
     owner decision 7 (approved): fix the `splitData` cut from the payload limit with a
     data-size law in `Config.Valid` (engine spec, citing RFC 4254 5.2), with `push_front_spec`
     and the split lemma (SSH-S2).
   - Before receive, fix the DEBUG `Display` notice the way terminal modes were fixed (a world
     `filter_display`, a codec length law if the filter keeps the length).
   - receive: `receive_kexinit_spec` (against `receiveKexinit`, `Ssh.chooseFirst`), reuse
     `receive_dh_spec` (its room: `Rel.dhRoom`; its machine limits: `Dh.AnswerFits` on the
     state after the sequence bump), `receive_newkeys_spec` (reuse `finish_exchange_spec`),
     then `receive_refines`. Process after that; it needs `userFits` for `normalize_user`.
   - Closing (brief step 7): one run hypothesis gathering TickFits, ReportFits, DrawFits,
     EpochFits, FailureFits, Dh.HeldFits, Dh.AnswerFits, cookieFits, userFits and
     forwardsFit (owner decision 1), with the horizon and the default configuration and
     witnesses meeting it. Then the adapter (E2E-4, owner decision 9: after the engine).
5. Open finding items: Fable check of round 16 finding 1 (the channel run, see above); the
   rekey-due tick witness; the run_example extensions and the transmitted and banner
   witnesses; E2E-4; W-4; the rest of SSH-H1 (14:41: `read_most` derived from the Rust
   transition, the two-read witness).
6. Waits on the owner: RFC 4254 erratum 3878 (SSH-D1) only.
7. specs/endtoend should state that composed connections have different
   `Config.connection` (the hypothesis `draws_distinct` leaves to the composition). That
   package belongs to another lane.
8. For the coordinator: the local gate's Lake infrastructure failure (rounds 13 to 20, see
   checks).
9. Benchmarks unchanged (receive 862, flood 825, send 679 instructions per message).

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).
- `sending_channel`'s doc comment in step.rs says "confirmed" but the code does not check it,
  and the spec's endOutput does not require it; the doc is wrong, the code matches the spec.

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange or
X11 request; `channelRequest_refines` takes it, and the cookie's `Fits`, only for X11).
Round 19: `answerGlobal_refines` takes `userFits` (`a.auth.accepted = true → Fits
(c.normalizeUser a.auth.user)`) and `forwardsFit` (`a.localForwards.length < Usize.max`), both
machine limits of decision 1 on the spec state. The authentication proofs (process) will need
the same `userFits` for `normalize_user`. The closing step (brief step 7) gathers all of them into
the run hypothesis; the remaining guarded `Laws` fields (identBody, kexPayload, hostKey, sign,
negotiated, plans, normalizeUser, normalizePassword, changePrompt, fakeX11Cookie) are discharged
the same way where a step proof calls them.
Round 20: `flushTransport_refines` takes `Dh.HeldFits c a` (answering a held KEXDH_INIT: the draw
counter and the reply's byte strings) and `EpochFits a` (`a.sendEpoch + 1 < 2^64`);
`receive_dh_spec` takes `Dh.AnswerFits` (the same limits, asked only when the spec answers);
`sent_failure_spec` takes `FailureFits` (the failure counter, only without partial success).
With these, identBody, kexPayload, hostKey and sign are discharged where the DH answer calls
them.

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
