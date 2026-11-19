# engine-ssh handoff (2026-11-18, end of round 26; "round 17" of the 2026-11-18 chain)

Branch rebuild/engine-ssh. Work follows crm/ideas/lane-briefs-fable-20261118/ssh.md (Fable,
2026-11-18) in its order. Owner decisions: crm/ideas/lane-decisions-20261118.md. The old branch
of the same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 26
Main did not move (f1fecf0200). The round 25 gate run had not finished (log ends mid-run). Axioms
of every new theorem: propext, Classical.choice, Quot.sound. No Rust change in src/.
- 42371b4485, Fable check of round 25 (statement-level, fixed by strengthening as the finding
  proposed): `receive_data_spec`'s `room` premise now also takes `ch.received_eof = false`,
  `ch.received_close = false` and `(m.bytes data).length ≤ ch.own_max.val`, so ring room is asked
  only where the Rust pushes; the three refusals (EOF, CLOSE, longer than own_max) need none,
  matching `SshSpec.bufferFull` (`appendsData`). Only the call site after the refusals changed.
- f497870227, SshRefines/QueueRequest.lean: `requestsIn_held`, `requestsOut_held`,
  **`queue_channel_request_spec`** (= `SshSpec.queueChannelRequest`, every branch).
  SshRefines/RequestReply.lean: **`receive_request_reply_spec`** (= `SshSpec.receiveRequestReply`,
  every branch). `apply_request_spec` now asks one free notice slot (was: notices below
  noticeLimit) and lost the unused `Agrees`; `answerRequest_refines` unchanged in statement.
- 77d435b6d3, SshRefines/ReceiveClose.lean: `owed`, `owed_to_spec`, `receive_close_loop_spec`
  (one turn of the ready ring), `closeKeeps`, `kept_view`, **`receive_close_spec`**.
- 5d0f5ed3b8 (Sol, gpt-6.1-sol, checked by me): engines/ssh/tests/differential.rs, 75 typed
  scenarios from russh 0.64.1 tests, OpenSSH regress (rekey.sh, forwarding.sh) and RFC
  4250-4254; 72 pass, 3 ignored with a classification. Table, reproductions and the existing
  bench numbers: ../engine-ssh-scratch/difftest-table.md. See "Verdicts", differential tests.
- 69cbec6f5b, SshRefines/GlobalReply.lean: `stateTuple`, `drop_remote_loop_spec`,
  `drop_remote_forwards_spec`, `drop_view`, `ReplyGrows`, **`receive_global_reply_spec`** (every
  branch). New machine limit of decision 1: `RemoteFits`, asked only under `ReplyGrows`
  (accepted zero-port tcpip-forward with an allocated port in 1024..65535).
- eb38bf23d0, SshRefines/ChannelNotice.lean: `noticeArm`, **`channel_notice_spec`**.
- 91bcdae630, SshRefines/ReceiveChannel.lean: `dataOf`, **`receive_channel_spec`** (every
  message; segment room asked only for kept data).
- b9d6449a3c, SshRefines/ConnectionMessage.lean: `dataTo`, `ConnectionRoom`,
  **`connection_message_spec`** (every message). connection.rs is now proved function by function.
- 36bbde0dc5, SshRefines/ProcessMessage.lean: `number_spec`, `active_service_spec`, `processArm`
  (the body of `SshSpec.process` after its guards, as written there), `ProcessRoom`,
  **`process_message_spec`** (every message).
- e1a6d70b52, SshRefines/Process.lean: `ProcessRoom.inbox`, `process_cons`, **`process_spec`**
  (= `SshSpec.process` of the view).
- Tooling: a multi-line `{ x with a := .., \n b := .. }` fails to parse unless the continuation
  field is indented past the `{`. A hypothesis about a `let`-bound state (`s1`) is not used by
  simp against the expanded struct in the goal; restate it with the explicit `{ s with .. }`
  (`hd'`, `none'`) or pick the witness as the explicit struct. Compare a spec match against a
  named copy (`processArm`) by an unfolding lemma (`process_cons`, proved by `rfl`) instead of
  simp on both sides.

## Done in round 25
Round 24 was stopped with `queue_global_spec` uncommitted; it built and is committed here.
Main did not move (f1fecf0200, merged in d06e9f7c26). The Fable finding relayed for this round
(`Supported.displayFits`, unguarded `Laws.filterDisplay`) is the round 23 check, already fixed
by strengthening in 71bf21a8b0 (see "Done in round 24"). Axioms of every new theorem: propext,
Classical.choice, Quot.sound. No Rust change.
- d3f12f8a62, SshRefines/QueueGlobal.lean: **`queue_global_spec`** (= `SshSpec.queueGlobal`).
- f51b616ce6, SshRefines/OpenReply.lean: `sent_open_view` (the spec's search for a sent,
  unanswered open is slot `id`), `sent_local_open_spec`, `drop_opening` (the spec's filter on
  the number, `Wf` kept), **`receive_open_failure_spec`** (= `SshSpec.receiveOpenFailure`).
  SshRefines/Confirm.lean: `peer_free_spec` (= `SshSpec.peerFree`), `open_to_channel` (open
  leaves its slot, a fresh channel takes the number: the spec's filter and `newChannel`
  appended; `answerOpen_refines` still has its own inline copy of this, to fold onto the lemma
  later), **`receive_confirmation_spec`** (= `SshSpec.receiveConfirmation`, every branch).
- 52b2d51db9, SshRefines/Incoming.lean: `reasons` (open failure codes 1, 3, 4),
  `remote_port_spec`, `incoming_open_allowed_spec` (= `SshSpec.incomingOpenAllowed`),
  `open_failure_spec`, **`receive_open_spec`** (= `SshSpec.receiveOpen`, every branch).
- eb9870b335, SshRefines/ReceiveData.lean: **`receive_data_spec`** (= `SshSpec.receiveData` on
  the channel in slot `pos`). The cut goes through `Laws.part` from 0 to the window, below the
  data's length: this discharges the `Laws.part` range for process. Segment-ring room is asked
  only when some data is kept (`take window ≠ []`), which is where `process` waits
  (`SshSpec.bufferFull`).
- Tooling: the `let (o, back) ← get_mut ..` tuple bind is not reduced by `simp only`/`dsimp`
  (no matcher; `receive_data.match_1` is the Option match). Close the Rust side with full
  `simp [hget, hsl, ...]`, giving branch facts in simp normal form (`¬ ch.own_max.val <
  sl.val.length`, `0 < tk.val`, an `if` on `.val` comparisons), then `rw [htk, bind_ok, hi2,
  bind_ok]` for the arithmetic binds. A `¬ b = true` hypothesis passed to simp rewrites `b` to
  `false` everywhere, struct fields included; finish with `simp only [e1, e2]`.

## Done in round 24
Main moved once (f1fecf0200, merged in d06e9f7c26). Axioms of every new theorem: propext,
Classical.choice, Quot.sound.
- 71bf21a8b0, Fable check of round 23 (statement-level, fixed by strengthening as the finding
  proposed): `Laws.filterDisplay` is now guarded, `∀ b, Fits (c.codec.filterDisplay (m.bytes b))
  → ∃ b', ...`, like the other byte-returning laws. `ReceiveFits.display` asks the machine limit
  only for a taken always-display DEBUG that is not skipped; it reaches `receive_message_spec`
  through `DispatchRoom.display`. `World.Supported.displayFits` is deleted; `laws_worldOf`
  proves the guarded law with no assumption on the filter. Witness, SshRefines/Display.lean:
  `caret` (caret notation, each control character as two characters) lengthens text
  (`caret_lengthens`), has no bound over all texts (`caret_unbounded`), and meets the
  hypotheses: `caretConfig` is valid and supported, `caret_laws`, and `caret_receiveFits` in
  every spec state for a text of at most half of memory. A receive run that filters a DEBUG
  text goes with the witness runs (Next, item 2).
- a1887f27dd, brief step 6 (process), SshRefines/Continue.lean: `remaining_kept` (a plan less
  the completed methods as a multiset is the plan with each name's first occurrences left
  out, which is what the Rust walk keeps), `eraseDups_addAll`, `MethodsWf`, `has_spec`,
  `add_spec` (three slots never run out: `all_three`), `inner_spec`, `outer_spec`,
  **`can_continue_spec`** (= `SshSpec.canContinue` of the view). SshRefines/AuthResult.lean:
  `auth_reply_spec`, **`auth_result_spec`** (both outcomes; the method is recorded only while
  needed; machine limit `grow`: one more completed method fits, asked only for a success).
- 4ab4829ee6, Rust: `authenticate` split into `begin_request` (RFC 4252 section 5 reset) and
  `authenticate_method` (the method arm), same behavior, shorter translation (tests, clippy,
  fmt, Aeneas check pass). SshRefines/AuthChecks.lean: `session_spec`, `publickey_ok_spec`,
  `hostbased_ok_spec` (exact Boolean equalities with the spec's checks), `changereq_spec`,
  `password_spec`, `password_change_spec` (against `passwordArm`, `passwordChangeArm`).
  SshRefines/Authenticate.lean: `resetAuth`, `methodArm`, `authenticate_unfold`
  (`SshSpec.authenticate` through them, by cases), `begin_request_spec`,
  `authenticate_method_spec` (every method), **`authenticate_spec`** (= `SshSpec.authenticate`
  of the view). Machine limits gathered in `AuthFits` (plans of the requested user and
  service, `grow`, `MaterialsFit`, the change prompt, the normalized user when the service is
  available, the normalized passwords of a password request).
- 4df7af56a6, SshRefines/Service.lean: `serviceArm`, **`service_request_spec`** (RFC 4253
  section 10, every branch), `userauth_started_spec`.
- d06e9f7c26, merged main f1fecf0200 (119 commits; no conflict; no SSH file, specs/endtoend or
  core change). Rust checks and `cargo xtask aeneas --check` pass after it.
- SshRefines/QueueGlobal.lean: **`queue_global_spec`** (= `SshSpec.queueGlobal` of the view,
  every branch), the first connection.rs function for process.

## Done in round 23
Axioms of every new theorem: propext, Classical.choice, Quot.sound.
- 19637e25cc, Fable check of round 22 (two statement-level findings, both fixed by
  strengthening) and Astra 19:07 SSH-H1:
  1. `Codec.filterDisplay_length` removed (RFC 4251 9.2 lets the filter replace a control
     character with a longer safe sequence). The bound is `World.Supported.displayFits` (a
     text that fits in memory still fits once filtered), used by `laws_worldOf`; the example
     configuration meets it. `Laws.filterDisplay` unchanged; world.rs doc corrected.
  2. `Config.DataBounds`' cut half now asks only for `0 < n < bytes.length`; `cut_valid` and
     `data_split` take the two premises, discharged in `step_data`, `data_head_moves` and
     `flushService_refines` from `split_fits` (cut ≥ 32755) and `cut_lt`.
  3. Astra 19:07 SSH-H1 (confirmed against RFC 4253 7: "server and client have different
     preferred algorithm"): Rust `wrong_guess(c, s)` compares the first kex and host key names
     of the two KEXINITs (`same_first`), called in `accept_kexinit` with the exchange's own
     offer; `SshSpec.wrongGuess`'s success arm compares the two heads (failure arm kept).
     `same_first_spec`, `wrong_guess_spec` (caller `receive_kexinit_spec` unchanged).
     `wrongGuessW` charges two comparisons, no second negotiation (bound now
     `kexinitNames c + 3`). Tests `a_guess_is_wrong_when_the_preferred_algorithms_differ`
     (fails on the old code: the guessed NEWKEYS closed the connection) and
     `a_guess_is_right_when_the_preferred_algorithms_match`.
- 41854fc832, brief step 6 (process), SshRefines/Auth.lean: `method_eq_spec`,
  `count_loop_spec`, `count_spec`, `remaining_count`, `remaining_isEmpty` (`SshSpec.remaining`
  is multiset difference), `plan_done_spec`, `auth_complete_spec` (= `SshSpec.authComplete`),
  `method_needed_spec` (= `SshSpec.methodNeeded`), `password_protected_spec`
  (= `SshSpec.passwordProtected`). New machine-limit premises (owner decision 1, guards of
  `Laws.plans` and `Laws.negotiated`): `PlansFit c user service` and `MaterialsFit (view m c s)`.
  `MaterialsFit` should be derivable from `Rel` (the names come from the two KEXINITs); if not,
  it joins the closing run hypothesis.
- ae3bad27b8, merged main 5a98eb194c (605 commits; only conflict: HANDOFF.md, deleted in main,
  kept here). Translation unchanged (`cargo xtask aeneas --check` passes); whole package
  builds; specs/endtoend builds.
- Lints: main now has rebuild/lints. Main's CONTRIBUTING.md ("Lints") exempts a crate under
  engines/ whose refinement proof is in progress: it keeps its own `[lints.rust]` table until
  its top theorem is proved. So the migration is not due yet; do it after step 7.

## Done in round 22
Main did not move (64c137f81d, already merged). Review findings file: no section newer than the
17:09 hourly review; every finding has a verdict below. Axioms of every new theorem: propext,
Classical.choice, Quot.sound.
- 633188f7af, Fable check of round 21, finding 2 (fixed): `Config.DataBounds` now also states
  that both pieces of a cut sendable data message are sendable (`messageSendValid` of `take n`
  and `drop n`; RFC 4254 5.2: data is any string), proved for the example codec.
  `Config.Valid.cut_lt` (data that does not fit whole is longer than `splitCut`),
  `Config.Valid.cut_valid`; `split_fits` now has users. SshMemory: `Svc`'s service-queue
  conjunct is now `ReadyFrom` (every message was already queued or is `fresh`: no key exchange,
  no data); `sendData` is no longer `Svc` (`kex_sendData`). New SshMemory/ReadyData.lean:
  `DataOk` (every data message in `ready` is `messageSendValid`), `step_data`,
  `reachable_data`, and `data_head_moves` (reachable, data head, send conditions →
  `flushService` or `splitData` is enabled). `flushService_refines`: the branch where the cut
  prefix is not sendable is proved unreachable (exfalso); statement unchanged.
- c81b7204ad, DEBUG display (the round 18 note; brief step 5 prerequisite): `World::filter_display`
  (new) filters the text in `receive_message`; `Notice::Display` holds the result; the view maps
  it as is. `Laws.filterDisplay`; codec law `Codec.filterDisplay_length` (RFC 4253 11.3, the
  filter adds no characters), proved for the example codec; `worldOf`/`laws_worldOf` answer it.
  `View.notice` no longer takes the configuration (`view`, `observation` keep it as `_c`). Test
  `debug_text_is_filtered_before_display`. SshRefines/Negotiate.lean: `contains_spec`,
  `choose_spec`, `chosen_spec`, `admits_spec`, `is_rfc4253_key_spec`, `is_dh_kex_spec`,
  `first_is_spec`, **`negotiate_spec`** (= `SshSpec.negotiate` of the views, both ways) and
  `wrong_guess_spec`.
- ed4308143f, SshRefines/Receive.lean: `receive_kexinit_spec` (every branch of
  `SshSpec.receiveKexinit`, new exchange first), `receive_newkeys_spec` (every branch; epoch bound
  asked only for a taken NEWKEYS), `room_carries`.
- fb107848fc, Rust: `queue_inbound` (one copy of the inbox push; translation 300 lines shorter).
  SshRefines/ReceiveStep.lean: `dispatch`, `receive_dispatch`, `queue_inbound_spec`,
  `may_receive_service_spec`, `receive_message_spec`, `receive_spec` (sequence wraps, skipped
  guess), and **`receive_refines`**, both sides (no step: closed, peer identification unknown,
  ours unsent, inbox full, no notice room). Hypotheses: `valid`, `Rel`, `Laws`, `ReceiveFits`
  (owner decision 1: draw of an exchange a KEXINIT starts, `Dh.AnswerFits` of a KEXDH_INIT not
  skipped, receive epoch of a taken NEWKEYS).

## Done in round 21
Main did not move (64c137f81d, already merged). Fable check of round 20: no findings. Review
findings: one new section (hourly review 17:09, SSH-H1), handled first. Axioms of every new
theorem: propext, Classical.choice, Quot.sound.
- d6c7bea594, Astra 17:09 SSH-H1 (confirmed, fixed by strengthening): `transmitted_refines`
  asked `ReportFits a bytes` for every report, but the Rust adds to the counter only for a live
  connection whose pending stamp is the report's epoch and only when that epoch is the current
  send epoch (engine.rs `impl.transmitted`). Now `report : ReportTaken a epoch → epoch =
  a.sendEpoch → ReportFits a bytes` and `draw : ReportTaken a epoch → DrawFits a` (a taken
  report may begin a rekey). `transmitted_refines_unmatched`: a closed connection or an
  unmatched report refines for every representable byte count, with no limit. The positive
  witness (flush NEWKEYS, drain the old-epoch packet, report it, check the old report clears
  and the next send is allowed) needs a run with keys: it goes with the receive witness runs
  (Next, item 1).
- 95696ed50b, owner decision 7 (approved) and the spare-row part of Astra SSH-D1, spec and
  Rust:
  - Spec (SshEngineSpec.lean): `dataMsg`, `Config.DataBounds` (RFC 4254 5.2: data encodes in
    at most its length plus 13 octets) as the last conjunct of `Config.Valid`, `splitCut`
    (payload limit less 13), `Config.Valid.split_fits` (under a valid configuration the cut
    prefix always fits and is at least 32755 octets). `EngineStep.splitData` now requires that
    the head does not go whole (`whole`), fixes the cut at `splitCut`, and sends the prefix
    under flushService's conditions (output and notice room, accounted, `maySendService`)
    while the rest stays at the head of `ready`. It needs no spare ready entry, so a full
    ready queue with an oversized head after a rekey still progresses (SSH-D1).
  - Spec proofs re-proved for the new step: ReadyCapacity, OutputCapacity, SshCapacity
    (global bound), KexSteps, OutgoingCapacity, SshWork (`splits` is now one candidate,
    `splitW`), Session; `config_valid` proves `DataBounds` for the example codec
    (`config_data_bounds`). specs/endtoend builds unchanged (7588 jobs).
  - Rust (step.rs): `on_flush_service` disconnects for an unsendable non-data head, else calls
    `send_service` (the shared gates); `send_prefix` replaces `split_data`: `split_cut` from
    `send_payload_limit`, `data_prefix`, the sendable check, then the head is cut in place
    through `front_mut` (`drop_data_prefix`, `data_after`) and the prefix is emitted. Tests:
    `data_that_no_longer_fits_is_sent_in_pieces`, `split_needs_no_spare_ready_entry` (ready
    full; the old code stalled there).
- 6c48875257, 87fc1c7c4d, SshRefines/SentChannel.lean: every remaining service arm of
  `sentEffects`: `live_by_peer_spec` (prefix induction, `livePeer`), `sent_close_spec`,
  `sent_confirm_spec`, `sent_open_spec` (`markSent`; the open slab write-back keeps every
  `Wf` field, `disjoint` included), `sent_global_spec` (global_out push; tcpip-forward records
  the remote listener; machine limit `RemoteFits`), `sent_request_spec` (requests_out
  `push_growing`, `waitOut`, X11 grant `x11Of`; machine limit `RequestsOutFits`),
  `get_mut_empty`, `set_opt_none`, `set_opt_same`.
- 37f4624d36, 1f185876d2, ae97afb6d5, 2306fcdb33, SshRefines/FlushService.lean:
  `sent_service_spec` (every non-kex message through `sent_of` to its arm),
  `globalReq_clone`, `chanReq_clone`, `split_cut_spec`, `data_prefix_spec`,
  `drop_data_prefix_spec`, `send_prefix_spec` (`PrefixSendable`, `afterSplit`),
  `may_send_service_spec`, `is_data_of`, `is_data_not`, `SendOpen`, `send_service_shut`,
  `flush_whole`, and **`flushService_refines`**, both sides: `EngineStep.flushService`,
  `splitData`, `outputFailure`, and no step (closed, empty, `SendOpen` fails, the cut prefix
  is not sendable), every spec constructor excluded in each case. Hypotheses: `valid`, `Rel`,
  `Laws`, and `ServiceFits a` (owner decision 1 machine limits on the spec state, each asked
  only for the head that uses it: `FailureFits`, `RemoteFits`, `RequestsOutFits`). The global
  reply room is derived from `Outgoing.reachable_bound` (no hypothesis).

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
Check of round 20 (before round 21): no findings.
Check of round 21 (before round 22), two findings, neither a weakened statement:
- 2 (refusal branch for a data head not shown unreachable; `DataBounds` unused): FIXED,
  633188f7af (see "Done in round 22": codec law in `DataBounds`, `reachable_data`,
  `data_head_moves`, the branch is now exfalso in `flushService_refines`).
- 1 (`EngineStep.splitData` never shown enabled in a reachable state): OPEN, a witness finding.
  It needs a run with a second key exchange under a configuration whose `sendPayloadLimit`
  depends on the material (larger before the rekey, 32768 after), data longer than 32755
  enqueued during the exchange, NEWKEYS sent, then `impl.step (c, s) .flushService` returns the
  `afterSplit`/`splitW` state and a second flush sends the rest whole. The existing runs are all
  on `config` (limit 32768 everywhere) and each step is checked by `decide +kernel`, so this is a
  new run file, not an edit. Goes with the witness runs (Next, item 1). On the spec side
  `data_head_moves` already shows a data head that does not fit is always split, never stalled;
  the Rust test `data_that_no_longer_fits_is_sent_in_pieces` exercises the Rust path.

Check of round 22 (before round 23), two statement-level findings, both FIXED by
strengthening in 19637e25cc: (1) `Codec.filterDisplay_length` dropped, `Supported.displayFits`
in its place; (2) `DataBounds`/`cut_valid`/`data_split` ask only for cuts strictly inside the
data. No witness finding.
Check of round 23 (before round 24), one statement-level finding: `Supported.displayFits` and
the unguarded `Laws.filterDisplay` still excluded every filter that lengthens per character.
FIXED by strengthening in 71bf21a8b0 (guarded law, `ReceiveFits.display`, `displayFits`
deleted, `caret` witness); see "Done in round 24". No witness finding.

Check of round 25 (before round 26), one statement-level finding (`receive_data_spec`'s `room`
asked in the three refusal branches): FIXED by strengthening in 42371b4485 (see "Done in round
26"). No witness finding.

## Verdicts on review findings
- Round 26: reviews-62b/findings/rebuild-engine-ssh.md has no new hourly section after 21:07
  (verdicts below). New coordinator items since then:
  - Differential tests (18:50, 22:50): done in part, 5d0f5ed3b8 (see "Done in round 26"). The
    three classified failures, re-confirmed:
    - `stalled_rekey_cannot_wrap_sequence_under_unchanged_keys`, classified (b), Rust and
      Lean agree: CONFIRMED as a gap, OPEN. While a rekey the peer never answers is pending,
      `sendGeneric` (IGNORE) is still admitted, so after 2^32 packets in one epoch the send
      sequence wraps under unchanged keys. RFC 4344 section 3.1 asks for a rekey at least
      every 2^32 outgoing packets; the reproduction seeds the public counter, so it is a boundary
      case, not a reachable run yet. Fix belongs in the engine spec (a limit, per "specs close to
      RFCs": cite RFC 4344 3.1): count packets per send epoch and refuse generic sends, or
      disconnect, once the next one would reuse a sequence number under the same keys; then the
      Rust and the proofs that touch `emit`/`sendGeneric` (Next, item 3). Check the RFC 4251
      section 9.3.3 citation the scenario uses against the text before writing the spec.
    - `duplicate_forward_failure_preserves_existing_grant` (c) and
      `x11_success_reply_does_not_restore_spent_single_grant` (c): agreed, RFC-permitted
      receiver choices (RFC 4254 7.2, 6.3.1); no change.
  - Paired benchmark against russh: OPEN until the adapter exists (E2E-4): the engine takes
    typed messages and the world's toy crypto, so key exchange and a channel data round are not
    the same work as russh's. Our numbers (perf stat, ten paired runs, medians): receive 967,
    flood 930, send 655 instructions per message, unchanged.
  - Sol for bulk work: used once this round (the differential scenarios).
  - SSH client lane after this one (coordinator): noted, not acted on this round (this round's
    lemmas are the server's connection and authentication layer).
- Hourly review 21:07 (round 25 verdicts):
  - SSH-H1 (prove the plan-order equation before the nested loop): already done.
    `can_continue_spec` (Continue.lean, a1887f27dd) is an exact list equality with
    `SshSpec.canContinue` of the view, order included, through `remaining_kept` (a plan less
    the completed methods keeps each name's first surviving occurrences in plan order) and
    `eraseDups_addAll`; `add_spec` covers `Methods::add`. Nothing more to do.
  - SSH-H2 (must-fix: do not put `MaterialsFit` in the closing run hypothesis; derive it from
    the producer): confirmed. The two installed materials and the pending exchange's material
    all come from `wi.material` on a `types.Negotiated` record (`Laws.material`), so their
    negotiated names fit by `bytes_fit`. To do in the closing step (brief step 7, Next item 3):
    a `ProducedNames` invariant carried through the concrete-run induction (start: three empty
    slots; DH: the call-site record; NEWKEYS send/receive: transfer; copies through
    `cloneMaterial`), then `MaterialsFit` from it twice. It needs the run induction, so it is
    not done this round; `MaterialsFit` stays a premise of `password_protected_spec` and
    `AuthFits` until then, and is not to join the run hypothesis.
  - SSH-H3 (count completed methods once per operation): confirmed as a constant-factor
    redundancy, rejected as must-fix. `auth_complete` recounts `completed` per plan, but
    `completed` grows only while some plan still needs that method (`method_needed`), so its
    count per method is at most the largest per-plan count; the recount costs at most as much
    as counting the plan itself, under twice the current loop and the same order. It runs once
    per USERAUTH_REQUEST, over trusted plans. Changing it re-proves `plan_done_spec`,
    `auth_complete_spec`, `can_continue_spec`; left for after the top theorem, with the
    measurement the finding asks for (first-plan success, first-factor failure, a late match).
  - CROSS-H1 (codec `Uint::run`): not this lane (shared codec, rebuild/codec-perf); the SSH
    engine parses nothing (see the DNS lane note below).
  - CROSS-H2 (shared `ring_slot` in core, runtime-sized deque): noted; core is not this
    lane's to change. With main's Queue/Deque/Table it is the after-top-theorem item (Next,
    item 7): SSH `Ring::get` would call the shared arithmetic, and `clear`/`push_growing` need
    explicit operations in a shared runtime deque.
- DNS lane note (2026-11-18, `layout!` costs about 145 instructions per fixed-field octet):
  checked; not on this engine's hot path. engines/ssh depends only on fictionet-core
  (Cargo.toml) and parses nothing; `layout!` is used by protocols/ssh (authentication.rs,
  transport.rs, host.rs, ssh.rs), which only the adapter (brief step 8, E2E-4) will call. No
  local workaround written; the adapter uses the shared codec as it is then
  (rebuild/codec-perf).
- Round 24: main moved to f1fecf0200 (merged, d06e9f7c26, no conflict); the check5 `Config.channelLimit` reconciliation
  stands (one definition, done in round 13). Every finding in the findings file has a verdict.
- SSH-H1 (hourly review 19:07, `wrong_guess` compares with the negotiated winner): confirmed
  (RFC 4253 7: the guess is wrong when the two sides' preferred kex or host key algorithms
  differ; counterexample: client [group1, group14], server [group14, group1]) and fixed in Rust,
  spec and proof, 19637e25cc. The 17:09 follow-up's old-epoch report witness stays open with the
  witness runs.
- Main moved (19:30) and "use what main already has" (19:40): main merged (ae3bad27b8). This
  round wrote no new data structure; the plan counting is over the engine's own `Methods`.
  The SSH `Ring`/`Slab`/`Ordered` predate main's Queue/Deque/Table; replacing them would
  change the translation under ~30 proved steps. Left for after the top theorem; to compare
  with core/verification Queue/Deque/Table then.
- Strict lints: main has rebuild/lints, but CONTRIBUTING.md exempts engines whose refinement
  proof is in progress; not due until the top theorem.
- SSH-H1 (hourly review 17:09, `ReportFits` unconditional in `transmitted_refines`):
  confirmed against engine.rs `on_transmitted`/`impl.transmitted` (the addition runs only for a
  live, pending, current-epoch report) and fixed by strengthening, d6c7bea594. Open: the
  positive witness (old-epoch report after NEWKEYS) goes with the receive witness runs.
- SSH-D1: the spare-row part is confirmed and fixed (95696ed50b: `splitData` sends the cut
  prefix from the head's own slot, no spare ready entry; Rust `send_prefix`; test
  `split_needs_no_spare_ready_entry`). The credit part (RFC 4254 erratum 3878: whether the
  string length field counts against the window) still waits on the owner; the step does not
  touch the window, so the erratum changes only `sendData`'s debit.
- SSH-1, SSH-2, SSH-3 (Astra): confirmed and fixed in round 6 (e9e8bbf7a7); round 7 narrowed
  SSH-1's `requestFull` (cc031368bf). Unchanged.
- Fable finding 4 of round 11 (`bufferFull` too wide): confirmed and fixed, 0ff2bd9bb3.
- E2E-SPEC-1, E2E-SPEC-2, W-3: confirmed and fixed, 572e5326ed.
- E2E-4: confirmed, open (packet adapter, owner decision 9: after the engine).
- W-4: confirmed, open until a Rust work bound exists (charge `Ring::clear` at teardown).
- SSH-D1 (rounds 13 to 20): confirmed in part; see the round 21 entry above for the fix of the
  spare-row part.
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
- Round 22: main did not move; the check5 `Config.channelLimit` reconciliation stands (one
  definition). The findings file's newest section is still the 17:09 hourly review; every
  finding has a verdict above.

## Checks (round 26)
- Rust (rustchecks.sh, after the differential tests landed): cargo test (36 unit tests, 72
  differential scenarios, 3 ignored), clippy -D warnings (--no-deps), fmt, `cargo xtask aeneas
  --check`: pass. No src/ change, so the translation is unchanged.
- `lake build --wfail` of the whole package at e1a6d70b52: 4426 jobs, pass. No spec file changed.
- `#print axioms` of every theorem added this round: propext, Classical.choice, Quot.sound.
- Gate: run 1 (at b9d6449a3c) failed in infrastructure ("Lake did not complete its protocol",
  empty startup.log) while I was running lake builds of the same package beside it; run 2 at
  e1a6d70b52 with nothing else building failed the same way (record
  engine-ssh-target/verify-runs/1795073440617893675.json names this worktree; the Lake
  workspace lake-workspaces/e05d9acda1ebe5dc has a one-byte startup.log). So this is not
  interference from my builds. It fails before any Lean file is elaborated. The direct
  `lake build --wfail` of the same package passes (above). The round 24 gate passed from a
  different workspace (f24796f0f02c7a4c). Next round, first step: find why Lake stops in that
  workspace (compare it with f24796f0f02c7a4c; the generated lakefile is dated 13:50), and
  ask the coordinator before deleting anything under engine-ssh-target/lake-workspaces.

## Checks (round 25)
- No Rust change this round and main did not move, so the round 24 Rust checks stand
  (cargo test, clippy -D warnings, fmt, `cargo xtask aeneas --check`).
- `lake build --wfail` of SshRefines at eb9870b335: 4263 jobs, pass. No spec file changed.
- `#print axioms` of `queue_global_spec`, `sent_open_view`, `drop_opening`,
  `receive_open_failure_spec`, `peer_free_spec`, `open_to_channel`,
  `receive_confirmation_spec`, `incoming_open_allowed_spec`, `open_failure_spec`,
  `receive_open_spec`, `receive_data_spec`: propext, Classical.choice, Quot.sound only.
- Gate (gate.sh, at eb9870b335): started, not finished when this round ended; log
  ../engine-ssh-scratch/r25-gate1.log. The next round checks its result first.

## Checks (round 24)
- At 4ab4829ee6 (the Rust change): cargo test (36 tests), clippy -D warnings, fmt,
  `cargo xtask aeneas` and `cargo xtask aeneas --check`: pass.
- `lake build --wfail` of the whole package at 4df7af56a6: 4398 jobs, pass. No spec file
  changed this round (SshEngineSpec.lean untouched), so specs/endtoend is as in round 23; the
  gate builds it anyway.
- `#print axioms` of `caret_unbounded`, `caret_laws`, `caret_receiveFits`, `receive_refines`,
  `has_spec`, `add_spec`, `can_continue_spec`, `auth_reply_spec`, `auth_result_spec`,
  `publickey_ok_spec`, `hostbased_ok_spec`, `password_spec`, `password_change_spec`,
  `authenticate_unfold`, `begin_request_spec`, `authenticate_method_spec`,
  `authenticate_spec`, `service_request_spec`, `userauth_started_spec`: propext,
  Classical.choice, Quot.sound only.
- Gate (gate.sh, local, `cargo xtask verify engine-ssh engines/ssh/verification`, at
  4df7af56a6): PASSED (engines/ssh/verification, specs/endtoend, specs/tracecheck build).
  Record verify-runs/1795067474043952020.json names this worktree and its private Aeneas.
- Benchmarks: no change to the hot path (authentication only splits one function into two
  calls per USERAUTH_REQUEST); the round 22 numbers stand (receive 967, flood 930, send 655
  instructions per message).

## Spec inputs (33)
- Rust and a two-sided step theorem (32): identify, preamble, peerIdentification,
  invalidIdentification, transportError, transportLost, disconnect, transmitted, rekey, tick,
  sendGeneric, banner, drainTransport, drainNotice, endOutput, grantWindow, sendData,
  deliverEof, read, programExit, closeChannel, closeAfterExit, retire, globalRequest,
  answerOpen, channelRequest, answerRequest, openLocal, answerGlobal, flushTransport,
  flushService, receive. (`receive_refines` re-checked after the `ReceiveFits.display` change.)
- Rust only (1): process. Every function it calls is now proved equal to its spec function
  (round 26: `process_spec` = `SshSpec.process` of the view). What is left is the two-sided step
  theorem `process_refines` (Next, item 1).
- Neither: none.

## Next, in the brief's order
1. `process_refines` (brief step 6, the last input). Every function under it is proved:
   `process_spec` (Process.lean) is `SshSpec.process` of the view under `ProcessRoom` for the
   head packet (ProcessMessage.lean: `ConnectionRoom` (output and notice room, the ready batch,
   segment room only for kept data, `RemoteFits` only under `ReplyGrows`), transport room, and
   `AuthFits` only for an authenticated USERAUTH_REQUEST). Write the step theorem with three
   branches: the five guards of `EngineStep.process` hold and `process_spec` applies; they fail
   and `excess_head` holds, giving `EngineStep.excessError`; neither, giving no step. Needs
   `excess_head_spec`, `buffer_full_spec`, `request_full_spec` (exact Boolean equalities with
   `SshSpec.excessHead`, `bufferFull`, `requestFull`; Rust connection.rs:112-216) and the
   discharge of `ProcessRoom` from the guards: `transportRoom`, `readyBatchRoom`, `noticeRoom`
   (slots are limit + 2) and `Rel`'s output reserve; the data field from `bufferFull = false`
   with `confirmed`/`receivedClose` from the channel arm (the Fable round 25 fix makes this
   possible); `RemoteFits` and `AuthFits` become hypotheses of `process_refines` asked only for
   that head (owner decision 1), `MaterialsFit` inside `AuthFits` stays until the closing step
   (SSH-H2).
2. Witness runs: Fable round 12 finding 4 (run with peer input), the rekey-due tick witness,
   the transmitted and banner witnesses, the SSH-H1 (17:09) old-epoch report witness, the round
   16 channel run, Fable round 21 finding 1 (the splitData run), a wrong-guess run (exactly one
   packet skipped, as in the Rust test), and a DEBUG run under `Display.caretConfig`.
3. Differential-test finding (b), sequence wrap during a stalled rekey (see "Verdicts", round
   26): engine-spec limit citing RFC 4344 section 3.1, Rust, and re-proofs of what it touches
   (`emit`, `sendGeneric_refines`, `flushTransport_refines`, `flushService_refines`, and the
   SshMemory/SshCapacity proofs over `emit`). Unignore the scenario once it passes. Can run
   beside item 1 (it touches the send side, not process).
4. Closing (brief step 7): one run hypothesis gathering TickFits, ReportFits, DrawFits,
   EpochFits, Dh.HeldFits, Dh.AnswerFits, cookieFits, userFits, forwardsFit, ServiceFits,
   ReceiveFits, AuthFits, RemoteFits (new, round 26), with the 64-bit horizon, the default
   configuration and witness runs meeting it; the `ProducedNames` run invariant for
   `MaterialsFit` (21:07 SSH-H2, not gathered); `rust_reachable_rel` by induction over the plain
   run (CROSS-H1). Then the adapter (E2E-4, owner decision 9: after the engine), which also
   unblocks the paired russh benchmark.
5. Open finding items: E2E-4, W-4, the rest of SSH-H1 (14:41: `read_most` from the Rust
   transition, the two-read witness), the paired russh benchmark (needs the adapter).
6. Waits on the owner: RFC 4254 erratum 3878 (SSH-D1 credit part) only.
7. For the specs/endtoend lane: nothing new this round (no spec change).
8. After the top theorem: the workspace lints (CONTRIBUTING.md exemption ends), main's
   Queue/Deque/Table for the engine's rings and slab (CROSS-H2), SSH-H3's one-pass count with
   its benchmark, and folding `answerOpen_refines` onto `open_to_channel`.
9. Gate (first thing next round): both round 26 runs failed in Lake startup; see "Checks (round 26)".

## Decisions and spec gaps
- Spec limits for a channel's requestsOut and forwards: none, trusted growth (brief: leave).
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Trusted table limits: bounded by 2^20 in `Config.Valid` (`TableBounds`).
- `sending_channel`'s doc comment in step.rs says "confirmed" but the code does not check it,
  and the spec's endOutput does not require it; the doc is wrong, the code matches the spec.

## Named hypotheses left (owner decision 1 machine limits, all on the spec state)
TickFits (clock), ReportFits (asked only for a taken report of the current epoch), DrawFits
(one random draw per exchange or X11 request; only where the Rust draws), cookieFits (X11
only), userFits and forwardsFit (answerGlobal), Dh.HeldFits and EpochFits
(flushTransport), Dh.AnswerFits (receive_dh_spec), `ServiceFits` (flushService:
FailureFits, RemoteFits, RequestsOutFits, each only for the head of ready that uses it), and
`ReceiveFits` (receive: draw, answer, epoch, and since round 24 `display`, the filtered text
of a taken always-display DEBUG; each only where the Rust uses it). For process (rounds 23
and 24): `AuthFits` (Authenticate.lean): `PlansFit` of the requested user and service, `grow`
(one more completed method fits), `MaterialsFit` (to be discharged by a `ProducedNames` invariant in the run induction, 21:07 SSH-H2), the change
prompt, the normalized user when the service is available, and the normalized passwords of a
password request. Round 26: `RemoteFits` for a global reply, asked only under `ReplyGrows`
(GlobalReply.lean; carried in `ConnectionRoom.remote`). The closing step gathers them into one
run hypothesis. The remaining
guarded `Laws` field (fakeX11Cookie) is discharged where a step proof calls it.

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
- Round 21 lessons: Aeneas' translated `match` and a hand-written copy of it are different
  matchers, so `rw` with an equation about the copy never fires; `cases` the scrutinee and
  `simp` instead. `Result` binds do not reduce by `rfl`; use `simp`. Name a local proof
  `tk`, not `taken` (it shadows the `taken` lemma). A multi-line value inside `{ a with f :=
  ... }` does not parse; put the update in a one-line `def` (`waitOut`, `markSent`,
  `afterSplit`). `Slice.len_val` gives the abbrev `sl.length`, which `rw` does not match
  against `sl.val.length`; state the fact as `sl.val.length` and use `exact`. A usize below
  2^64: `u.hBounds` with `UScalarTy.Usize_numBits_eq` and `System.Platform.numBits_eq`.
