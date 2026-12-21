import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace
import StackProofs.Top.Glue.PollNetTraceProfile

/-! # Laws of the generated `accept`

`SocketSet::accept` and its fresh row `listen_fresh` (stack/src/sockets/listener.rs), each law
proved from the generated code through the arms in `PollPublicNetAcceptCases.lean`:

- an `accept` run, the interface and device unchanged, is a six-fit sequence and a mixed
  lifecycle sequence (its calls are `listen`, or `add_tcp`, `set_options`, `listen` and
  `remove_tcp`);
- one equation per native arm, with the native check that picks it;
- what a fresh row leaves: no change when no row is free, the row removed again after a
  refusal, and on a handover a fresh row distinct from the one handed over, which stays live. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section AcceptLaws

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Listening" => sockets.listener.Listening
local notation "AcceptAnswer" =>
  core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError

/-! ## Sequences -/

/-- A run of `listen_fresh`, the interface and device unchanged, is a six-fit sequence. -/
theorem ListenFreshRun.toTcpSixFitSequence {deviceMtu : U32} {st : State}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : AcceptAnswer} {ss' : Socks}
    (arm : ListenFreshRun tcp udp st.sockets endpoint options result ss') :
    PublicTcpSixFitSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases arm with
  | full add => exact .cons (s₂ := st.withSockets _) (.add_tcp (.Err ()) add rfl rfl) (.nil _)
  | @listening h ss1 ts ts1 add set listen =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Ok ()) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Ok ()) ts1 listen rfl rfl rfl) (.nil _)
  | @listenRefused h ss1 _ ts ts1 e _ removed add set listen _ remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Ok ()) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Err e) ts1 listen rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)
  | @optionsRefused h ss1 _ ts e _ removed add set _ remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Err e) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)

/-- A run of `listen_fresh`, the interface and device unchanged, is a mixed lifecycle sequence. -/
theorem ListenFreshRun.toMixedLifecycleSequence {deviceMtu : U32} {st : State}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : AcceptAnswer} {ss' : Socks}
    (arm : ListenFreshRun tcp udp st.sockets endpoint options result ss') :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases arm with
  | full add => exact .cons (s₂ := st.withSockets _) (.add_tcp (.Err ()) add rfl rfl) (.nil _)
  | @listening h ss1 ts ts1 add set listen =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Ok ()) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Ok ()) ts1 listen rfl rfl rfl) (.nil _)
  | @listenRefused h ss1 _ ts ts1 e _ removed add set listen _ remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Ok ()) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Err e) ts1 listen rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)
  | @optionsRefused h ss1 _ ts e _ removed add set _ remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options (.Err e) ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)

/-- An `accept` run, the interface and device unchanged, is a six-fit sequence. -/
theorem accept_tcpSixFit {deviceMtu : U32} {st : State} {l l' : Listening} {r : AcceptAnswer}
    {ss' : Socks} (ran : sockets.listener.SocketSet.accept tcp udp st.sockets l = ok (r, ss', l')) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases accept_run ran with
  | unarmed _ arm => exact arm.toTcpSixFitSequence
  | unarmedRefused _ arm => exact arm.toTcpSixFitSequence
  | handover _ _ _ _ arm => exact arm.toTcpSixFitSequence
  | stale => exact .nil _
  | pending => exact .nil _
  | @relisten _ _ ts _ _ _ _ listen =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Ok ()) _ listen rfl rfl rfl) (.nil _)
  | @relistenRefused _ _ ts _ _ _ _ _ _ listen _ =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Err _) _ listen rfl rfl rfl) (.nil _)

/-- An `accept` run, the interface and device unchanged, is a mixed lifecycle sequence. -/
theorem accept_mixedLifecycle {deviceMtu : U32} {st : State} {l l' : Listening} {r : AcceptAnswer}
    {ss' : Socks} (ran : sockets.listener.SocketSet.accept tcp udp st.sockets l = ok (r, ss', l')) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases accept_run ran with
  | unarmed _ arm => exact arm.toMixedLifecycleSequence
  | unarmedRefused _ arm => exact arm.toMixedLifecycleSequence
  | handover _ _ _ _ arm => exact arm.toMixedLifecycleSequence
  | stale => exact .nil _
  | pending => exact .nil _
  | @relisten _ _ ts _ _ _ _ listen =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Ok ()) _ listen rfl rfl rfl) (.nil _)
  | @relistenRefused _ _ ts _ _ _ _ _ _ listen _ =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Err _) _ listen rfl rfl rfl) (.nil _)

/-! ## The arms of `accept` -/

/-- `nothing_to_hand_over` holds when `peek h 1` is refused with `InvalidState`, `Refused` or
`TimedOut`. -/
private theorem nothing_of_peek {ss : Socks} {h : sockets.TcpHandle} {e : sockets.tcp.RecvError}
    (peek : sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e))
    (refused : e = .InvalidState ∨ e = .Refused ∨ e = .TimedOut) :
    sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true := by
  unfold sockets.listener.SocketSet.nothing_to_hand_over
  rcases refused with rfl | rfl | rfl <;> simp only [peek, Std.bind_ok]

/-- `nothing_to_hand_over` fails when `peek h 1` gives octets or another refusal. -/
private theorem something_of_peek {ss : Socks} {h : sockets.TcpHandle}
    (peek : (∃ s, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Ok s)) ∨
      ∃ e, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e) ∧
        e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut) :
    sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false := by
  unfold sockets.listener.SocketSet.nothing_to_hand_over
  rcases peek with ⟨s, p⟩ | ⟨e, p, a, b, c⟩
  · simp only [p, Std.bind_ok]
  · cases e <;> simp_all [Std.bind_ok]

/-- A row in LISTEN or SYN-RECEIVED gives nothing (native check: `status(h).state`). -/
theorem accept_pending {ss : Socks} {l : Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : l.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state = .Listen ∨ st.state = .SynReceived) :
    sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, ss, l) :=
  (AcceptRun.pending row status state).run

/-- A CLOSED row with nothing to hand over listens again (native checks: `status(h).state` is
`Closed`, and `nothing_to_hand_over`: `peek h 1` refused with `InvalidState`, `Refused` or
`TimedOut`); `listen`'s answer is `accept`'s, its refusal through `listen_refusal`. -/
theorem accept_relisten {ss : Socks} {l : Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} {e : sockets.tcp.RecvError}
    {res : core.result.Result Unit sockets.tcp.ListenError} {ts : TcpSocks}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (closed : st.state = .Closed)
    (peek : sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e))
    (refused : e = .InvalidState ∨ e = .Refused ∨ e = .TimedOut)
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h l.«local» = ok (res, ts)) :
    (res = .Ok () →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, { ss with tcp := ts }, l)) ∧
    (∀ le refusal, res = .Err le → sockets.listener.listen_refusal le = ok refusal →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Err refusal, { ss with tcp := ts }, l)) := by
  have nothing := nothing_of_peek (udp := udp) peek refused
  refine ⟨fun ok => ?_, fun le refusal err mapped => ?_⟩
  · subst ok; exact (AcceptRun.relisten row status closed nothing listen).run
  · subst err; exact (AcceptRun.relistenRefused row status closed nothing listen mapped).run

/-- Any other state, or a CLOSED row with something to hand over (native checks:
`status(h).state`, and on `Closed` `nothing_to_hand_over`: `peek h 1` gives octets or a refusal
other than `InvalidState`, `Refused`, `TimedOut`): the row is handed over and the listener goes on
on `listen_fresh`'s row, or on none when it gave none or refused. -/
theorem accept_handoff {ss ss' : Socks} {l : Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} {fresh : AcceptAnswer}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      (∃ s, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Ok s)) ∨
      ∃ e, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e) ∧
        e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (fresh, ss')) :
    sockets.listener.SocketSet.accept tcp udp ss l =
      ok (.Ok (some h), ss', { l with row := freshRow fresh }) :=
  (AcceptRun.handover row status state (fun c => something_of_peek (closed c))
    (listen_fresh_run run)).run

/-- A listener with no row takes `listen_fresh`'s row, or none (native check:
`listener.row`); a refusal of `listen_fresh` is `accept`'s, the listener unchanged. -/
theorem accept_unarmed {ss ss' : Socks} {l : Listening} (row : l.row = none) :
    (∀ o, sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (.Ok o, ss') →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, ss', { l with row := o })) ∧
    (∀ e, sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (.Err e, ss') →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Err e, ss', l)) :=
  ⟨fun _ run => (AcceptRun.unarmed row (listen_fresh_run run)).run,
   fun _ run => (AcceptRun.unarmedRefused row (listen_fresh_run run)).run⟩

/-- A stale row is refused with `InvalidHandle` (native check: `status(h)` refused). -/
theorem accept_bad_handle {ss : Socks} {l : Listening} {h : sockets.TcpHandle}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Err ())) :
    sockets.listener.SocketSet.accept tcp udp ss l = ok (.Err .InvalidHandle, ss, l) :=
  (AcceptRun.stale row status).run

/-! ## The arms of `listen_fresh` -/

/-- A free row, its settings and `listen` taken: the row listens. -/
theorem listen_fresh_rearmed {ss ss1 : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {h : sockets.TcpHandle} {ts ts1 : TcpSocks}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts1)) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options =
      ok (.Ok (some h), { ss1 with tcp := ts1 }) :=
  (ListenFreshRun.listening add set listen).run

/-- No free row: no row (native check: `add_tcp` answers `Full`). -/
theorem listen_fresh_full {ss ss' : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (.Ok none, ss') :=
  (ListenFreshRun.full add).run

/-- A refused setting (native check: `set_options` refused) or a refused `listen` (native
check: `listen` refused): the refusal, the row removed again. -/
theorem listen_fresh_refused {ss ss1 ss' : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {h : sockets.TcpHandle}
    {removed : core.result.Result Unit sockets.InvalidHandle}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1)) :
    (∀ (ts : TcpSocks) (e : sockets.tcp.OptionsError) (refusal : sockets.listener.AcceptError),
      sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Err e, ts) →
      sockets.listener.options_refusal e = ok refusal →
      sockets.SocketSet.remove_tcp tcp udp { ss1 with tcp := ts } h = ok (removed, ss') →
      sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (.Err refusal, ss')) ∧
    (∀ (ts ts1 : TcpSocks) (e : sockets.tcp.ListenError) (refusal : sockets.listener.AcceptError),
      sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts) →
      sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Err e, ts1) →
      sockets.listener.listen_refusal e = ok refusal →
      sockets.SocketSet.remove_tcp tcp udp { ss1 with tcp := ts1 } h = ok (removed, ss') →
      sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (.Err refusal, ss')) :=
  ⟨fun _ _ _ set mapped remove => (ListenFreshRun.optionsRefused add set mapped remove).run,
   fun _ _ _ _ set listen mapped remove =>
    (ListenFreshRun.listenRefused add set listen mapped remove).run⟩

/-! ## What a fresh row leaves -/

/-- No free row leaves the socket set as it was (needs `rows ≤ U32.max` and `SliceMutId`). -/
theorem listen_fresh_full_eq
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (hMutId : SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {ss ss' : Socks} {es : Slice sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (.Ok none, ss')) :
    ss' = ss := by
  cases listen_fresh_run run with
  | full add => exact (socketSet_add_tcp_full_spec entriesLaw hRef hRowsLe add).2.2.2.2.2.2.2.2 hMutId

/-- A refused fresh row is removed again: `remove_tcp` answers `Ok`, the UDP table, the TCP
set and count are as before, the fresh handle is stale, and every other row reads as before. -/
theorem listen_fresh_refused_bookkeeping
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {ss ss' : Socks} {es : Slice sockets.TcpEntry} {refusal : sockets.listener.AcceptError}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (.Err refusal, ss')) :
    ∃ (hTmp : sockets.TcpHandle) (ss1 ssMid : Socks),
    sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok hTmp, ss1) ∧
    sockets.SocketSet.remove_tcp tcp udp ssMid hTmp = ok (.Ok (), ss') ∧
    ss'.udp = ss.udp ∧
    ss'.tcp.set = ss.tcp.set ∧
    ss'.tcp.count = ss.tcp.count ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp hTmp = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ss'.tcp hTmp = ok (.Err ()) ∧
    ∀ hOther res, hOther.row ≠ hTmp.row →
      sockets.tcp.TcpSockets.row_of tcp ss.tcp hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp ss'.tcp hOther = ok res := by
  cases listen_fresh_run run with
  | @listenRefused hTmp ss1 _ ts ts1 _ _ _ add set listen _ remove =>
    have ⟨hS1, hC1, hM1⟩ := tcpSockets_set_options_metaEq entriesLaw set
    have ⟨hS2, hC2, hM2⟩ := tcpSockets_listen_metaEq entriesLaw listen
    obtain ⟨rfl, rest⟩ := socketSet_rollback_fresh_add_spec entriesLaw hRef hRowsLe add
      (ssMid := { ss1 with tcp := ts1 }) rfl (hS2.trans hS1) (hC2.trans hC1) (hM1.trans hM2) remove
    exact ⟨hTmp, ss1, _, add, remove, rest⟩
  | @optionsRefused hTmp ss1 _ ts _ _ _ add set _ remove =>
    obtain rfl := tcpSockets_set_options_err_eq set
    obtain ⟨rfl, rest⟩ := socketSet_rollback_fresh_add_spec entriesLaw hRef hRowsLe add
      (ssMid := { ss1 with tcp := ss1.tcp }) rfl rfl rfl (.refl tcp _) remove
    exact ⟨hTmp, ss1, _, add, remove, rest⟩

/-- On a handover onto a fresh row, the fresh row is not the one handed over, and the one
handed over stays live. -/
theorem accept_handoff_fresh_distinct_and_live
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {l l' : Listening} {ss ss' : Socks} {h hFresh : sockets.TcpHandle}
    {es : Slice sockets.TcpEntry} {eLive : sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hNotFree : es[UScalar.cast .Usize h.row]? = some eLive ∧ eLive.state ≠ .Free)
    (run : sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok (some h), ss', l'))
    (fresh : l'.row = some hFresh) :
    hFresh.row ≠ h.row ∧ hFresh ≠ h ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp h = ok (.Ok (UScalar.cast .Usize h.row)) := by
  cases accept_run run with
  | handover _ hStatus _ _ arm =>
    obtain ⟨liveSlot, hLiveRow, _⟩ := tcpSockets_status_ok_spec hStatus
    obtain ⟨_, _, _, hSlotEq, _, _⟩ := tcpSockets_row_of_ok_iff.mp hLiveRow
    cases arm with
    | full => cases fresh
    | listenRefused => cases fresh
    | optionsRefused => cases fresh
    | listening add set listen =>
      cases fresh
      have ⟨hNeRow, hNeH, hLive1⟩ :=
        socketSet_add_tcp_fresh_distinct_from_live entriesLaw hRef hRowsLe hLiveRow
          (hSlotEq ▸ hNotFree.1) hNotFree.2 add
      have ⟨_, _, hM1⟩ := tcpSockets_set_options_metaEq entriesLaw set
      have ⟨_, _, hM2⟩ := tcpSockets_listen_metaEq entriesLaw listen
      have hLive3 := tcpSockets_row_of_of_entriesMetaEq hM2 (tcpSockets_row_of_of_entriesMetaEq hM1 hLive1)
      exact ⟨hNeRow, hNeH, hSlotEq ▸ hLive3⟩

end AcceptLaws

#print axioms ListenFreshRun.toTcpSixFitSequence
#print axioms ListenFreshRun.toMixedLifecycleSequence
#print axioms accept_tcpSixFit
#print axioms accept_mixedLifecycle
#print axioms accept_pending
#print axioms accept_relisten
#print axioms accept_handoff
#print axioms accept_unarmed
#print axioms accept_bad_handle
#print axioms listen_fresh_rearmed
#print axioms listen_fresh_full
#print axioms listen_fresh_refused
#print axioms listen_fresh_full_eq
#print axioms listen_fresh_refused_bookkeeping
#print axioms accept_handoff_fresh_distinct_and_live

end StackGlue.Poll
