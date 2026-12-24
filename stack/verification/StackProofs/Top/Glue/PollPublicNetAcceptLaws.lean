import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace
import StackProofs.Acceptance.PublicProfile

/-! # Laws of the generated `accept`

`SocketSet::accept` and its fresh row `listen_fresh` (stack/src/sockets/listener.rs), each law
proved from the generated code through the arms in `PollPublicNetAcceptCases.lean`:

- an `accept` run, the interface and device unchanged, is a six-fit sequence and a mixed
  lifecycle sequence (its calls are `listen`, or `add_tcp`, `set_options`, `listen` and
  `remove_tcp`);
- one equation per native arm, with the native check that picks it;
- what a fresh row leaves: the settings of the listener, and on a handover a row distinct from the
  one handed over, which stays live. -/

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
    {fresh : Option sockets.TcpHandle} {ss' : Socks}
    (arm : ListenFreshRun tcp udp st.sockets endpoint options fresh ss') :
    PublicTcpSixFitSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases arm with
  | full add => exact .cons (s₂ := st.withSockets _) (.add_tcp (.Err ()) add rfl rfl) (.nil _)
  | @listening h ss1 ts ts1 taken add set listen =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options taken ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Ok ()) ts1 listen rfl rfl rfl) (.nil _)
  | @listenRefused h ss1 _ ts ts1 taken e removed add set listen remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options taken ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Err e) ts1 listen rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)

/-- A run of `listen_fresh`, the interface and device unchanged, is a mixed lifecycle sequence. -/
theorem ListenFreshRun.toMixedLifecycleSequence {deviceMtu : U32} {st : State}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {fresh : Option sockets.TcpHandle} {ss' : Socks}
    (arm : ListenFreshRun tcp udp st.sockets endpoint options fresh ss') :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases arm with
  | full add => exact .cons (s₂ := st.withSockets _) (.add_tcp (.Err ()) add rfl rfl) (.nil _)
  | @listening h ss1 ts ts1 taken add set listen =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options taken ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Ok ()) ts1 listen rfl rfl rfl) (.nil _)
  | @listenRefused h ss1 _ ts ts1 taken e removed add set listen remove =>
    exact .cons (s₂ := st.withSockets ss1) (.add_tcp (.Ok h) add rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts })
        (.set_options h options taken ts set rfl rfl rfl) <|
      .cons (s₂ := st.withSockets { ss1 with tcp := ts1 })
        (.listen h endpoint (.Err e) ts1 listen rfl rfl rfl) <|
      .cons (s₂ := st.withSockets _) (.remove_tcp h removed remove rfl rfl) (.nil _)

/-- An `accept` run, the interface and device unchanged, is a six-fit sequence. -/
theorem accept_tcpSixFit {deviceMtu : U32} {st : State} {l l' : Listening} {r : AcceptAnswer}
    {ss' : Socks} (ran : sockets.listener.SocketSet.accept tcp udp st.sockets l = ok (r, ss', l')) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases accept_run ran with
  | unarmed _ arm => exact arm.toTcpSixFitSequence
  | port | hopLimit => exact .nil _
  | handover _ _ _ _ arm => exact arm.toTcpSixFitSequence
  | stale => exact .nil _
  | pending => exact .nil _
  | @relisten _ _ ts _ _ _ _ listen _ =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Ok ()) _ listen rfl rfl rfl) (.nil _)
  | @relistenRefused _ _ ts _ _ _ _ _ _ listen _ _ =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Err _) _ listen rfl rfl rfl) (.nil _)

/-- An `accept` run, the interface and device unchanged, is a mixed lifecycle sequence. -/
theorem accept_mixedLifecycle {deviceMtu : U32} {st : State} {l l' : Listening} {r : AcceptAnswer}
    {ss' : Socks} (ran : sockets.listener.SocketSet.accept tcp udp st.sockets l = ok (r, ss', l')) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu st (st.withSockets ss') := by
  cases accept_run ran with
  | unarmed _ arm => exact arm.toMixedLifecycleSequence
  | port | hopLimit => exact .nil _
  | handover _ _ _ _ arm => exact arm.toMixedLifecycleSequence
  | stale => exact .nil _
  | pending => exact .nil _
  | @relisten _ _ ts _ _ _ _ listen _ =>
    exact .cons (s₂ := st.withSockets { st.sockets with tcp := ts })
      (.listen _ _ (.Ok ()) _ listen rfl rfl rfl) (.nil _)
  | @relistenRefused _ _ ts _ _ _ _ _ _ listen _ _ =>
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
    (state : st.state = .Listen ∨ st.state = .SynReceived) (usable : ListenerUsable l) :
    sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, ss, l) :=
  (AcceptRun.pending row status state usable).run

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
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h l.«local» = ok (res, ts))
    (usable : ListenerUsable l) :
    (res = .Ok () →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, { ss with tcp := ts }, l)) ∧
    (∀ le refusal, res = .Err le → sockets.listener.listen_refusal le = ok refusal →
      sockets.listener.SocketSet.accept tcp udp ss l = ok (.Err refusal, { ss with tcp := ts }, l)) := by
  have nothing := nothing_of_peek (udp := udp) peek refused
  refine ⟨fun ok => ?_, fun le refusal err mapped => ?_⟩
  · subst ok; exact (AcceptRun.relisten row status closed nothing listen usable).run
  · subst err; exact (AcceptRun.relistenRefused row status closed nothing listen mapped usable).run

/-- Any other state, or a CLOSED row with something to hand over (native checks:
`status(h).state`, and on `Closed` `nothing_to_hand_over`: `peek h 1` gives octets or a refusal
other than `InvalidState`, `Refused`, `TimedOut`): the row is handed over and the listener goes on
on `listen_fresh`'s row, or on none. -/
theorem accept_handoff {ss ss' : Socks} {l : Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} {fresh : Option sockets.TcpHandle}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      (∃ s, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Ok s)) ∨
      ∃ e, sockets.tcp_data.TcpSockets.peek tcp ss.tcp h 1#usize = ok (.Err e) ∧
        e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (fresh, ss'))
    (usable : ListenerUsable l) :
    sockets.listener.SocketSet.accept tcp udp ss l =
      ok (.Ok (some h), ss', { l with row := fresh }) :=
  (AcceptRun.handover row status state (fun c => something_of_peek (closed c))
    (listen_fresh_run run) usable).run

/-- A listener with no row takes `listen_fresh`'s row, or none (native check: `listener.row`). -/
theorem accept_unarmed {ss ss' : Socks} {l : Listening} {fresh : Option sockets.TcpHandle} (row : l.row = none)
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss l.«local» l.options = ok (fresh, ss'))
    (usable : ListenerUsable l) :
    sockets.listener.SocketSet.accept tcp udp ss l = ok (.Ok none, ss', { l with row := fresh }) :=
  (AcceptRun.unarmed row (listen_fresh_run run) usable).run

/-- A stale row is refused with `InvalidHandle` (native check: `status(h)` refused). -/
theorem accept_bad_handle {ss : Socks} {l : Listening} {h : sockets.TcpHandle}
    (row : l.row = some h) (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Err ()))
    (usable : ListenerUsable l) :
    sockets.listener.SocketSet.accept tcp udp ss l = ok (.Err .InvalidHandle, ss, l) :=
  (AcceptRun.stale row status usable).run

/-! ## The arms of `listen_fresh` -/

/-- A free row, its settings and `listen` taken: the row listens. -/
theorem listen_fresh_rearmed {ss ss1 : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {h : sockets.TcpHandle} {ts ts1 : TcpSocks}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts1)) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options =
      ok (some h, { ss1 with tcp := ts1 }) :=
  (ListenFreshRun.listening add set listen).run

/-- No free row: no row (native check: `add_tcp` answers `Full`). -/
theorem listen_fresh_full {ss ss' : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (none, ss') :=
  (ListenFreshRun.full add).run

/-- A listener whose settings and address the calls on a row took is one `accept` looks for a row for. -/
theorem ListenerUsable.of_taken {ts ts1 ts2 ts3 : TcpSocks} {h : sockets.TcpHandle} {l : Listening}
    (set : sockets.tcp.TcpSockets.set_options tcp ts h l.options = ok (.Ok (), ts1))
    (listen : sockets.tcp_calls.TcpSockets.listen tcp ts2 h l.«local» = ok (.Ok (), ts3)) : ListenerUsable l := by
  refine ⟨fun zero => ?_, fun zero => ?_⟩
  · unfold sockets.tcp_calls.TcpSockets.listen at listen
    obtain ⟨row, _, listen⟩ := Library.bind_ok_inv listen
    cases row with
    | Ok _ => simp only [zero, ↓reduceIte] at listen; cases (Library.ok_pair_inj listen).1
    | Err _ => cases (Library.ok_pair_inj listen).1
  · unfold sockets.tcp.TcpSockets.set_options at set
    obtain ⟨row, _, set⟩ := Library.bind_ok_inv set
    cases row with
    | Ok _ =>
      obtain ⟨_, look, set⟩ := Library.bind_ok_inv set
      obtain rfl := Library.ok_inj ((hop_limit_look l.options.hop_limit).symm.trans look)
      simp only [Std.uncurry_apply_pair, decide_eq_true zero, ↓reduceIte] at set
      cases (Library.ok_pair_inj set).1
    | Err _ => cases (Library.ok_pair_inj set).1

/-! ## What a fresh row leaves -/

/-- A fresh row takes the settings of the listener. -/
theorem ListenerUsable.set_on_fresh {l : Listening} (usable : ListenerUsable l)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss1 : Socks} {h : sockets.TcpHandle} {ts : TcpSocks}
    {answer : core.result.Result Unit sockets.tcp.OptionsError}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h l.options = ok (answer, ts)) : answer = .Ok () := by
  obtain ⟨_, _, _, _, taken⟩ := StackEffect.add_tcp_taken entriesLaw add
  have found := tcpSockets_row_of_ok_iff.mpr ⟨_, _, taken.left, rfl, taken.now, rfl⟩
  cases answer with
  | Ok _ => rfl
  | Err _ =>
    rcases tcpSockets_set_options_err_spec set with ⟨_, gone⟩ | ⟨_, zero⟩
    · cases Library.ok_inj (gone.symm.trans found)
    · exact (usable.2 zero).elim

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
    | full | listenRefused => cases fresh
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
#print axioms accept_handoff_fresh_distinct_and_live

end StackGlue.Poll
