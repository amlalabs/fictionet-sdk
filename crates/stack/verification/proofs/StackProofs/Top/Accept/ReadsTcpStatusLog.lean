import StackProofs.Top.Accept.ReadsTcpStatusRow
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.RowStatus
import TcpLayer.Top.Calls.RowStatusClosed

/-! # The status of a TCP socket: what the log of its connection says

Fields of `TcpStatusOf` for a socket that names a connection, each in the text of the field: `maySend`,
`canSend`, `state` and `queued`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Classical

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records} {handle : sockets.TcpHandle} {nm : TcpName}
  {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn p.B p.G} {status : sockets.tcp.TcpStatus}

/-- "turns true when the handshake is done"; and not after CLOSE. -/
theorem tcpStatus_maySend (stands : StandsWith codeOffsets s n before m g r)
    (hasNm : g.nm handle = some nm)
    (seen : TcpSeen p before g handle nm entry row status) :
    status.may_send = true ↔ (status.state = .Established ∨ status.state = .CloseWait) ∧
      ∀ nm, g.nm handle = some nm → ConnectionNow codeOffsets s r nm fun _ log => userEnded log = false := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have states : (status.state = .Established ∨ status.state = .CloseWait) ↔
      (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) := by
    rw [seen.said.state]; cases row.incarnation.state <;> simp [tcpSocketState]
  rw [seen.said.may_send, states]
  unfold TcpMaySend
  refine and_congr_right fun is => ?_
  have open_ : row.incarnation.state ≠ .Closed := by rcases is with is | is <;> rw [is] <;> simp
  constructor
  · intro fin nm' hasNm'
    obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
    exact connectionNow_of_log (TcpTop.open_connectionLog rel seen.at_.rowAt seen.generation open_
      fun _ _ _ _ _ _ _ _ closed _ noEnd => TcpTop.userEnded_false_of_open fin closed (noEnd seen.at_.owned))
  · intro all
    obtain ⟨cs, c, log, -, reads, now, -, going⟩ := all nm hasNm
    rw [tcpHost_code, codeOffsets_cookie] at reads
    obtain ⟨-, -, every⟩ := TcpTop.open_row_core rel seen.at_.rowAt seen.generation open_
    obtain ⟨c', log', now', -, -, -, closed, -⟩ := every cs reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    by_contra fin
    have over : userEnded log = true := TcpTop.userEnded_true_of_close (closed.mp fin)
    rw [going] at over
    cases over

/-- "It may queue octets and the send buffer has room." -/
theorem tcpStatus_canSend (stands : StandsWith codeOffsets s n before m g r) (hasNm : g.nm handle = some nm)
    (seen : TcpSeen p before g handle nm entry row status) :
    status.can_send = true ↔ status.may_send = true ∧ ¬ BufferFull codeOffsets s r g handle := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have memory : (s.tcp.after r.tcpLog).places (TcpLayerTopInv.slotRecordId nm.row row) = connectionMemory s r nm := by
    rw [TcpLayerTopInv.slotRecordId, seen.generation]
    rfl
  rw [seen.said.can_send, seen.said.may_send, (TcpTop.row_wf_of_rel rel seen.at_.rowAt).2.2, memory, ← not_le]
  refine and_congr_right fun ⟨is, fin⟩ => not_congr ⟨fun full => ⟨nm, hasNm, ?_⟩, ?_⟩
  all_goals
    have open_ : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen := by
      rcases is with is | is <;> rw [is] <;> simp
  · refine connectionNow_of_log (TcpTop.open_connectionLog rel seen.at_.rowAt seen.generation open_.1
      fun _ _ _ _ _ _ _ _ _ queued _ => ?_)
    have octets := (queued fin open_.2).1
    omega
  · rintro ⟨nm', hasNm', cs, c, log, -, reads, now, -, full⟩
    obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
    rw [tcpHost_code, codeOffsets_cookie] at reads
    obtain ⟨-, -, every⟩ := TcpTop.open_row_core rel seen.at_.rowAt seen.generation open_.1
    obtain ⟨c', log', now', -, -, -, -, queued, -⟩ := every cs reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    have octets := (queued fin open_.2).1
    omega

private theorem pastListen_eq (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) :
    pastListen log = TcpTop.pastListenLog log := by
  unfold pastListen TcpTop.pastListenLog
  congr 2
  funext e
  cases e with
  | user _ call => cases call <;> rfl
  | _ => rfl

/-- The state of the row is the state RFC 9293 3.3.2 gives its connection. -/
theorem tcpStatus_state_is (stands : StandsWith codeOffsets s n before m g r)
    (seen : TcpSeen p before g handle nm entry row status) :
    ConnectionNow codeOffsets s r nm fun c log => status.state = stateOf c.agreed log := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rw [seen.said.state]
  by_cases closed : row.incarnation.state = .Closed
  · obtain ⟨cs, c, log, inNames, reads, now, first, over⟩ := connectionNow_of_log (s := s) (r := r)
      (TcpTop.closed_connectionLog rel seen.at_.rowAt seen.generation seen.numbered closed)
    refine ⟨cs, c, log, inNames, reads, now, first, ?_⟩
    simp only [closed, tcpSocketState, stateOf, over, ite_true]
  · refine connectionNow_of_log (TcpTop.open_connectionLog rel seen.at_.rowAt seen.generation closed
      fun _ c log reads now going state _ _ _ _ => ?_)
    unfold TcpTop.StateReads at state
    unfold stateOf
    simp only [going, Bool.false_eq_true, ite_false]
    cases is : row.incarnation.state <;> rw [is] at state <;> dsimp only at state
    case Listen =>
      have here := (TcpTop.open_row_state rel stands.table.listens seen.at_.rowAt seen.generation closed reads now).2
      rw [is] at here
      have before_ : pastListen log = false := by
        rw [pastListen_eq, TcpTop.pastListenLog, here.2.1, here.2.2]
        rfl
      simp [state.1, before_, tcpSocketState]
    case SynSent =>
      split at state
      · simp [state, tcpSocketState]
      · have asked : pastListen log = true := by
          rw [pastListen_eq, TcpTop.pastListenLog, TcpTop.asked_of_active state.2.2, Bool.or_true]
        simp [state.1, asked, tcpSocketState]
    case SynReceived => simp [state, tcpSocketState]
    all_goals
      simp only [state.1, tcpSocketState]
      unfold timeWait TcpProtoSpec.closing finWait2 lastAck
      simp_all

/-- "A socket that never opened a connection is CLOSED", and one that did has the state of its connection. -/
theorem tcpStatus_state (stands : StandsWith codeOffsets s n before m g r) (hasNm : g.nm handle = some nm)
    (seen : TcpSeen p before g handle nm entry row status) :
    TcpStateNow codeOffsets s r g handle status.state := by
  rw [TcpStateNow, hasNm]
  obtain ⟨cs, c, log, inNames, reads, now, first, is⟩ := tcpStatus_state_is stands seen
  exact ⟨cs, c, log, inNames, reads, now, first, .inl is⟩

/-- "Octets in the send buffer, sent and not acknowledged or not yet sent." -/
theorem tcpStatus_queued (stands : StandsWith codeOffsets s n before m g r) (hasNm : g.nm handle = some nm)
    (seen : TcpSeen p before g handle nm entry row status) :
    if status.state = .Closed then status.send_queue = 0#usize
    else ∀ nm, g.nm handle = some nm → ConnectionNow codeOffsets s r nm fun c log =>
      status.send_queue.val + ackedStreamOffset c.agreed (proj (entries log)) =
        written (entries log) + (if ourFinAcked c.agreed (proj (entries log)) then 1 else 0) := by
  split
  · next closed => exact seen.said.send_queue_closed ((tcpStatus_closed_iff seen.said).mp closed)
  · next going =>
    have open_ : row.incarnation.state ≠ .Closed := fun is => going ((tcpStatus_closed_iff seen.said).mpr is)
    intro nm' hasNm'
    obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
    rw [seen.said.send_queue open_]
    have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    refine connectionNow_of_log (TcpTop.open_connectionLog rel seen.at_.rowAt seen.generation open_
      fun cs c log reads now _ _ _ _ _ _ => ?_)
    obtain ⟨-, -, all⟩ := TcpTop.open_row_reads rel stands.table.listens seen.at_.rowAt seen.generation open_
    obtain ⟨c', log', now', said⟩ := all cs reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    exact said.queued

#print axioms tcpStatus_maySend
#print axioms tcpStatus_canSend
#print axioms tcpStatus_state
#print axioms tcpStatus_queued

end StackAccept
