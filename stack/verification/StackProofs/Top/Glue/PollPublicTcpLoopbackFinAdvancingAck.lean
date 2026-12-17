import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.InRange
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt

/-! # The actual first close ACK and the native sent-FIN ACK step -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv TcpLayerTopCloseArriveAckSyncSpec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The raw native data used to take the exact ACK emitted by the second
close poll, with the window it advertised. -/
theorem LoopbackTcpSecondClosePoll.wireFields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (poll : LoopbackTcpSecondClosePoll ifc ss pkt receiver client extra window)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (bytes : Slice U8) (fromFrame : bytes.val = poll.frame.val.drop 20) :
    Nonempty (LoopbackFinalAckWireFields bytes receiver.incarnation.ends.remote_port
      receiver.incarnation.ends.local_port poll.sequence poll.acknowledgment window) := by
  have length : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [fromFrame, List.length_drop, show poll.frame.val.length = 40 from poll.packetLength]
  have encoded := loopback_take_from_frame poll.frame poll.datagram _ poll.ipv4 poll.ihl poll.payload bytes fromFrame
  rw [network] at encoded
  exact loopback_ack_wire_fields_window receiver.incarnation.ends.remote_port receiver.incarnation.ends.local_port
    poll.sequence poll.acknowledgment window bytes length encoded

/-- Native preconditions for accepting the exact ACK of the sole outstanding
FIN. The flight condition covers the actual configured packet records. -/
structure LoopbackFinAdvancingAckReady (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .LastAck
  fin : row.incarnation.send.fin = .Sent row.incarnation.send.una
  unitFlight : row.incarnation.send.max.val = row.incarnation.send.una.val + 1
  sendNext : row.incarnation.send.next = row.incarnation.send.max
  coldMask : ColdMaskSound row
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : PlanningFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  issSpace : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  pastIss : row.incarnation.send.iss.val < row.incarnation.send.una.val
  maxBound : row.incarnation.send.max.val ≤ seq.LIMIT.val
  recvBound : row.incarnation.recv.next.val < seq.LIMIT.val
  shift : row.incarnation.agreed.send_shift.val ≤ 14
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rttBound : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- Accept the actual wire ACK of exactly the sent FIN. Return the same native
ACK step and preserve its checked storage, flight, sequence, and state facts. -/
theorem loopback_native_fin_advancing_ack
    (row : LoopbackTcpRow) (seg : arrive.Seg) (ready : LoopbackFinAdvancingAckReady row)
    (lifted : seq.lift_seq row.incarnation.send.una seg.ack = ok row.incarnation.send.max) :
    ∃ step after,
      arrive.Conn.arrive_ack_with bRef bMut eRef eMut row seg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (step, after) ∧
      AckInRange bRef bMut eRef eMut (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws)
        row after seg row.incarnation.send.max step ∧
      after.incarnation.send.una = row.incarnation.send.max ∧
      after.incarnation.send.next = row.incarnation.send.max ∧
      (row.incarnation.state = .FinWait1 → step = .Go ∧ after.incarnation.state = .FinWait2 ∧
        after.incarnation.send.fin = row.incarnation.send.fin) ∧
      (row.incarnation.state = .LastAck → step = .Drop ∧ after.incarnation.state = .Closed ∧
        after.incarnation.send.fin = .None ∧ after.reports.pending = true) := by
  let ack := row.incarnation.send.max
  have advanced : row.incarnation.send.una.val < ack.val := by
    change row.incarnation.send.una.val < row.incarnation.send.max.val
    rw [ready.unitFlight]
    omega
  have hi : row.incarnation.send.iss.val < seq.LIMIT.val := by
    have h := ready.pastIss
    have limit := ready.maxBound
    change ack.val ≤ seq.LIMIT.val at limit
    omega
  have oldBound : row.incarnation.send.una.val < seq.LIMIT.val := by
    have limit := ready.maxBound
    change ack.val ≤ seq.LIMIT.val at limit
    omega
  have inRange : AckInside row ack := .of_una_le (Nat.le_of_lt advanced) (Nat.le_refl _)
  have lo : row.incarnation.send.una.val - row.incarnation.send.max_window.val ≤ ack.val :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt advanced)
  have synchronized : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck := by
    rcases ready.state with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have flightSize : row.incarnation.send.max.val - row.incarnation.send.una.val <
      2 ^ UScalarTy.Usize.numBits := by
    rw [ready.unitFlight, Nat.add_sub_cancel_left]
    rcases System.Platform.numBits_eq with bits | bits <;> simp [UScalarTy.numBits, bits]
  have array := (Array.repeat 4#usize
    ({ left := 0#u32, right := 0#u32 } : fictionet_proto_tcp.segment.SackBlock))
  obtain ⟨step, after, run, frame, _⟩ :=
    accept_ack_sync_detail_spec bRef bMut eRef eMut (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws)
      row seg array 0#u8 ack ⟨lo, Nat.le_refl _⟩ synchronized ready.coldMask ready.sendRing ready.flight
      ready.sacked ready.issSpace hi (Nat.le_of_lt ready.pastIss) (Nat.le_of_lt advanced)
      ready.maxBound oldBound ready.recvBound ready.shift ready.congestion ready.rttConfig ready.rttBound flightSize
  have notSyn : row.incarnation.state ≠ .SynReceived := by
    rcases ready.state with st | st <;> rw [st] <;> intro h <;> cases h
  have notIss : row.incarnation.send.una ≠ row.incarnation.send.iss := by
    intro same
    have h := ready.pastIss
    rw [same] at h
    exact Nat.lt_irrefl _ h
  have call : arrive.Conn.arrive_ack_with bRef bMut eRef eMut row seg array 0#u8 = ok (step, after) := by
    rw [arrive_ack_with_accept_eq bRef bMut eRef eMut row seg array 0#u8 ack lifted inRange
      (fun h => notSyn h.1)]
    have syn : isSynReceived row = false := by
      rcases ready.state with st | st <;> unfold isSynReceived <;> rw [st]
    simpa only [syn, notIss, decide_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok] using run
  have finTransition := frame.fin_transition
  dsimp only at finTransition
  simp only [ready.fin, ite_eq_left advanced, decide_eq_true advanced] at finTransition
  have moves := finTransition.2 trivial
  have una : after.incarnation.send.una = ack := by rw [frame.una_after, ite_eq_left advanced]
  have next : after.incarnation.send.next = ack := by
    rw [frame.next_after, ite_eq_left advanced, ready.sendNext]
    split <;> rfl
  refine ⟨step, after, call, frame, una, next, ?_, ?_⟩
  · intro state
    obtain ⟨go, st, _, _, _, fin, _⟩ := moves.1 state
    exact ⟨go, st, fin.trans ready.fin.symm⟩
  · intro state
    obtain ⟨drop, st, _, _, _, _, fin, _, _, _, _, reports, _⟩ := moves.2.2.1 state
    exact ⟨drop, st, fin, by rw [reports]⟩

#print axioms LoopbackTcpSecondClosePoll.wireFields
#print axioms loopback_native_fin_advancing_ack

end StackGlue.Poll
