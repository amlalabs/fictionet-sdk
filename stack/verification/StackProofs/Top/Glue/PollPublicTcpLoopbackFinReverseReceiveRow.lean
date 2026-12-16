import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdPoll
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt

/-! # The native empty reverse FIN on a FinWait2 loopback client -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Run native arrive_text on the empty in-window reverse FIN. It consumes
one receive sequence number and enters TimeWait with the native 2MSL timer. -/
theorem loopback_native_receive_reverse_fin_at_next
    (row : LoopbackTcpRow) (segment : arrive.Seg) (bytes : Slice U8)
    (waiting : row.incarnation.state = .FinWait2)
    (fresh : row.incarnation.recv.fin = false)
    (inside : row.incarnation.recv.next < row.incarnation.recv.edge)
    (space : 2 ^ 32 ≤ row.incarnation.recv.next.val)
    (nextBound : row.incarnation.recv.next.val + 1 < seq.LIMIT.val)
    (wireSequence : seq.wire row.incarnation.recv.next = ok segment.seq)
    (flags : segment.flags = arrive.ACK ||| arrive.FIN)
    (empty : segment.text = 0#usize) :
    ∃ after,
      arrive.Conn.arrive_text bRef bMut eRef eMut row segment bytes = ok after ∧
      after.incarnation.state = .TimeWait ∧
      after.incarnation.recv.next.val = row.incarnation.recv.next.val + 1 ∧
      after.incarnation.recv.fin = true ∧ after.incarnation.ack_owed = true ∧
      after.incarnation.recv.edge = row.incarnation.recv.edge ∧
      after.recv_buffer = row.recv_buffer ∧ after.send_buffer = row.send_buffer ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.agreed = row.incarnation.agreed ∧
      after.generation = row.generation ∧ after.orphaned = row.orphaned ∧
      after.reports = row.reports ∧ after.reset = row.reset ∧
      after.incarnation.timers.retransmit = seq.FAR ∧ after.incarnation.timers.ack = seq.FAR ∧
      after.incarnation.timers.persist = seq.FAR ∧ after.incarnation.timers.idle = seq.FAR ∧
      after.incarnation.timers.time_wait.val = min (row.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      after.incarnation.timers.wake = after.incarnation.timers.time_wait := by
  have hLimit := seq.LIMIT_val
  obtain ⟨lifted, liftRun, liftValue⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.recv.next segment.seq
      (by omega))
  have exactLift : lifted = row.incarnation.recv.next := by
    apply UScalar.eq_of_val_eq
    rw [liftValue, TcpLayerTopDataGeneralPredicted.lifted_self _ _ space wireSequence]
  rw [exactLift] at liftRun
  obtain ⟨after, finRun, _, first⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bRef bMut eRef eMut row (by omega)
  obtain ⟨next, nextValue, mask, _, _, _, _, enter, _⟩ := first fresh
  obtain ⟨timers, shape, retrans, ackTimer, persist, idle, deadline, wake⟩ := enter waiting
  have syn : arrive.has segment.flags arrive.SYN = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have urg : arrive.has segment.flags arrive.URG = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.URG_eq, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have fin : arrive.has segment.flags arrive.FIN = ok true := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have samePosition : row.incarnation.recv.next + core.convert.num.FromU64Bool.from false =
      ok row.incarnation.recv.next := by
    change (row.incarnation.recv.next + 0#u64 : Result U64) = ok row.incarnation.recv.next
    obtain ⟨v, run, val⟩ := Library.ok_of_spec
      (U64.add_spec (x := row.incarnation.recv.next) (y := 0#u64) (by
        rw [U64.max_eq]
        change row.incarnation.recv.next.val + 0 ≤ 18446744073709551615
        omega))
    rwa [show v = row.incarnation.recv.next from UScalar.eq_of_val_eq (by rw [val]; rfl)] at run
  have advance : after.incarnation.recv.next.val = row.incarnation.recv.next.val + 1 := by
    rw [shape]
    exact nextValue
  have receive : arrive.Conn.arrive_text bRef bMut eRef eMut row segment bytes = ok after :=
    (TcpEffect.arrive_text_effect bRef bMut eRef eMut row segment bytes after).2
      (.run liftRun syn samePosition (.kept urg (Or.inl rfl)) (.atNext (by rw [waiting]; rfl) empty rfl)
        (.arrived fin rfl (Or.inr inside) finRun) (.below (by change after.incarnation.recv.next.val < _; omega)))
  refine ⟨after, receive, ?_, advance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [shape]
  · exact retrans
  · exact ackTimer
  · exact persist
  · exact idle
  · exact deadline
  · exact wake

#print axioms loopback_native_receive_reverse_fin_at_next

end StackGlue.Poll
