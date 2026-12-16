import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientQueue
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.SendableUnsent

/-! # Native warm data plan for the loopback echo -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- After queueing exactly six bytes, the established row's warm native
planner selects all six at the current send sequence with PSH and ACK. -/
theorem loopback_echo_six_bytes_plan
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (txLen : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    output.Conn.plan bRef bMut eRef eMut queued =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  have seqEq : queued.incarnation.send.next = queued.incarnation.send.una :=
    est.sendNext.trans est.sendUna.symm
  have six : UScalar.cast .U64 (6#usize : Usize) = 6#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have unsent : conn.Conn.unsent bRef bMut eRef eMut queued = ok 6#u64 := by
    unfold conn.Conn.unsent
    have queuedLen : queued.send_buffer.len = 6#usize := txLen
    have zero : core.num.U64.saturating_sub queued.incarnation.send.una queued.incarnation.send.una =
        0#u64 := UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    have sixSubZero : core.num.U64.saturating_sub 6#u64 0#u64 = 6#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; rfl)
    rw [queuedLen, seqEq, TcpEffect.sub0_eq, Std.bind_ok, six, lift, Std.bind_ok,
      TcpEffect.sub0_eq, zero, sixSubZero]
  have fast : TcpEffect.sendableFastGuard queued 6#u64 = true := by
    have win : queued.incarnation.send.window = 8192#u64 := est.sendWindow
    simp [TcpEffect.sendableFastGuard, seqEq, win]
  have cwnd : ¬ queued.incarnation.congestion.cwnd < 6#u64 := by
    intro lt
    change queued.incarnation.congestion.cwnd.val < (6#u64).val at lt
    have bound := est.cwndReady
    have valSix : (6#u64).val = 6 := rfl
    change row.incarnation.congestion.cwnd.val < (6#u64).val at lt
    omega
  have minCwnd : seq.min64 queued.incarnation.congestion.cwnd 6#u64 = ok 6#u64 := by
    rw [TcpEffect.min64_eq]
    simp [TcpEffect.lesser, cwnd]
  have minMss : seq.min64 6#u64 queued.incarnation.agreed.send_mss = ok 6#u64 := by
    have hMss : queued.incarnation.agreed.send_mss = 1460#u64 := est.sendMss
    rw [hMss]
    rfl
  have sendable : output.Conn.sendable_unsent bRef bMut eRef eMut queued 6#u64
      queued.incarnation.agreed.send_mss = ok 6#u64 :=
    (TcpEffect.sendable_unsent_effect bRef bMut eRef eMut _ _ _ _).2 (.fast fast minCwnd minMss)
  have noFin : output.Conn.fin_goes bRef bMut eRef eMut queued 6#u64 6#u64 = ok false := by
    unfold output.Conn.fin_goes
    change (match row.incarnation.send.fin with
      | .None => ok false
      | .Queued => ok (true && decide ((6#u64 : U64) = 6#u64))
      | .Sent at_ => ok (decide (row.incarnation.send.next ≤ at_) &&
          decide ((6#u64 : U64) = 6#u64))) = _
    rw [est.sendFin]
  have planEq : ({
      seq := queued.incarnation.send.next, text := 6#u64,
      flags := TcpEffect.planNewTextFlags 6#u64 false } : output.Plan) = plan := by
    have next : queued.incarnation.send.next = sendSeq := est.sendNext
    rw [next]
    rfl
  have text : output.Conn.plan_new_text bRef bMut eRef eMut queued 6#u64 6#u64 =
      ok (.Segment plan) := by
    rw [← planEq]
    exact (TcpEffect.plan_new_text_effect bRef bMut eRef eMut _ _ _ _).2 (.segment noFin (by decide))
  have warm : queued.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8 := by
    have cold : queued.incarnation.cold_mask = 0#u8 := est.coldMask
    rw [cold, TcpEffect.planNewColdMask_eq]
    decide
  have fresh : output.Conn.plan_new bRef bMut eRef eMut queued = ok (.Segment plan) :=
    (TcpEffect.plan_new_effect bRef bMut eRef eMut _ _).2 (.warm_pos unsent (by decide) warm sendable text)
  have retry : flight.Flight.has_retry queued.flight = ok false := by
    unfold flight.Flight.has_retry
    have idle : queued.flight.retry_end = 0#u64 := est.noPathRetry
    rw [idle]
    rfl
  have openPlan : output.Conn.plan_open bRef bMut eRef eMut queued = ok (.Segment plan) :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut _ _).2
      (.fresh est.sendIssNe est.resend (Or.inl retry) fresh)
  exact (TcpEffect.plan_effect bRef bMut eRef eMut _ _).2 (.opened (Or.inl est.state) openPlan)

#print axioms loopback_echo_six_bytes_plan

end StackGlue.Poll
