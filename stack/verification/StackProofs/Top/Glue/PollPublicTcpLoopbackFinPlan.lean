import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataPlan
import TcpLayer.Effect.Output.FinGoes

/-! # Native warm FIN plan and header on the loopback connection -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- With an empty send ring and an owed FIN, the warm synchronized row sends
an empty FIN|ACK segment at the native send sequence. -/
theorem loopback_native_fin_plan (row : LoopbackTcpRow)
    (state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait)
    (fin : row.incarnation.send.fin = .Queued)
    (sendEmpty : row.send_buffer.len = 0#usize)
    (drained : row.incarnation.send.una = row.incarnation.send.next)
    (sendOpen : row.incarnation.send.window ≠ 0#u64)
    (warm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8)
    (pastSyn : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (resend : row.incarnation.resend = .No)
    (noRetry : row.flight.retry_end = 0#u64) :
    output.Conn.plan bRef bMut eRef eMut row = ok (.Segment
      { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
  have zero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  have unsent : conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
    unfold conn.Conn.unsent
    rw [sendEmpty, TcpEffect.sub0_eq, Std.bind_ok, zero, lift, Std.bind_ok, TcpEffect.sub0_eq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    simp
  have go : output.Conn.fin_goes bRef bMut eRef eMut row 0#u64 0#u64 = ok true := by
    have due : TcpEffect.finDue row = true := by
      simp only [TcpEffect.finDue, bne_iff_ne.mpr sendOpen, Bool.true_or]
    have place : TcpEffect.finFits row
        (core.num.U64.saturating_add row.incarnation.send.next 0#u64) = true := by
      refine TcpEffect.finFits_una (UScalar.eq_of_val_eq ?_)
      rw [Library.u64_saturating_add_val, drained]
      have small := row.incarnation.send.next.hBounds
      have top := U64.max_eq
      have none : (0#u64 : U64).val = 0 := rfl
      rw [none]
      scalar_tac
    rw [TcpEffect.fin_goes_eq]
    simp only [TcpEffect.finGoesValue, fin, due, place, decide_true, Bool.and_self]
  let plan : output.Plan :=
    { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }
  have text : output.Conn.plan_new_text bRef bMut eRef eMut row 0#u64 0#u64 =
      ok (.Segment plan) := by
    have planEq : output.Plan.mk row.incarnation.send.next 0#u64
        (TcpEffect.planNewTextFlags 0#u64 0#u64 true) = plan := rfl
    rw [← planEq]
    exact (TcpEffect.plan_new_text_effect bRef bMut eRef eMut _ _ _ _).2 (.segment go (by decide))
  have noAckOnly : ¬ (row.incarnation.send.fin = .None ∧ row.incarnation.keep_alive_owed = .No) := by
    intro h
    rw [fin] at h
    cases h.1
  have fresh : output.Conn.plan_new bRef bMut eRef eMut row = ok (.Segment plan) :=
    (TcpEffect.plan_new_effect bRef bMut eRef eMut _ _).2 (.warm_zero unsent noAckOnly warm text)
  have retry : flight.Flight.has_retry row.flight = ok false := by
    unfold flight.Flight.has_retry
    rw [noRetry]
    rfl
  have openPlan : output.Conn.plan_open bRef bMut eRef eMut row = ok (.Segment plan) :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut _ _).2
      (.fresh pastSyn resend (Or.inl retry) fresh)
  have opened : TcpEffect.Opened row.incarnation.state := by
    rcases state with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  exact (TcpEffect.plan_effect bRef bMut eRef eMut _ _).2 (.opened opened openPlan)

/-- Build the ordinary empty FIN with the native window field. -/
theorem loopback_native_fin_build_window
    (row : LoopbackTcpRow) (window : U16)
    (windowField : output.Conn.window_field bRef bMut eRef eMut row (arrive.ACK ||| arrive.FIN) = ok window)
    (noStamps : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8) :
    let plan : output.Plan :=
      { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }
    output.Conn.build bRef bMut eRef eMut row plan = ok (some { plan, header := 20#usize, window }) := by
  let plan : output.Plan :=
    { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }
  have notSyn : (plan.flags &&& arrive.SYN) = 0#u8 := by
    rw [show plan.flags = arrive.ACK ||| arrive.FIN from rfl,
      arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  have fastHeader : output.Conn.needs_full_header bRef bMut eRef eMut row plan = ok false := by
    rw [TcpEffect.needs_full_header_val, txWarm, notSyn]
    rfl
  have fastBuilt : output.Built.mk plan (TcpEffect.buildFastHeader row.incarnation.agreed.stamps) window =
      { plan, header := 20#usize, window } := by
    rw [noStamps]
    rfl
  change output.Conn.build bRef bMut eRef eMut row plan = _
  rw [← fastBuilt]
  refine (TcpEffect.build_effect bRef bMut eRef eMut _ _ _).2 (.fast windowField fastHeader ?_)
  rw [noStamps]
  have empty : UScalar.cast .Usize (0#u64 : U64) = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp
  dsimp only [plan]
  rw [empty]
  unfold TcpEffect.buildFastCap
  decide

/-- Build the same native empty FIN|ACK with its exact retained post-echo
window. The closed send direction does not alter the receive edge. -/
theorem loopback_native_fin_build
    (row : LoopbackTcpRow)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvEmpty : row.recv_buffer.len = 0#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (noStamps : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8) :
    let plan : output.Plan :=
      { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }
    output.Conn.build bRef bMut eRef eMut row plan =
      ok (some { plan, header := 20#usize, window := 8186#u16 }) := by
  have notSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  exact loopback_native_fin_build_window row 8186#u16
    (loopback_echo_receive_window_field_8186 row _ recvCap (Or.inl recvEmpty) recvEdge sendMss receiveShift notSyn)
    noStamps txWarm

#print axioms loopback_native_fin_plan
#print axioms loopback_native_fin_build_window
#print axioms loopback_native_fin_build

end StackGlue.Poll
