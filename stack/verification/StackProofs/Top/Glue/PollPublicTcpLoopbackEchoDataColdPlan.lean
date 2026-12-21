import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataPlan
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Congestion.InitialWindowSegments

/-! # Native initial-window plan for the first loopback echo data -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- On the fresh initial-window branch, six queued bytes fit the real
window, congestion allowance and MSS. The real counted-send cap does not
apply to the first initial-window send. -/
theorem loopback_echo_six_bytes_plan_initial
    (row : LoopbackTcpRow) (sendSeq : U64)
    (txLen : row.send_buffer.len = 6#usize)
    (state : row.incarnation.state = .Established)
    (sendNext : row.incarnation.send.next = sendSeq)
    (sendUna : row.incarnation.send.una = sendSeq)
    (sendMax : row.incarnation.send.max = sendSeq)
    (sendWindow : row.incarnation.send.window = 8192#u64)
    (sendFin : row.incarnation.send.fin = .None)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (cwndReady : 1460 ≤ row.incarnation.congestion.cwnd.val)
    (issBound : row.incarnation.send.iss.val < U64.max)
    (nextNeIss : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (noRetry : row.flight.retry_end = 0#u64) (resend : row.incarnation.resend = .No)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (initial : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8)
    (countZero : row.incarnation.send_cold.iw_sent = 0#u64) :
    output.Conn.plan bRef bMut eRef eMut row =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }) := by
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  have seqEq : row.incarnation.send.next = row.incarnation.send.una :=
    sendNext.trans sendUna.symm
  have six : UScalar.cast .U64 (6#usize : Usize) = 6#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have unsent : conn.Conn.unsent bRef bMut eRef eMut row = ok 6#u64 := by
    unfold conn.Conn.unsent
    have zero : core.num.U64.saturating_sub row.incarnation.send.una row.incarnation.send.una =
        0#u64 := UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    have sixSubZero : core.num.U64.saturating_sub 6#u64 0#u64 = 6#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; rfl)
    rw [txLen, seqEq, TcpEffect.sub0_eq, Std.bind_ok, six, lift, Std.bind_ok,
      TcpEffect.sub0_eq, zero, sixSubZero]
  have fast : TcpEffect.sendableFastGuard row 6#u64 = true := by
    have win : row.incarnation.send.window = 8192#u64 := sendWindow
    simp [TcpEffect.sendableFastGuard, seqEq, win]
  have cwnd : ¬ row.incarnation.congestion.cwnd < 6#u64 := by
    intro lt
    change row.incarnation.congestion.cwnd.val < (6#u64).val at lt
    have valSix : (6#u64).val = 6 := rfl
    omega
  have minCwnd : seq.min64 row.incarnation.congestion.cwnd 6#u64 = ok 6#u64 := by
    rw [TcpEffect.min64_eq]
    simp [TcpEffect.lesser, cwnd]
  have minMss : seq.min64 6#u64 row.incarnation.agreed.send_mss = ok 6#u64 := by
    have hMss : row.incarnation.agreed.send_mss = 1460#u64 := sendMss
    rw [hMss]
    rfl
  have sendable : output.Conn.sendable_unsent bRef bMut eRef eMut row 6#u64
      row.incarnation.agreed.send_mss = ok 6#u64 :=
    (TcpEffect.sendable_unsent_effect bRef bMut eRef eMut _ _ _ _).2 (.fast fast minCwnd minMss)
  have noFin : output.Conn.fin_goes bRef bMut eRef eMut row 6#u64 6#u64 = ok false := by
    have noFinQueued : row.incarnation.send.fin = .None := sendFin
    rw [TcpEffect.fin_goes_eq]
    simp only [TcpEffect.finGoesValue, noFinQueued, Bool.false_and]
  have planEq : ({
      seq := row.incarnation.send.next, text := 6#u64,
      flags := TcpEffect.planNewTextFlags 6#u64 6#u64 false } : output.Plan) = plan := by
    have next : row.incarnation.send.next = sendSeq := sendNext
    rw [next]
    rfl
  have text : output.Conn.plan_new_text bRef bMut eRef eMut row 6#u64 6#u64 =
      ok (.Segment plan) := by
    rw [← planEq]
    exact (TcpEffect.plan_new_text_effect bRef bMut eRef eMut _ _ _ _).2 (.segment noFin (by decide))
  have flightZero : seq.sub0 row.incarnation.send.max row.incarnation.send.una = ok 0#u64 := by
    rw [sendMax, sendUna, sub0_eq]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
  have existsSegments : ∃ segments,
      (if sendableSingleIwSeg row then ok 1#u64 else
        congestion.initial_window_segments row.incarnation.congestion.mss) = ok segments ∧
      0 < segments.val := by
    by_cases single : sendableSingleIwSeg row = true
    · exact ⟨1#u64, ite_eq_left single, by decide⟩
    · let segments := Congestion.initialWindowSegments row.incarnation.congestion.mss
      refine ⟨segments, ?_, ?_⟩
      · rw [ite_eq_right single, Congestion.initial_window_segments_eq]
      · unfold segments Congestion.initialWindowSegments
        split
        · decide
        · split <;> decide
  obtain ⟨segments, segmentRun, segmentPositive⟩ := existsSegments
  obtain ⟨iss1, issRun, _⟩ := Library.ok_of_spec
    (U64.add_spec (x := row.incarnation.send.iss) (y := 1#u64) (by scalar_tac))
  have uncapped : sendableIwCapGuard row iss1 segments = false := by
    have less : ¬ (0#u64 : U64) ≥ segments := by
      intro upper
      change segments.val ≤ (0#u64).val at upper
      have zero : (0#u64).val = 0 := rfl
      omega
    simp [sendableIwCapGuard, countZero, less]
  have initSentFalse : output.Conn.initial_segments_sent bRef bMut eRef eMut row = ok false := by
    rw [initial_segments_sent_eq, segmentRun, Std.bind_ok, issRun, Std.bind_ok, uncapped]
  have limited : output.Conn.plan_limited_transmit bRef bMut eRef eMut row 6#u64 = ok none := by
    have flightLt : (0#u64 : U64) < row.incarnation.congestion.cwnd := by
      change (0#u64).val < row.incarnation.congestion.cwnd.val
      have zero : (0#u64).val = 0 := rfl
      omega
    apply (plan_limited_transmit_effect bRef bMut eRef eMut _ _ _).2
    by_cases hcredit : row.incarnation.send_cold.limited_credit = 0#u8
    · exact .no_credit hcredit
    · exact .skipped hcredit flightZero initSentFalse (by simp [planLimitedTransmitSkipped, flightLt])
  have counted : output.Conn.sendable_counted bRef bMut eRef eMut row 6#u64
      row.incarnation.agreed.send_mss = ok 6#u64 :=
    (sendable_counted_effect bRef bMut eRef eMut _ _ _ _).2
      (.uncapped sendable segmentRun issRun uncapped)
  have initialRun : output.Conn.plan_new_initial bRef bMut eRef eMut row 6#u64 = ok (.Segment plan) :=
    (plan_new_initial_effect bRef bMut eRef eMut _ _ _).2 (.hot_pos txWarm (by decide) counted text)
  have coldRun : output.Conn.plan_new_cold bRef bMut eRef eMut row 6#u64 = ok (.Segment plan) :=
    (plan_new_cold_effect bRef bMut eRef eMut _ _ _).2 (.initial limited initial initialRun)
  have mask : row.incarnation.cold_mask &&& planNewColdMask ≠ 0#u8 := by
    intro clear
    apply initial
    have projected := congrArg (fun bits : U8 => (bits &&& conn.COLD_IW).val) clear
    simp only [UScalar.val_and] at projected
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    have shared : planNewColdMask.val &&& conn.COLD_IW.val = conn.COLD_IW.val := by
      rw [planNewColdMask_eq, conn.COLD_IW_eq]
      decide
    rw [Nat.and_assoc, shared] at projected
    simpa only [show (0#u8).val = 0 by rfl, Nat.zero_and] using projected
  have fresh : output.Conn.plan_new bRef bMut eRef eMut row = ok (.Segment plan) :=
    (plan_new_effect bRef bMut eRef eMut _ _).2
      (.cold unsent (by intro impossible; cases impossible) mask coldRun)
  have noRetryCall : flight.Flight.has_retry row.flight = ok false := by
    unfold flight.Flight.has_retry
    rw [noRetry]
    rfl
  have openPlan : output.Conn.plan_open bRef bMut eRef eMut row = ok (.Segment plan) :=
    (plan_open_effect bRef bMut eRef eMut _ _).2
      (.fresh nextNeIss resend (Or.inl noRetryCall) fresh)
  exact (plan_effect bRef bMut eRef eMut _ _).2 (.opened (Or.inl state) openPlan)

#print axioms loopback_echo_six_bytes_plan_initial

end StackGlue.Poll
