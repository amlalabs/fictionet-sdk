import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Settled.Plan

/-! # A segment that is put off leaves a settled connection

The first segment that is put off starts its timer or its count, so the next one starts none (`Stands.armed`). The mark
that a put-off sets, and the walk that takes it off again, keep a settled connection settled. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopTimersChosen TcpLayerTopTimersDeferred
open TcpLayerRetransmitTimeout (zeroWindow)

set_option autoImplicit false

namespace TcpLayerSettled

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {at_ : U64}

/-- The mark of a put-off is none of the planner's. -/
theorem Stands.marked (waits : Bool) (stands : Stands iR iM eR eM at_ row) {owes : Bool} :
    Stands iR iM eR eM at_ { putOff waits row with owes } := by
  refine TimerStep.keeps (old := row) { marks := UScalar.eq_of_val_eq ?_ } stands
  rw [UScalar.val_and, UScalar.val_and]
  cases waits
  · exact cold_clear_and _ _ (by simp only [planNewColdMask_eq, conn.COLD_DEFERRED_eq]; decide)
  · change (row.incarnation.cold_mask ||| conn.COLD_DEFERRED).val &&& _ = _
    rw [UScalar.val_or, Nat.and_or_distrib_right,
      show conn.COLD_DEFERRED.val &&& planNewColdMask.val = 0 by
        simp only [planNewColdMask_eq, conn.COLD_DEFERRED_eq]; decide, Nat.or_zero]

/-- The walk that takes the marks off keeps a settled connection settled. -/
theorem Settled.walked (marks : Bool) (settled : Settled iR iM eR eM at_ row) :
    Settled iR iM eR eM at_ (walkRow marks row) := by
  rcases settled with rests | stands
  · rw [walkRow_of_clear _ _ rests.1.unmarked]
    exact .inl rests
  · refine .inr ?_
    unfold walkRow clrRow
    split
    · split
      · exact stands.marked false
      · exact stands
    · exact stands

/-- What follows the start of a timer when a segment is put off: the wait for the window starts, and the mark. -/
theorem Stands.deferred (below : at_.val < seq.FAR.val) (stands : Stands iR iM eR eM at_ row) :
    Stands iR iM eR eM at_ (deferRow row) := by
  rw [deferRow_eq]
  refine Stands.marked true ?_
  unfold waitedRow waitTimers
  split
  · exact stands.waitedFrom below fun bare => .inr bare.clock
  · exact stands

/-- The first segment that is put off starts its timer or its count, and no later one does. -/
theorem Stands.armed (below : at_.val < seq.FAR.val) (retransmit : at_.val < row.incarnation.timers.retransmit.val)
    (rto : liveState row.incarnation.state = true → 0 < row.incarnation.rtt.rto.val)
    (live : liveState row.incarnation.state = true)
    (unseated : synUnsent row = true → row.incarnation.send.una = row.incarnation.send.iss) :
    Stands iR iM eR eM at_ (armDeferredRow row at_) := by
  have ahead : at_.val < (armDeferredDeadline row at_).val := by
    unfold armDeferredDeadline
    split
    · split
      · exact retransmit
      · exact later below (by simpa [rtoMs_val, seq.FAR_val] using rto live)
    · exact retransmit
  have stands : Stands iR iM eR eM at_ { row with
      incarnation.retrans := armDeferredRetrans row at_, incarnation.timers := armDeferredTimers row at_ } := by
    refine ⟨ahead, rto, .inl ⟨Bool.eq_false_iff.mpr fun first => ?_, unseated, fun _ _ => nofun⟩⟩
    obtain ⟨shut, never⟩ := (firstUntimed_iff.mp (Bool.and_eq_true_iff.mp first).1).2.2.2 rfl
    have started : at_ = seq.FAR := (ite_eq_left (show zeroWindow row = true from shut)).symm.trans never
    exact below.ne (congrArg UScalar.val started)
  unfold armDeferredRow rearmed
  split
  · exact TimerStep.keeps {} stands
  · exact stands

end TcpLayerSettled
