import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard.LostEdge
import TcpProtoSpec.Cubic
import TcpLayer.Effect.Seq.Constants

/-! # The hold of an ECN-Echo through an event

Under a hold (RFC 3168 section 6.1.2) an event moves the end of the hold only later. The
retransmission timer stays at least the earlier of its old time and the end of the hold: an ACK of
new data sets it to the end of the hold, which can be earlier than the time a retransmission set
(RFC 6298 sections 5.2 and 5.3). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- Under a hold of `before`, the timer and the end of the hold of `after` are not earlier than the
end of that hold, or than the old timer if that was earlier. -/
def HoldLater (before after : conn.Conn Bf Rn) : Prop :=
  before.ecn.timer_hold = true →
    min before.timers.retransmit.val before.ecn.hold_end.val ≤ after.timers.retransmit.val ∧
      before.ecn.hold_end.val ≤ after.ecn.hold_end.val

/-- No time is later than the largest one. -/
theorem le_far (time : U64) : time.val ≤ seq.FAR.val := by
  rw [seq.FAR_val_max]
  scalar_tac

/-- An event that leaves the timer and the hold alone. -/
theorem HoldLater.of_same {before after : conn.Conn Bf Rn}
    (timer : after.timers.retransmit = before.timers.retransmit)
    (holdEnd : after.ecn.hold_end = before.ecn.hold_end) : HoldLater before after := fun _ => by
  rw [timer, holdEnd]
  exact ⟨Nat.min_le_left _ _, Nat.le_refl _⟩

/-- An event that moves the timer and the end of the hold only later. -/
theorem HoldLater.of_later {before after : conn.Conn Bf Rn}
    (timer : before.ecn.timer_hold = true →
      before.timers.retransmit.val ≤ after.timers.retransmit.val)
    (holdEnd : before.ecn.timer_hold = true →
      before.ecn.hold_end.val ≤ after.ecn.hold_end.val) : HoldLater before after := fun held =>
  ⟨(Nat.min_le_left _ _).trans (timer held), holdEnd held⟩

/-- An ACK of new data: the timer is not earlier than the end of the hold. -/
theorem HoldLater.of_hold_end {before after : conn.Conn Bf Rn}
    (later : before.ecn.timer_hold = true →
      before.ecn.hold_end.val ≤ after.timers.retransmit.val ∧
        before.ecn.hold_end.val ≤ after.ecn.hold_end.val) : HoldLater before after := fun held =>
  ⟨(Nat.min_le_right _ _).trans (later held).1, (later held).2⟩

/-- A time no later than the timer and the end of the hold before is no later than both after. -/
theorem HoldLater.deadline {before after : conn.Conn Bf Rn} (later : HoldLater before after)
    (held : before.ecn.timer_hold = true) {time : Rat}
    (timer : time ≤ (before.timers.retransmit.val : Rat))
    (holdEnd : time ≤ (before.ecn.hold_end.val : Rat)) :
    time ≤ (after.timers.retransmit.val : Rat) ∧ time ≤ (after.ecn.hold_end.val : Rat) := by
  obtain ⟨moved, movedEnd⟩ := later held
  have both : ((min before.timers.retransmit.val before.ecn.hold_end.val : Nat) : Rat) ≤
      (after.timers.retransmit.val : Rat) := by exact_mod_cast moved
  have ends : (before.ecn.hold_end.val : Rat) ≤ (after.ecn.hold_end.val : Rat) := by
    exact_mod_cast movedEnd
  rw [Nat.cast_min] at both
  exact ⟨(le_min timer holdEnd).trans both, holdEnd.trans ends⟩

end TcpLayerTopInv
