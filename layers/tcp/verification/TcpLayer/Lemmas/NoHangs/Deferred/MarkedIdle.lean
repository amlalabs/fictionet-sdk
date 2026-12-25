import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes

/-! # What marking a row deferred does to its idle timer

`deferRow_idle`: the mark `deferred_chosen` puts on a row (`deferRow` of the
row `arm_deferred_first` armed) brings its idle timer forward only when the
row is in SYN-RECEIVED, was not marked and has SND.NXT back at SND.UNA:
there the mark lets the user timeout run without the next retransmission
(`TcpEffect.putOff`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- The row `arm_deferred_first` armed: the row itself, or, with nothing
outstanding, the row with other retransmission fields and the same idle timer. -/
def ArmedOf {B E : Type} (c armed : conn.Conn B E) : Prop :=
  armed = c ∨
    c.incarnation.send.una = c.incarnation.send.max ∧ c.incarnation.timers.retransmit = seq.FAR ∧
    ∃ (retrans : conn.RetransLimits) (timers : conn.Timers),
      timers.idle = c.incarnation.timers.idle ∧
      armed = { c with incarnation.retrans := retrans, incarnation.timers := timers }

theorem deferRow_idle {B E : Type} {c armed : conn.Conn B E} (held : TcpLayerRowTimers.RowTimers c)
    (iss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (arm : ArmedOf c armed) :
    (c.incarnation.state = .SynReceived ∧ coldBit c = 0 ∧
        c.incarnation.send.next.val ≤ c.incarnation.send.una.val) ∨
      c.incarnation.timers.idle.val ≤ (deferRow armed).incarnation.timers.idle.val := by
  have shape : armed.incarnation.state = c.incarnation.state ∧
      armed.incarnation.timers.idle = c.incarnation.timers.idle := by
    rcases arm with rfl | ⟨_, _, _, _, idle, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, idle⟩
  by_cases syn : c.incarnation.state = .SynReceived
  · by_cases gone : TcpEffect.resendLeft c = false
    · obtain ⟨back, clear⟩ := TcpEffect.resendLeft_eq_false_iff.mp gone
      exact .inl ⟨syn, clear, back⟩
    · right
      have left := Bool.eq_true_of_not_eq_false gone
      rw [← shape.2]
      change armed.incarnation.timers.idle.val ≤ (TcpEffect.putOff true armed).incarnation.timers.idle.val
      rcases arm with rfl | ⟨empty, _, retrans, timers, idle, rfl⟩
      · exact TcpLayerRowTimers.putOff_idle_left iss held.idle_eq left
      · refine TcpLayerRowTimers.putOff_idle_left iss (fun on => ?_) left
        rw [TcpLayerRowTimers.userTimeoutDeadline_firstArm retrans timers empty]
        exact (congrArg UScalar.val idle).trans (held.idle_eq on)
  · right
    rw [← shape.2]
    exact Nat.le_of_eq (congrArg (fun timers : conn.Timers => timers.idle.val)
      (TcpLayerRowTimers.putOff_timers true (row := armed) fun h => syn (shape.1.symm.trans h))).symm

end TcpLayerNoHangs
