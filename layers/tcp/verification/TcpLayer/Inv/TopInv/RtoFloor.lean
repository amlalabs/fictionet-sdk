import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard.LostEdge
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.Constants

/-! # How far ahead the retransmission timer of a row was set

A timer is set at least one RTO ahead, and the RTO is at least 1,000 ms (RFC 6298 section 2.4).
Under the hold of an ECN-Echo (RFC 3168 section 6.1.2) an ACK of all in flight sets the timer to the
end of the hold, although its RTT sample can raise the RTO: then only the 1,000 ms are left. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B E : Type}

/-- The least time from setting the retransmission timer of `row` to its end. -/
def rtoFloorOf (row : conn.Conn B E) : Nat :=
  if row.ecn.timer_hold then 1000 else max 1000 row.rtt.rto.val

theorem rtoFloorOf_held {row : conn.Conn B E} (held : row.ecn.timer_hold = true) :
    rtoFloorOf row = 1000 := ite_eq_left held

theorem le_rtoFloorOf (row : conn.Conn B E) : 1000 ≤ rtoFloorOf row := by
  unfold rtoFloorOf
  split <;> omega

theorem rtoFloorOf_le (row : conn.Conn B E) : rtoFloorOf row ≤ max 1000 row.rtt.rto.val := by
  unfold rtoFloorOf
  split <;> omega

/-- A step that keeps the RTO and never ends a hold does not raise the floor. -/
theorem rtoFloorOf_mono {row after : conn.Conn B E}
    (hold : row.ecn.timer_hold = true → after.ecn.timer_hold = true)
    (rto : after.rtt.rto = row.rtt.rto) :
    rtoFloorOf after ≤ rtoFloorOf row := by
  by_cases held : row.ecn.timer_hold = true
  · rw [rtoFloorOf_held (hold held)]
    exact le_rtoFloorOf row
  · have free : rtoFloorOf row = max 1000 row.rtt.rto.val := ite_eq_right held
    rw [free, ← rto]
    exact rtoFloorOf_le after

/-- The floor of a timer through a step that keeps the RTT state and never ends a hold. -/
theorem rtoFloorOf_kept {row after : conn.Conn B E} {now : Nat} {timer : U64}
    (hold : row.ecn.timer_hold = true → after.ecn.timer_hold = true) (rtt : after.rtt = row.rtt)
    (before : ∃ armed, armed ≤ now ∧ min (armed + rtoFloorOf row) seq.FAR.val ≤ timer.val) :
    ∃ armed, armed ≤ now ∧ min (armed + rtoFloorOf after) seq.FAR.val ≤ timer.val := by
  obtain ⟨armed, past, floor⟩ := before
  have less := rtoFloorOf_mono hold (by rw [rtt])
  exact ⟨armed, past, by omega⟩

/-- A deadline at least one RTO after now is past the floor, set now. -/
theorem rtoFloorOf_deadline {row after : conn.Conn B E} {now timer : U64}
    (rtt : after.rtt = row.rtt) (least : 1000 ≤ row.rtt.rto.val)
    (deadline : (core.num.U64.saturating_add now (TcpEffect.rtoMs row)).val ≤ timer.val) :
    min (now.val + rtoFloorOf after) seq.FAR.val ≤ timer.val := by
  have floor := rtoFloorOf_le after
  rw [rtt, max_eq_right least] at floor
  change rtoFloorOf after ≤ row.incarnation.rtt.rto.val at floor
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val] at deadline
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have most : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [most, far] at deadline
  rw [far]
  omega

/-- The floor through an ACK of new data (`acked` is the row it leaves, `after` the row once the
rest of the segment is read): the ACK leaves the timer off, sets it at least one RTO after now,
or sets it to the end of the hold that stands. -/
theorem rtoFloorOf_ack {row acked after : conn.Conn B E} {now : U64} {full : Prop}
    (before : row.ecn.timer_hold = true →
      ∃ armed, armed ≤ now.val ∧ min (armed + 1000) seq.FAR.val ≤ row.ecn.hold_end.val)
    (rtt : after.rtt = acked.rtt) (least : 1000 ≤ acked.rtt.rto.val)
    (hold : row.ecn.timer_hold = true → acked.ecn.timer_hold = true →
      after.ecn.timer_hold = true)
    (timer : acked.timers.retransmit = seq.FAR ∨
      (core.num.U64.saturating_add now (TcpEffect.rtoMs acked)).val ≤
        acked.timers.retransmit.val ∨
      (full ∧ row.ecn.timer_hold = true ∧ acked.ecn.timer_hold = true ∧
        acked.timers.retransmit = row.ecn.hold_end))
    (finite : acked.timers.retransmit ≠ seq.FAR) :
    ∃ armed, armed ≤ now.val ∧
      min (armed + rtoFloorOf after) seq.FAR.val ≤ acked.timers.retransmit.val := by
  rcases timer with far | deadline | ⟨-, held, still, kept⟩
  · exact absurd far finite
  · exact ⟨now.val, le_rfl, rtoFloorOf_deadline rtt least deadline⟩
  · rw [kept, rtoFloorOf_held (hold held still)]
    exact before held

end TcpLayerTopInv
