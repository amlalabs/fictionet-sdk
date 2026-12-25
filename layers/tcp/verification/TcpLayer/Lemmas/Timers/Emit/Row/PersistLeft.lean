import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Waits

/-! # Where `hold` leaves the persist timer of a row that waits

With nothing in flight, `hold` moves the persist timer of what waits to a later time only when the timer has run
out, and in the hold of an ECN-Echo then to no later than its end (RFC 3168 6.1.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersEmitRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The persist timer of `row` has run out at `now`. -/
def PersistOver (row : conn.Conn B E) (now : U64) : Prop :=
  row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val

/-- The persist timer `after` is no later than that of `row`, or that one has run out; the hold of an ECN-Echo then
ends no earlier than `after`. -/
def PersistLeft (row : conn.Conn B E) (now after : U64) : Prop :=
  after.val ≤ row.incarnation.timers.persist.val ∨
    (PersistOver row now ∧ (row.incarnation.ecn.timer_hold = true → after.val ≤ row.incarnation.timers.retransmit.val))

private theorem holdTimers_le (row : conn.Conn B E) (room now : U64) :
    (TcpEffect.holdTimers row room now).persist.val ≤ row.incarnation.timers.persist.val := by
  unfold TcpEffect.holdTimers
  dsimp only
  repeat' split
  all_goals first | exact le_rfl | exact Nat.le_of_lt (by assumption)

theorem persistLeft_of_arm {row armed : conn.Conn B E} {now : U64}
    (run : output.Conn.arm_persist iR iM eR eM row now = ok armed)
    (idle : row.incarnation.send.max = row.incarnation.send.una) (waits : TcpLayerTopTimersWaits.Waits row) :
    PersistLeft row now armed.incarnation.timers.persist := by
  have over {due : Bool} (read : seq.reached row.incarnation.timers.persist now = ok due) (runs : due = true) :
      PersistOver row now := by
    rw [TcpLayerTier1.seq_reached_eq] at read
    exact of_decide_eq_true (p := _ ∧ _) ((Library.ok_inj read).trans runs)
  cases (TcpEffect.arm_persist_effect iR iM eR eM row now armed).mp run with
  | outstanding unacked => exact absurd idle unacked
  | cleared_empty _ read none_ =>
    obtain ⟨_, answers, value⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM row
    obtain rfl := Library.ok_inj (answers.symm.trans read)
    exact absurd waits ((TcpLayerTopTimersWaits.waitsWith_false_iff value).mp none_)
  | ecn_hold _ _ _ due => exact .inr ⟨over due rfl, fun _ => le_rfl⟩
  | armed _ _ _ due free arms =>
    rcases Bool.or_eq_true_iff.mp arms with far | late
    · exact .inl (of_decide_eq_true far ▸ TcpLayerTopInv.le_far _)
    · exact .inr ⟨over due late, fun held => by rw [held, late] at free; cases free⟩
  | kept => exact .inl le_rfl

theorem persistLeft_of_hold {row after : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok after)
    (idle : row.incarnation.send.max = row.incarnation.send.una) (waits : TcpLayerTopTimersWaits.Waits row) :
    PersistLeft row now after.incarnation.timers.persist := by
  cases (TcpEffect.hold_effect iR iM eR eM row now after).mp run with
  | @mk self1 room _ armed _ settled =>
    have sooner := holdTimers_le self1 room now
    rw [TcpEffect.settle_eq] at settled
    obtain rfl := Library.ok_inj settled
    exact (persistLeft_of_arm armed idle waits).imp sooner.trans fun late =>
      ⟨late.1, sooner.trans ∘ late.2⟩

end TcpLayerTopTimersEmitRow
