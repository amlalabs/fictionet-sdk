import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.PersistMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Plan.StampSpent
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
  rcases TcpEffect.holdTimers_cases row room now with same | ⟨next, sooner⟩
  · rw [same]
  · rw [next]
    exact Nat.le_of_lt sooner

private theorem le_holdTimers (row : conn.Conn B E) (room now : U64) :
    min row.incarnation.timers.persist.val (now.val + 1) ≤ (TcpEffect.holdTimers row room now).persist.val := by
  rcases TcpEffect.holdTimers_cases row room now with same | ⟨next, -⟩
  · rw [same]
    exact Nat.min_le_left _ _
  · rw [next, Library.u64_saturating_add_val]
    exact min_le_min_right _ (by scalar_tac)

/-- With room for the largest segment nothing is tried again in the next millisecond. -/
private theorem holdTimers_whole {row : conn.Conn B E} {room now : U64} (whole : 2147483647 ≤ room.val)
    (mss : row.incarnation.agreed.send_mss.val ≤ 65535) : TcpEffect.holdTimers row room now = row.incarnation.timers := by
  refine ite_eq_right fun retried => ?_
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp retried).2 with none_ | small
  · have := congrArg UScalar.val (of_decide_eq_true none_)
    have zero : (0#u64 : U64).val = 0 := rfl
    omega
  · have small : room.val < row.incarnation.agreed.send_mss.val := of_decide_eq_true small
    omega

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

/-- Where something waits, `arm_persist` leaves a timer that runs: from now, to the end of the hold of an ECN-Echo, or
as it was. -/
private theorem runs_of_arm {row armed : conn.Conn B E} {now : U64}
    (run : output.Conn.arm_persist iR iM eR eM row now = ok armed)
    (idle : row.incarnation.send.max = row.incarnation.send.una) (waits : TcpLayerTopTimersWaits.Waits row) :
    armed.incarnation.timers.persist.val ≤ now.val + (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val ∨
      (row.incarnation.ecn.timer_hold = true ∧
        armed.incarnation.timers.persist.val ≤ row.incarnation.timers.retransmit.val) ∨
      (row.incarnation.timers.persist ≠ seq.FAR ∧
        armed.incarnation.timers.persist.val ≤ row.incarnation.timers.persist.val) := by
  cases (TcpEffect.arm_persist_effect iR iM eR eM row now armed).mp run with
  | outstanding unacked => exact absurd idle unacked
  | cleared_empty _ read none_ =>
    obtain ⟨_, answers, value⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM row
    obtain rfl := Library.ok_inj (answers.symm.trans read)
    exact absurd waits ((TcpLayerTopTimersWaits.waitsWith_false_iff value).mp none_)
  | ecn_hold _ _ _ _ held => exact .inr (.inl ⟨held, le_rfl⟩)
  | armed _ _ _ _ _ _ delay =>
    obtain ⟨rto⟩ := (TcpEffect.persist_ms_effect iR iM eR eM row _).mp delay
    obtain rfl := Library.ok_inj ((TcpEffect.rto_ms_eq iR iM eR eM row).symm.trans rto)
    exact .inl ((Library.u64_saturating_add_val _ _).trans_le (Nat.min_le_right _ _))
  | kept _ _ _ _ _ stays => exact .inr (.inr ⟨of_decide_eq_false (Bool.or_eq_false_iff.mp stays).1, le_rfl⟩)

/-- `runs_of_arm`, of `hold`. -/
theorem runs_of_hold {row after : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok after)
    (idle : row.incarnation.send.max = row.incarnation.send.una) (waits : TcpLayerTopTimersWaits.Waits row) :
    after.incarnation.timers.persist.val ≤ now.val + (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val ∨
      (row.incarnation.ecn.timer_hold = true ∧
        after.incarnation.timers.persist.val ≤ row.incarnation.timers.retransmit.val) ∨
      (row.incarnation.timers.persist ≠ seq.FAR ∧
        after.incarnation.timers.persist.val ≤ row.incarnation.timers.persist.val) := by
  cases (TcpEffect.hold_effect iR iM eR eM row now after).mp run with
  | @mk self1 room _ armed _ settled =>
    have sooner := holdTimers_le self1 room now
    rw [TcpEffect.settle_eq] at settled
    obtain rfl := Library.ok_inj settled
    exact (runs_of_arm armed idle waits).imp sooner.trans (.imp (.imp_right sooner.trans) (.imp_right sooner.trans))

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

/-- While the row probes a closed window and its timer has not run out, `arm_persist` only starts a timer that stood
still. -/
private theorem persist_of_arm_probing {row armed : conn.Conn B E} {now : U64}
    (run : output.Conn.arm_persist iR iM eR eM row now = ok armed) (probing : TcpEffect.probing row = true)
    (waits : ¬ PersistOver row now) :
    ∃ at_, armed = TcpEffect.withPersist row at_ ∧
      (at_ = row.incarnation.timers.persist ∧ row.incarnation.timers.persist ≠ seq.FAR ∨
        row.incarnation.timers.persist = seq.FAR ∧ at_ = core.num.U64.saturating_add now (TcpEffect.rtoMs row)) := by
  obtain ⟨window, idle, -, some_⟩ := TcpEffect.probing_iff.mp probing
  have early {due : Bool} (read : seq.reached row.incarnation.timers.persist now = ok due) : due = false := by
    rw [TcpLayerTier1.seq_reached_eq] at read
    exact (Library.ok_inj read).symm.trans (decide_eq_false waits)
  cases (TcpEffect.arm_persist_effect iR iM eR eM row now armed).mp run with
  | outstanding unacked => exact absurd idle unacked
  | cleared_empty _ read none_ =>
    obtain rfl := Library.ok_inj ((conn.Conn.unsent_eq iR iM eR eM row).symm.trans read)
    cases none_.symm.trans some_
  | ecn_hold _ _ _ due => cases early due
  | armed _ _ _ due _ arms delay =>
    obtain ⟨rto⟩ := (TcpEffect.persist_ms_effect iR iM eR eM row _).mp delay
    obtain rfl := Library.ok_inj ((TcpEffect.rto_ms_eq iR iM eR eM row).symm.trans rto)
    exact ⟨_, rfl, .inr ⟨of_decide_eq_true ((Bool.or_eq_true_iff.mp arms).resolve_right (by simp [early due])),
      by simp [TcpEffect.persistMsOf, window]⟩⟩
  | kept _ _ _ _ _ stays => exact ⟨_, rfl, .inl ⟨rfl, of_decide_eq_false (Bool.or_eq_false_iff.mp stays).1⟩⟩

/-- `arm_persist` leaves the timer of a row that probes at `armed`. `hold` leaves it there, or brings it forward, which
it does not in a new millisecond. -/
theorem persist_of_hold_probing {row after : conn.Conn B E} {now : U64}
    (run : output.Conn.hold iR iM eR eM row now = ok after) (probing : TcpEffect.probing row = true)
    (waits : ¬ PersistOver row now) (mss : row.incarnation.agreed.send_mss.val ≤ 65535) :
    ∃ armed, (armed = row.incarnation.timers.persist ∧ row.incarnation.timers.persist ≠ seq.FAR ∨
        row.incarnation.timers.persist = seq.FAR ∧ armed = core.num.U64.saturating_add now (TcpEffect.rtoMs row)) ∧
      after.incarnation.timers.persist.val ≤ armed.val ∧
      min armed.val (now.val + 1) ≤ after.incarnation.timers.persist.val ∧
      (row.incarnation.send_cold.ts_bytes_at.val < row.now.val → after.incarnation.timers.persist = armed) := by
  cases (TcpEffect.hold_effect iR iM eR eM row now after).mp run with
  | @mk self1 room _ armed room_ok settled =>
    rw [TcpEffect.settle_eq] at settled
    obtain rfl := Library.ok_inj settled
    obtain ⟨at_, rfl, arms⟩ := persist_of_arm_probing armed probing waits
    exact ⟨at_, arms, holdTimers_le _ room now, le_holdTimers (TcpEffect.withPersist row at_) room now, fun new =>
      congrArg conn.Timers.persist (holdTimers_whole (row := TcpEffect.withPersist row at_)
        (TcpLayerTopTimersPlan.room_of_new (row := TcpEffect.withPersist row at_) new
          ((TcpEffect.ts_byte_room_effect iR iM eR eM _ room).mp room_ok)) mss)⟩

end TcpLayerTopTimersEmitRow
