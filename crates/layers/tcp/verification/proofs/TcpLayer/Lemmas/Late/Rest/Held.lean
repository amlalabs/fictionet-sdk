import TcpLayer.Lemmas.Late.Rest.Kept
import TcpLayer.Lemmas.Timers.OfferRow.HeldWaits

/-! # A row the planner holds keeps the time its text waits from

`hold` changes only the persist timer and the wake time (`hold_shape`), and with no octet of this millisecond left it
sets the persist timer no later than the next one (`hold_spent`), but not in a closed window. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopInv TcpLayerTopTimersOfferRow

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

private theorem arm_shape (run : output.Conn.arm_persist iR iM eR eM row now = ok out) :
    ∃ persist, out = withPersist row persist := by
  cases (arm_persist_effect iR iM eR eM row now out).mp run <;> exact ⟨_, rfl⟩

private theorem holdTimers_shape (room : U64) :
    ∃ persist, holdTimers row room now = { row.incarnation.timers with persist } := by
  rcases holdTimers_cases row room now with same | ⟨next, -⟩
  · exact ⟨_, same⟩
  · exact ⟨_, next⟩

private theorem hold_shape (run : output.Conn.hold iR iM eR eM row now = ok out) :
    ∃ persist wake, out = { row with incarnation.timers := { row.incarnation.timers with persist, wake } } := by
  cases (hold_effect iR iM eR eM row now out).mp run with
  | @mk _ room _ arm _ settle =>
    obtain ⟨_, rfl⟩ := arm_shape arm
    obtain ⟨persist, shaped⟩ := holdTimers_shape (row := withPersist row _) (now := now) room
    rw [settle_eq, shaped] at settle
    obtain rfl := Library.ok_inj settle
    exact ⟨persist, _, rfl⟩

private theorem hold_spent (run : output.Conn.hold iR iM eR eM row now = ok out)
    (spent : TcpLayerTopTimersPlan.StampSpent row) : out.incarnation.timers.persist.val ≤ now.val + 1 := by
  cases (hold_effect iR iM eR eM row now out).mp run with
  | @mk _ room _ arm left_ settle =>
    obtain ⟨persist, rfl⟩ := arm_shape arm
    have on := spent.full.1
    have none_ : TcpLayerTopTimersPlan.StampSpent (withPersist row persist) := spent.of_same rfl rfl rfl rfl
    obtain rfl : room = 0#u64 := ((ts_byte_room_effect iR iM eR eM _ room).mp left_).det none_
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    have next : (core.num.U64.saturating_add now 1#u64).val ≤ now.val + 1 :=
      (Library.u64_saturating_add_val _ _).trans_le (Nat.min_le_right _ _)
    change (holdTimers _ _ _).persist.val ≤ _
    simp only [holdTimers, on, decide_true, Bool.true_or, Bool.and_true, ↓reduceIte]
    split
    · exact next
    · rename_i late
      exact (Nat.le_of_not_lt late).trans next

/-- **`hold` keeps the time text waits from.** -/
theorem RestKept.of_hold {law : PoolProofs.Lawful eR eM} (clock : TextRests row → now.val ≤ row.now.val)
    (resumed : output.Conn.resume_wait iR iM eR eM row = ok row)
    (held : output.Conn.plan iR iM eR eM row = ok .Held)
    (run : output.Conn.hold iR iM eR eM { row with owes := false } now = ok out) : RestKept law row out := by
  obtain ⟨persist, wake, rfl⟩ := hold_shape run
  have frame : RestFrame row { row with owes := false, incarnation.timers := { row.incarnation.timers with persist, wake } } := {}
  intro rests
  have old := frame.rests rests
  have time := clock old
  refine ⟨old, fun since counts => frame.counts counts old.window ?_⟩
  have idle : IdleWaits row :=
    { acked := old.acked, una := old.una, next := old.next, waits := .inl old.text, notFast := counts.not_fast
      cwndPos := counts.cwnd_pos, mssPos := counts.mss_pos, initial := counts.initial }
  have holds : HeldRun iR iM eR eM row persist :=
    { resumed
      left_ := (TcpLayerTopTimersEmitRow.persistLeft_of_hold run old.una.symm idle.toWaits).imp id
        (.imp_left fun over => ⟨over.1.trans time, over.2⟩)
      spent := fun spent => (hold_spent run (spent.of_same rfl rfl rfl rfl)).trans (Nat.add_le_add_right time 1)
      due := fun probe => TcpLayerTopTimersPlan.held_due probe law counts.sack counts.mss counts.retry_end held
      fits := fun goes => TcpLayerTopTimersPlan.passed_fits goes law counts.sack counts.mss counts.retry_end .held held }
  exact holds.text idle old.window counts.unprobed counts.unowed old.text counts.counted counts.una_since counts.waits

end TcpLayerLate
