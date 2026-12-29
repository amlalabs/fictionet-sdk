import TcpLayer.Effect.Output.NextMss
import TcpLayer.Lemmas.Segment.Out.NativeBounds

/-! # The size of a segment that ends where reported text begins

`next_mss` cuts a segment at the next run of the scoreboard. What is left is never empty: a hole that begins at or
after SND.NXT ends after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect (FirstHoleLoopRun lesser_val sub0_val)

set_option autoImplicit false

namespace TcpLayerSegmentOut

/-- Asked below `mx`, `first_hole` answers an end above the place it was asked from. -/
private theorem first_hole_loop_end {rows : Slice assemble.Run} {len : Usize} {mx : U64} {at_ : U64 × Usize}
    {hole : U64 × U64} (run : FirstHoleLoopRun rows len mx at_ hole) (below : at_.1.val < mx.val) :
    at_.1.val < hole.2.val := by
  induction run with
  | done stop =>
    cases stop with
    | past | covered => exact below
    | gap _ _ _ ahead clamped =>
      have := TcpEffect.min64_val clamped
      dsimp only at below ⊢
      scalar_tac
  | step next _ ih =>
    cases next with
    | skip => exact ih below
    | advance _ _ reaches _ underMax =>
      have reaches := Nat.not_le.mp reaches
      exact reaches.trans (ih (Nat.not_le.mp underMax))

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {mss : U64}

/-- A segment cut at reported text is no longer than a whole one, and not empty. -/
theorem next_mss_cut (run : output.Conn.next_mss iR iM eR eM row = ok mss) :
    ∃ whole, output.Conn.data_mss_cold iR iM eR eM row = ok whole ∧ mss.val ≤ whole.val ∧
      (0 < whole.val → 0 < mss.val) := by
  cases (TcpEffect.next_mss_effect iR iM eR eM row mss).mp run with
  | whole mss_ok => exact ⟨_, mss_ok, le_rfl, id⟩
  | @cut whole start holeEnd room mss_ok hole_ok run_ahead room_ok =>
    refine ⟨whole, mss_ok, by rw [lesser_val]; omega, fun positive => ?_⟩
    have ahead : row.incarnation.send.next.val < holeEnd.val := by
      obtain ⟨_, hole⟩ := (TcpEffect.runs_first_hole_effect eR eM _ _ _ _).mp hole_ok
      cases (TcpEffect.first_hole_effect _ _ _ _ _).mp hole with
      | empty past => exact absurd run_ahead (Nat.not_lt.mpr past)
      | scan below loop => exact first_hole_loop_end loop (Nat.not_le.mp below)
    have := sub0_val room_ok
    rw [lesser_val]
    omega

theorem next_mss_le (run : output.Conn.next_mss iR iM eR eM row = ok mss) :
    mss.val ≤ row.incarnation.agreed.send_mss.val := by
  obtain ⟨whole, cold, le, -⟩ := next_mss_cut run
  exact le.trans (data_mss_cold_le iR iM eR eM row whole cold)

end TcpLayerSegmentOut
