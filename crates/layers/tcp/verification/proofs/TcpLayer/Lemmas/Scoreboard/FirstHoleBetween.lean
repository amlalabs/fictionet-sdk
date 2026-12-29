import Library
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Min64

/-! # Where `Runs::first_hole` answers, on any table of runs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerScoreboard

private theorem first_hole_loop_between {rows : Slice assemble.Run} {len : Usize} {top : U64}
    {state : U64 × Usize} {out : U64 × U64} (run : FirstHoleLoopRun rows len top state out)
    (below : state.1.val < top.val) :
    state.1.val ≤ out.1.val ∧ out.1.val ≤ top.val ∧ (len.val = 0 → out.1 = state.1) := by
  induction run with
  | done stop =>
    cases stop with
    | past | gap => exact ⟨Nat.le_refl _, Nat.le_of_lt below, fun _ => rfl⟩
    | covered some_ => exact ⟨Nat.le_of_lt below, Nat.le_refl _, fun none_ => by scalar_tac⟩
  | step next _ ih =>
    cases next with
    | skip => exact ih below
    | advance some_ _ reaches _ under =>
      have := ih (by scalar_tac)
      exact ⟨by scalar_tac, this.2.1, fun none_ => by scalar_tac⟩

/-- The first octet not held lies from `from_` on, at most at `top`; with no runs it is `from_`. -/
theorem runs_first_hole_between {E : Type _} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {runs : assemble.Runs E} {from_ top first last : U64}
    (run : assemble.Runs.first_hole eR eM runs from_ top = ok (first, last)) :
    from_.val ≤ first.val ∧ first.val ≤ max from_.val top.val ∧ (runs.len.val = 0 → first = from_) := by
  obtain ⟨-, hole⟩ := (runs_first_hole_effect eR eM runs from_ top _).mp run
  cases (first_hole_effect _ _ _ _ _).mp hole with
  | empty => exact ⟨Nat.le_refl _, Nat.le_max_left _ _, fun _ => rfl⟩
  | scan below loop =>
    have below : from_.val < top.val := by scalar_tac
    exact (first_hole_loop_between loop below).imp_right (.imp_left (·.trans (Nat.le_max_right _ _)))

end TcpLayerScoreboard
