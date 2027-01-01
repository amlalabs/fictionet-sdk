module
public import FictionetCore
public import Machine
import all FictionetCore.Groups.Time_due
import all FictionetCore.Groups.Time_earliest
@[expose] public section

/-! How wakes combine (`Time::due` and `Time::earliest` in `crates/base/core/src/lib.rs`):
the translated functions are `Machine.lean`'s `Due` and `earliest`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

theorem due_spec (w : Option Time) (now : Time) :
    ∃ r, Time.due w now = ok r ∧ (r = true ↔ Due (w.map (·.micros)) now.micros) := by
  cases w with
  | none => exact ⟨false, rfl, by simp [Due]⟩
  | some t => exact ⟨_, rfl, by simp [Due]⟩

theorem earliest_spec (a b : Option Time) :
    ∃ r, Time.earliest a b = ok r ∧ r.map (·.micros) = earliest (a.map (·.micros)) (b.map (·.micros)) := by
  cases a with
  | none => exact ⟨b, rfl, rfl⟩
  | some x =>
    cases b with
    | none => exact ⟨some x, rfl, rfl⟩
    | some y => by_cases h : x.micros ≤ y.micros <;> simp [Time.earliest, earliest, h]

#print axioms due_spec
#print axioms earliest_spec

end Machines
