import RfcRefines

/-! # Runs of a log taken apart and put together

`Rfc.Runs` adds one event at the end. These read a run of `l ++ xs` as a run
of `l` and a run of `xs` from where it ends, and back. -/

set_option autoImplicit false

open Machines

namespace Link
namespace Calls
namespace Logs

/-- A run of `xs ++ [e]` is a run of `xs` and a step of `e`. -/
theorem runs_last {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {xs : List E} {e : E}
    {q' : Q} (h : Rfc.Runs init step (xs ++ [e]) q') : ∃ q, Rfc.Runs init step xs q ∧ step q e q' := by
  generalize hL : xs ++ [e] = L at h
  cases h with
  | nil _ => simp at hL
  | snoc r s =>
    rename_i log qm e'
    obtain ⟨rfl, he⟩ := List.append_inj' hL rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨qm, r, s⟩

/-- A run of the empty log ends where it starts. -/
theorem runs_nil {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (h : Rfc.Runs init step ([] : List E) q) : init q := by
  generalize hL : ([] : List E) = L at h
  cases h with
  | nil h0 => exact h0
  | snoc _ _ => simp at hL

/-- A run of `l`, then a run of `xs` from where it ends, is a run of
`l ++ xs`. -/
theorem runs_append {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {l : List E} {q : Q}
    (hl : Rfc.Runs init step l q) : ∀ {xs : List E} {q' : Q},
      Rfc.Runs (fun x => x = q) step xs q' → Rfc.Runs init step (l ++ xs) q' := by
  intro xs q' h
  induction h with
  | nil h0 => subst h0; simpa using hl
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s

/-- A run of `l ++ xs` is a run of `l` and a run of `xs` from where it ends. -/
theorem runs_split {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {l : List E} :
    ∀ {xs : List E} {q' : Q}, Rfc.Runs init step (l ++ xs) q' →
      ∃ q, Rfc.Runs init step l q ∧ Rfc.Runs (fun x => x = q) step xs q' := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro q' h; simp only [List.append_nil] at h; exact ⟨q', h, .nil rfl⟩
  | append_singleton xs e ih =>
    intro q' h
    rw [← List.append_assoc] at h
    obtain ⟨qm, r, s⟩ := runs_last h
    obtain ⟨q, hl, hx⟩ := ih r
    exact ⟨q, hl, .snoc hx s⟩

end Logs
end Calls
end Link
