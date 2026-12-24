module
public import LayerJoin.FromBelow
public import LayerJoin.Pair.Merge
@[expose] public section

/-! # A layer of a pair that heard nothing

What a pair took from below and handed up says what each of its layers did. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type}
variable {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}

/-- The first layer took nothing when no record of the pair has its number. -/
theorem Merge.belows_first_nil
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    (others : FromBelow (fun b => num.protocol b ≠ ok n₁) H) : belows h₁ = [] := by
  have none_ : arrivals h₁ = [] := by
    rw [m.arrivals_first, List.filter_eq_nil_iff]
    intro b here
    obtain ⟨e, there, same⟩ := List.mem_filterMap.mp here
    have other := others e there
    cases e <;> simp_all [Ev.asArrival, belowOk]
  refine List.eq_nil_iff_forall_not_mem.mpr fun b here => ?_
  obtain ⟨e, there, same⟩ := List.mem_filterMap.mp here
  have offered : b ∈ arrivals h₁ :=
    List.mem_filterMap.mpr ⟨e, there, by cases e <;> simp_all [Ev.asBelow, Ev.asArrival]⟩
  simp [none_] at offered

/-- Neither layer handed anything up when the pair did not. -/
theorem Merge.ups_nil
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    (silent : ups H = []) : ups h₁ = [] ∧ ups h₂ = [] := by
  have lifted {Ab Ab' Rq Rq' Ur Ur' Rf Rf' Q Q' A A' : Type} (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur')
      (ff : Rf → Rf') (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
      (none_ : ups (es.map (Ev.lift fa fr fu ff fq fx)) = []) : ups es = [] := by
    induction es with
    | nil => rfl
    | cons e es ih => cases e <;> simp_all [Ev.lift, Ev.asUp]
  induction m with
  | nil => exact ⟨rfl, rfl⟩
  | first es _ _ _ ih =>
    rw [ups_append, List.append_eq_nil_iff] at silent
    exact ⟨by rw [ups_append, (ih silent.1).1, lifted _ _ _ _ _ _ es silent.2]; rfl, (ih silent.1).2⟩
  | second es _ _ _ ih =>
    rw [ups_append, List.append_eq_nil_iff] at silent
    exact ⟨(ih silent.1).1, by rw [ups_append, (ih silent.1).2, lifted _ _ _ _ _ _ es silent.2]; rfl⟩
  | neither _ _ _ _ _ _ ih | failed _ _ ih =>
    rw [ups_append, List.append_eq_nil_iff] at silent
    simpa using ih silent.1

end Calls
end Machines

#print axioms Machines.Calls.Merge.belows_first_nil
#print axioms Machines.Calls.Merge.ups_nil
