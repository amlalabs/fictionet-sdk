module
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

/-- The first layer took nothing when no record offered to the pair has its number. -/
theorem Merge.belows_first_nil
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    (others : ∀ b ∈ arrivals H, num.protocol b ≠ ok n₁) : belows h₁ = [] := by
  have none_ : arrivals h₁ = [] := by
    rw [m.arrivals_first, List.filter_eq_nil_iff]
    exact fun b here => by simp [others b here]
  refine List.eq_nil_iff_forall_not_mem.mpr fun b here => ?_
  obtain ⟨e, there, same⟩ := List.mem_filterMap.mp here
  have offered : b ∈ arrivals h₁ :=
    List.mem_filterMap.mpr ⟨e, there, by cases e <;> simp_all [Ev.asBelow, Ev.asArrival]⟩
  simp [none_] at offered

private theorem ups_lift {Ab Ab' Rq Rq' Ur Ur' Rf' Q Q' A A' : Type} (fa : Ab → Ab') (fr : Rq → Rq')
    (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    ups (es.map (Ev.lift fa fr fu ff fq fx)) = (ups es).map (Told.lift fa fx) := by
  rw [ups, List.filterMap_map, ups, List.map_filterMap]
  exact congrArg (List.filterMap · es) (funext fun e => by cases e <;> rfl)

/-- When a pair handed up only what its second layer reported, the first layer handed nothing up and the second
just that. -/
theorem Merge.ups_second {l : List Ab₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    (told : ups H = l.map fun y => .record (.Second y)) : ups h₁ = [] ∧ ups h₂ = l.map .record := by
  induction m generalizing l with
  | nil => cases l with
    | nil => exact ⟨rfl, rfl⟩
    | cons => cases told
  | first es _ _ _ ih =>
    rw [ups_append, ups_lift, List.append_eq_map_iff] at told
    obtain ⟨l₁, l₂, rfl, before, here⟩ := told
    obtain ⟨one, two⟩ := ih before.symm
    have none_ : ups es = [] ∧ l₂ = [] := by
      cases l₂ with
      | nil => exact ⟨List.map_eq_nil_iff.mp here.symm, rfl⟩
      | cons => cases first : ups es with
        | nil => simp [first] at here
        | cons t => cases t <;> simp [first, Told.lift] at here
    simp [one, two, none_]
  | second es _ _ _ ih =>
    rw [ups_append, ups_lift, List.append_eq_map_iff] at told
    obtain ⟨l₁, l₂, rfl, before, here⟩ := told
    obtain ⟨one, two⟩ := ih before.symm
    have same_ : ups es = l₂.map .record := by
      refine List.map_injective_iff.mpr (fun a b eq => ?_) (here.symm.trans (by rw [List.map_map]; rfl))
      cases a <;> cases b <;> simp_all [Told.lift]
    exact ⟨one, by rw [ups_append, two, same_, List.map_append]⟩
  | neither _ _ _ _ _ _ ih | failed _ _ ih =>
    simpa using ih (by simpa [ups, Ev.asUp, List.filterMap_cons] using told)

/-- Neither layer handed anything up when the pair did not. -/
theorem Merge.ups_nil
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    (silent : ups H = []) : ups h₁ = [] ∧ ups h₂ = [] :=
  m.ups_second (l := []) silent

end Calls
end Machines
