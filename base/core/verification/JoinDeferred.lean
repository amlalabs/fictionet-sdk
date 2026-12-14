module
public import FictionetCore
public import LayerJoin
@[expose] public section

/-! # A pair keeps its layers' deferrals

What crossed a pair is a merge of what crossed its two layers (`Merge`),
each item lifted to the pair's types (`Ev.lift`), deferrals included. So
every deferral either layer logged is in what crossed the pair
(`Merge.deferreds_first`, `Merge.deferreds_second`): the pair needs no
clause of its own for it, as a chain does (`ChainInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Lift

variable {Bl Ab Rq Ur Rd Rf Q A N Ab' Rq' Ur' Rf' Q' A' : Type}

/-- Lifting what crossed a layer to a pair's types keeps its deferrals. -/
@[simp] theorem deferreds_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    deferreds (es.map (Ev.lift fa fr fu ff fq fx)) = deferreds es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

end Lift

section Merge

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type}

/-- Every deferral the pair's first layer logged is in what crossed the
pair. -/
theorem Merge.deferreds_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    deferreds h₁ ⊆ deferreds H := by
  induction m with
  | nil => exact List.Subset.refl _
  | first es _ _ _ ih => exact deferreds_grow ih (by intro x hx; simpa using hx)
  | second es _ _ _ ih => exact deferreds_grow_right ih
  | neither b n _ _ _ _ ih => exact deferreds_grow_right ih
  | failed t _ ih => exact deferreds_grow ih (by intro x hx; simpa using hx)

/-- Every deferral the pair's second layer logged is in what crossed the
pair. -/
theorem Merge.deferreds_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    deferreds h₂ ⊆ deferreds H := by
  induction m with
  | nil => exact List.Subset.refl _
  | first es _ _ _ ih => exact deferreds_grow_right ih
  | second es _ _ _ ih => exact deferreds_grow ih (by intro x hx; simpa using hx)
  | neither b n _ _ _ _ ih => exact deferreds_grow_right ih
  | failed t _ ih => exact deferreds_grow ih (by intro x hx; simpa using hx)

end Merge


end Calls
end Machines
