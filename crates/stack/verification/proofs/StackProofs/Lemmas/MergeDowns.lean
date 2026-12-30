import LayerJoin.Pair.Merge

/-! # What a pair of layers hands down, one of the two hands down, or it is a packet that neither takes -/

open Aeneas.Std Result fictionet_core
open Machines.Calls

set_option autoImplicit false

namespace StackJoinParts

variable {Bl Ab Ab' Ab₁ Ab₂ Rq Rq' Rq₁ Rq₂ Ur Ur' Ur₁ Ur₂ Rd Rf Q Q' Q₁ Q₂ A A' X₁ X₂ N : Type}

/-- What a layer was told from above, the layer over it handed down. -/
theorem down_of_above {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (linked : LinkedRecords h₁ h₂) {w : Asked Rq Ur Q} (told : .above w ∈ h₁) : ∃ item, .down item ∈ h₂ ∧ item.asked = w := by
  have asked : w ∈ aboves h₁ := List.mem_filterMap.mpr ⟨_, told, rfl⟩
  rw [linked.down] at asked
  obtain ⟨item, inside, is⟩ := List.mem_map.mp asked
  obtain ⟨e, there, same⟩ := List.mem_filterMap.mp inside
  cases e <;> cases same
  exact ⟨item, there, is⟩

/-- What a pair handed down, one of its layers did, or it is a packet that neither takes. -/
theorem Merge.down {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (merge : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {item : Item Rd (layer.PairRefusal Bl Rf)} (there : .down item ∈ H) :
    (∃ b n, item = .refusal (.Neither b) ∧ .below b ∈ H ∧ num.protocol b = ok n ∧ n ≠ n₁) ∨
      ∃ own : Item Rd Rf, item = own.lift .Refused ∧ (.down own ∈ h₁ ∨ .down own ∈ h₂) := by
  induction merge with
  | nil => cases there
  | first _ _ _ _ ih | second _ _ _ _ ih =>
    rcases List.mem_append.mp there with old | new
    · exact (ih old).imp (fun ⟨b, n, is, came, rest⟩ => ⟨b, n, is, List.mem_append_left _ came, rest⟩)
        fun ⟨f, is, down⟩ => ⟨f, is, by simp only [List.mem_append]; tauto⟩
    · obtain ⟨e, inside, is⟩ := List.mem_map.mp new
      cases e <;> simp only [Ev.lift, reduceCtorEq, Ev.down.injEq] at is
      exact .inr ⟨_, is.symm, by simp only [List.mem_append]; tauto⟩
  | neither b n _ known other _ ih =>
    rcases List.mem_append.mp there with old | new
    · exact (ih old).imp_left fun ⟨b, n, is, came, rest⟩ => ⟨b, n, is, List.mem_append_left _ came, rest⟩
    · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or] at new
      cases new
      exact .inl ⟨b, n, rfl, by simp, known, other⟩
  | failed _ _ ih =>
    exact (ih (by simpa using there)).imp (fun ⟨b, n, is, came, rest⟩ => ⟨b, n, is, List.mem_append_left _ came, rest⟩)
      fun ⟨f, is, down⟩ => ⟨f, is, by simp only [List.mem_append]; tauto⟩

end StackJoinParts
