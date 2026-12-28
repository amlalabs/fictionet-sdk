import Ip.Spec.Routing

/-! # A table of routes has a longest live route for a destination, or no live one -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

/-- Among finitely many things with a property, one has the greatest size. -/
theorem exists_longest {α : Type} (size : α → Nat) (P : α → Prop) (rows : List α) :
    (∀ r ∈ rows, ¬ P r) ∨ ∃ r ∈ rows, P r ∧ ∀ r' ∈ rows, P r' → size r' ≤ size r := by
  induction rows with
  | nil => exact .inl (fun _ h => by cases h)
  | cons r rows ih =>
    by_cases hr : P r
    · refine .inr ?_
      rcases ih with none_ | ⟨best, mem, holds, most⟩
      · refine ⟨r, List.mem_cons_self .., hr, fun r' h' p' => ?_⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact Nat.le_refl _
        · exact absurd p' (none_ r' h')
      · by_cases le : size r ≤ size best
        · refine ⟨best, List.mem_cons_of_mem _ mem, holds, fun r' h' p' => ?_⟩
          rcases List.mem_cons.mp h' with rfl | h'
          · exact le
          · exact most r' h' p'
        · refine ⟨r, List.mem_cons_self .., hr, fun r' h' p' => ?_⟩
          rcases List.mem_cons.mp h' with rfl | h'
          · exact Nat.le_refl _
          · exact Nat.le_trans (most r' h' p') (Nat.le_of_lt (Nat.lt_of_not_le le))
    · rcases ih with none_ | ⟨best, mem, holds, most⟩
      · refine .inl fun r' h' => ?_
        rcases List.mem_cons.mp h' with rfl | h'
        · exact hr
        · exact none_ r' h'
      · refine .inr ⟨best, List.mem_cons_of_mem _ mem, holds, fun r' h' p' => ?_⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact absurd p' hr
        · exact most r' h' p'

theorem longestPrefixRoute4_exists (rows : List StaticRoute4) (d : BitVec 32) (now : Nat) :
    ∃ gw, LongestPrefixRoute4 rows d now gw := by
  rcases exists_longest (·.prefixLen) (routeMatches4 now d) rows with none_ | ⟨r, mem, holds, most⟩
  · exact ⟨none, none_⟩
  · exact ⟨some r.gateway, r, mem, holds, rfl, most⟩

theorem longestPrefixRoute6_exists (rows : List StaticRoute6) (d : BitVec 128) (now : Nat) :
    ∃ gw, LongestPrefixRoute6 rows d now gw := by
  rcases exists_longest (·.prefixLen) (routeMatches6 now d) rows with none_ | ⟨r, mem, holds, most⟩
  · exact ⟨none, none_⟩
  · exact ⟨some r.gateway, r, mem, holds, rfl, most⟩

end IpLayerTop
