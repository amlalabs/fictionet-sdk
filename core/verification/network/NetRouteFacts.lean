import NetworkSpec

/-! # Facts about the spec's route

Spec-only facts, importing no translation. `NetworkSpec.route` folds
`prefer` over the routes; `route_first_longest` says what that fold picks:
the first route, in configured order, among those that cover the address
with the longest prefix. The lookup trees answer in those terms.
-/

namespace NetRouteFacts

open NetworkSpec

/-- `r` covers `a` with a prefix no matching route in `l` beats. -/
def longest (l : List Route) (a : Address) (r : Route) : Bool :=
  prefixMatches r.network a &&
    l.all (fun r' => !prefixMatches r'.network a || decide (r'.network.length ≤ r.network.length))

theorem find?_stronger {α : Type} (q q' : α → Bool) (r : α) :
    ∀ l : List α, l.find? q = some r → (∀ x, q' x = true → q x = true) → q' r = true →
      l.find? q' = some r := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h hq hr
    simp only [List.find?_cons] at h ⊢
    cases hx : q x with
    | true =>
      simp only [hx] at h
      cases h
      simp [hr]
    | false =>
      simp only [hx] at h
      have : q' x = false := by
        cases h' : q' x
        · rfl
        · exact absurd (hq x h') (by simp [hx])
      simp only [this]
      exact ih h hq hr

theorem find?_none_of {α : Type} (q : α → Bool) (l : List α) (h : ∀ x ∈ l, q x = false) :
    l.find? q = none := by
  rw [List.find?_eq_none]; intro x hx; simp [h x hx]

/-- Induction from the end of a list. -/
theorem rev_ind {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l b, P l → P (l ++ [b])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = m
  induction m with
  | nil => exact nil
  | cons b m ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- When a route covers `a`, one covers it with a longest prefix. -/
theorem exists_longest (a : Address) :
    ∀ l : List Route, (∃ x ∈ l, prefixMatches x.network a = true) →
      ∃ r ∈ l, longest l a r = true := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro ⟨x, hx, hm⟩
    have hall : ∀ r, longest (y :: l) a r = true ↔
        (prefixMatches r.network a = true ∧
          (prefixMatches y.network a = true → y.network.length ≤ r.network.length) ∧
          ∀ r' ∈ l, prefixMatches r'.network a = true → r'.network.length ≤ r.network.length) := by
      intro r
      simp only [longest, Bool.and_eq_true, List.all_cons, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun hy => ?_, fun r' hr' hm' => ?_⟩
        · rcases h2 with h2 | h2
          · simp [hy] at h2
          · exact h2
        · rcases h3 r' hr' with h | h
          · simp [hm'] at h
          · exact h
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, fun r' hr' => ?_⟩
        · cases hy : prefixMatches y.network a
          · simp
          · exact Or.inr (h2 hy)
        · cases hm' : prefixMatches r'.network a
          · simp
          · exact Or.inr (h3 r' hr' hm')
    by_cases hl : ∃ x ∈ l, prefixMatches x.network a = true
    · obtain ⟨r, hr, hlr⟩ := ih hl
      simp only [longest, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hlr
      obtain ⟨hrm, hrall⟩ := hlr
      have hrall' : ∀ r' ∈ l, prefixMatches r'.network a = true →
          r'.network.length ≤ r.network.length := by
        intro r' hr' hm'
        rcases hrall r' hr' with h | h
        · simp [hm'] at h
        · exact h
      by_cases hy : prefixMatches y.network a = true ∧ r.network.length < y.network.length
      · refine ⟨y, by simp, (hall y).mpr ⟨hy.1, fun _ => Nat.le_refl _, fun r' hr' hm' => ?_⟩⟩
        have := hrall' r' hr' hm'; omega
      · refine ⟨r, by simp [hr], (hall r).mpr ⟨hrm, fun h => ?_, hrall'⟩⟩
        exact Nat.not_lt.mp (fun hc => hy ⟨h, hc⟩)
    · have hym : prefixMatches y.network a = true := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hm
        · exact absurd ⟨x, hx, hm⟩ hl
      refine ⟨y, by simp, (hall y).mpr ⟨hym, fun _ => Nat.le_refl _, fun r' hr' hm' => ?_⟩⟩
      exact absurd ⟨r', hr', hm'⟩ hl

/-- The fold picks the first longest covering route. -/
theorem route_first_longest (a : Address) (l : List Route) :
    l.foldl (prefer a) none = l.find? (longest l a) := by
  induction l using rev_ind with
  | nil => rfl
  | snoc l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [prefer]
    cases hb : prefixMatches b.network a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.find?_append]
      have hbl : longest (l ++ [b]) a b = false := by simp [longest, hb]
      have heq : ∀ x, longest (l ++ [b]) a x = longest l a x := by
        intro x; simp [longest, hb]
      simp only [List.find?_singleton, hbl, Bool.false_eq_true, ↓reduceIte, Option.or_none]
      congr 1; funext x; exact (heq x).symm
    | true =>
      simp only [↓reduceIte]
      cases hf : l.find? (longest l a) with
      | none =>
        have hnone : ∀ x ∈ l, prefixMatches x.network a = false := by
          intro x hx
          cases hm : prefixMatches x.network a
          · rfl
          · exfalso
            obtain ⟨r, hr, hl⟩ := exists_longest a l ⟨x, hx, hm⟩
            rw [List.find?_eq_none] at hf
            exact absurd hl (by simp [hf r hr])
        rw [List.find?_append, find?_none_of _ l (fun x hx => by simp [longest, hnone x hx])]
        have hbl : longest (l ++ [b]) a b = true := by
          simp only [longest, hb, Bool.true_and, List.all_eq_true]
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · simp [hnone x hx]
          · simp
        simp [hbl]
      | some r =>
        have hr := List.find?_some hf
        have hrl := List.mem_of_find?_eq_some hf
        simp only [longest, Bool.and_eq_true, List.all_eq_true] at hr
        obtain ⟨hrm, hrall⟩ := hr
        by_cases hlt : r.network.length < b.network.length
        · simp only [hlt, ↓reduceIte]
          rw [List.find?_append]
          have hl0 : l.find? (longest (l ++ [b]) a) = none := by
            apply find?_none_of
            intro x hx
            cases hm : prefixMatches x.network a
            · simp [longest, hm]
            · have hle := hrall x hx
              simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hle
              simp only [longest, hm, Bool.true_and, List.all_eq_false]
              exact ⟨b, by simp, by simp [hb]; omega⟩
          have hbl : longest (l ++ [b]) a b = true := by
            simp only [longest, hb, Bool.true_and, List.all_eq_true]
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · cases hm : prefixMatches x.network a
              · simp
              · have hle := hrall x hx
                simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hle
                simp; omega
            · simp
          simp [hl0, hbl]
        · simp only [hlt, ↓reduceIte]
          rw [List.find?_append]
          have hs : l.find? (longest (l ++ [b]) a) = some r := by
            apply find?_stronger (longest l a) _ r l hf
            · intro x hx
              simp only [longest, Bool.and_eq_true, List.all_eq_true, List.mem_append,
                List.mem_singleton] at hx ⊢
              exact ⟨hx.1, fun y hy => hx.2 y (Or.inl hy)⟩
            · simp only [longest, Bool.and_eq_true, List.all_eq_true, List.mem_append,
                List.mem_singleton]
              refine ⟨hrm, fun y hy => ?_⟩
              rcases hy with hy | rfl
              · exact hrall y hy
              · simp [hb]; omega
          simp [hs]

#print axioms route_first_longest

end NetRouteFacts
