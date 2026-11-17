module

public import NetworkSpec

@[expose] public section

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

/-! ## The route by prefix length

The lookup trees find, for each prefix length, the first route of that length
that covers the address, and answer with the deepest length that has one.
`deepest_route` says that is the spec's route. -/

/-- The first route of length `d` that covers `a`. -/
def firstOfLength (l : List Route) (a : Address) (d : Nat) : Option Port :=
  (l.find? (fun r => prefixMatches r.network a && r.network.length == d)).map Route.port

/-- The first route of the longest length up to `d` that has one covering `a`. -/
def deepest (l : List Route) (a : Address) : Nat → Option Port
  | 0 => firstOfLength l a 0
  | d + 1 => (firstOfLength l a (d + 1)).or (deepest l a d)

theorem find?_congr' {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp), find?_congr' p q l (fun y hy => h y (by simp [hy]))]

/-- When every covering route is at most `d` long and one is exactly `d` long,
the longest covering routes are those of length `d`. -/
theorem longest_iff_length (l : List Route) (a : Address) (d : Nat)
    (hall : ∀ r ∈ l, prefixMatches r.network a = true → r.network.length ≤ d)
    (hex : ∃ r ∈ l, prefixMatches r.network a = true ∧ r.network.length = d) :
    ∀ r ∈ l, (prefixMatches r.network a && r.network.length == d) = longest l a r := by
  intro r hr
  obtain ⟨r0, hr0, hm0, hl0⟩ := hex
  cases hc : prefixMatches r.network a with
  | false => simp [longest, hc]
  | true =>
    have hle := hall r hr hc
    apply Bool.eq_iff_iff.mpr
    simp only [longest, hc, Bool.true_and, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
    constructor
    · intro he x hx
      cases hxm : prefixMatches x.network a
      · exact Or.inl rfl
      · exact Or.inr (by have := hall x hx hxm; omega)
    · intro h
      rcases h r0 hr0 with h | h
      · rw [hm0] at h; cases h
      · omega

theorem deepest_longest (l : List Route) (a : Address) :
    ∀ d, (∀ r ∈ l, prefixMatches r.network a = true → r.network.length ≤ d) →
      deepest l a d = (l.find? (longest l a)).map Route.port := by
  intro d
  induction d with
  | zero =>
    intro hall
    by_cases hex : ∃ r ∈ l, prefixMatches r.network a = true ∧ r.network.length = 0
    · simp only [deepest, firstOfLength]
      rw [find?_congr' _ _ l (longest_iff_length l a 0 hall hex)]
    · have h1 : firstOfLength l a 0 = none := by
        simp only [firstOfLength, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true,
          beq_iff_eq, not_and]
        intro r hr hm hl
        exact hex ⟨r, hr, hm, hl⟩
      have h2 : l.find? (longest l a) = none := by
        rw [List.find?_eq_none]
        intro r hr hl
        simp only [longest, Bool.and_eq_true] at hl
        exact hex ⟨r, hr, hl.1, by have := hall r hr hl.1; omega⟩
      simp only [deepest, h1, h2, Option.map_none]
  | succ d ih =>
    intro hall
    by_cases hex : ∃ r ∈ l, prefixMatches r.network a = true ∧ r.network.length = d + 1
    · have heq : firstOfLength l a (d + 1) = (l.find? (longest l a)).map Route.port := by
        simp only [firstOfLength]
        rw [find?_congr' _ _ l (longest_iff_length l a (d + 1) hall hex)]
      have hsome : (firstOfLength l a (d + 1)).isSome := by
        obtain ⟨r, hr, hm, hl⟩ := hex
        simp only [firstOfLength, Option.isSome_map, List.find?_isSome, Bool.and_eq_true,
          beq_iff_eq]
        exact ⟨r, hr, hm, hl⟩
      simp only [deepest]
      rw [← heq]
      cases h : firstOfLength l a (d + 1) with
      | none => rw [h] at hsome; cases hsome
      | some p => rfl
    · have h1 : firstOfLength l a (d + 1) = none := by
        simp only [firstOfLength, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true,
          beq_iff_eq, not_and]
        intro r hr hm hl
        exact hex ⟨r, hr, hm, hl⟩
      simp only [deepest, h1, Option.none_or]
      apply ih
      intro r hr hm
      have := hall r hr hm
      have hne : r.network.length ≠ d + 1 := fun e => hex ⟨r, hr, hm, e⟩
      omega

/-- The deepest covering length, up to the address's width, gives the route. -/
theorem deepest_route (l : List Route) (a : Address) : deepest l a a.width = route l a := by
  rw [route, route_first_longest]
  apply deepest_longest
  intro r _ hm
  simp only [prefixMatches, decide_eq_true_eq] at hm
  exact hm.2.1

/-! ## Prefixes as bits

The trees read addresses as 128-bit values, IPv4 in the top 32 bits, one bit
per step from the first. -/

/-- An address as the trees read it. -/
def alignedOf : Address → Nat
  | .v4 v => v * 2 ^ 96
  | .v6 v => v

/-- `x` and `y` agree on their first `d` bits, of 128. -/
def Agree (x y d : Nat) : Prop := ∀ i < d, x / 2 ^ (127 - i) % 2 = y / 2 ^ (127 - i) % 2

instance (x y d : Nat) : Decidable (Agree x y d) := by unfold Agree; infer_instance

theorem agree_bits (x y : Nat) (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    ∀ d, d ≤ 128 → (Agree x y d ↔ x / 2 ^ (128 - d) = y / 2 ^ (128 - d)) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Agree, Nat.not_lt_zero, false_implies, implies_true, true_iff, Nat.sub_zero]
    rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
  | succ d ih =>
    intro hd
    have key : ∀ z, z / 2 ^ (128 - d) = z / 2 ^ (127 - d) / 2 := by
      intro z
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2
      omega
    rw [show 128 - (d + 1) = 127 - d by omega]
    constructor
    · intro h
      have h1 := (ih (by omega)).mp (fun i hi => h i (by omega))
      have h2 := h d (by omega)
      rw [key, key] at h1
      omega
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact (ih (by omega)).mpr (by rw [key, key, h]) i hi
      · subst hi; rw [h]

/-- For a prefix of `a`'s family and width, bit agreement is the spec's match. -/
theorem agree_prefix (p a : Address) (hp : p.Valid) (ha : a.Valid) (len : Nat)
    (hw : p.width = a.width) (hlen : len ≤ a.width) :
    Agree (alignedOf p) (alignedOf a) len ↔
      p.value / 2 ^ (a.width - len) = a.value / 2 ^ (a.width - len) := by
  cases p with
  | v4 u =>
    cases a with
    | v6 _ => simp [Address.width] at hw
    | v4 v =>
      simp only [Address.Valid, Address.value, Address.width] at hp ha hlen ⊢
      rw [agree_bits _ _ (by simp only [alignedOf]; omega) (by simp only [alignedOf]; omega) len
        (by omega)]
      have hpow : 2 ^ (128 - len) = 2 ^ (32 - len) * 2 ^ 96 := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only [alignedOf, hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 96)]
  | v6 u =>
    cases a with
    | v4 _ => simp [Address.width] at hw
    | v6 v =>
      simp only [Address.Valid, Address.value, Address.width] at hp ha hlen ⊢
      exact agree_bits _ _ hp ha len hlen

#print axioms route_first_longest
#print axioms deepest_route
#print axioms agree_prefix

end NetRouteFacts
