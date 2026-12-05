/-! `Exists.intro` wrapping an anonymous constructor: one goal built by
position in more than 4 slots. This file must fail to build. -/

variable (a b c d : Prop)

example (ha : a) (hb : b) (hc : c) (hd : d) : ∃ _n : Nat, a ∧ b ∧ c ∧ d :=
  Exists.intro 0 ⟨ha, hb, hc, hd⟩
-- error: fragile proof (slots): a goal built by position in 5 slots across 2 constructors (more than 4) of Exists; build it with named fields

example (ha : a) (hb : b) (hc : c) : ∃ _n _m : Nat, a ∧ b ∧ c :=
  Exists.intro 0 (Exists.intro 1 ⟨ha, hb, hc⟩)
-- error: fragile proof (slots): a goal built by position in 5 slots across 3 constructors (more than 4) of Exists; build it with named fields

example (ha : a) (hb : b) (hc : c) (hd : d) : ∃ _n : Nat, a ∧ b ∧ c ∧ d := by
  refine Exists.intro 0 ?_
  exact ⟨ha, hb, hc, hd⟩
-- error: fragile proof (slots): a goal built by position in 5 slots across 2 constructors (more than 4) of Exists; build it with named fields
