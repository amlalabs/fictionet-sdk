/-! One hypothesis taken apart one binder at a time with `cases … with |
intro x h` or `intro ⟨x, h⟩`, then read by numeric projections: this file
must fail to build. -/

variable (a b c d e : Prop)

example (h : ∃ _n _m : Nat, a ∧ b ∧ c) : c := by
  cases h with
  | intro _ h =>
    cases h with
    | intro _ h => exact h.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 3 steps (more than 4); read the fields by name

example (h : ∃ _n : Nat, a ∧ b ∧ c ∧ d) : d := by
  cases h with
  | intro _ hx =>
    have _ha := hx.1
    have _hb := hx.2.1
    have _hc := hx.2.2.1
    exact hx.2.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 5 steps (more than 4); read the fields by name

example : (∃ _n : Nat, a ∧ b ∧ c ∧ d) → d := by
  intro ⟨_, hx⟩
  have _hc := hx.2.2.1
  exact hx.2.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 3 steps (more than 4); read the fields by name

structure Six where
  (f1 f2 f3 f4 f5 f6 : Nat)

example (s : Six) : Nat := by
  cases s with
  | mk _ _ _ _ _ x => exact x
-- error: fragile proof (slots): a hypothesis read by position in 6 slots in 1 step (more than 4); read the fields by name
