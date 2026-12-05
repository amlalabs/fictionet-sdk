/-! One hypothesis read by position through a chain of small patterns: this
file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h⟩ := h
  obtain ⟨_, x⟩ := h
  exact x
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 4 patterns and projections (more than 4) of And; read the fields by name

example (p : Nat → Prop) (h : ∀ _n : Nat, ∃ k _m : Nat, p k ∧ a ∧ b) : a := by
  obtain ⟨_, _, h1⟩ := h 0
  obtain ⟨_, ha, _⟩ := h1
  exact ha
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of Exists; read the fields by name

example : (∃ _i _j _k : Nat, a ∧ b) → b := by
  rintro ⟨_, _, _, hrest⟩
  rcases hrest with ⟨_, hb⟩
  exact hb
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of Exists; read the fields by name
