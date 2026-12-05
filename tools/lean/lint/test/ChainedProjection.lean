/-! One hypothesis read by position through patterns and numeric
projections: this file must fail to build. -/

variable (a b c d e : Prop)

example : (∃ _i _j _k : Nat, a ∧ b) → b := by
  rintro ⟨_, _, _, hrest⟩
  exact hrest.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of Exists; read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  have r := h.2.2
  exact r.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of And; read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  obtain ⟨_, _, r⟩ := h
  exact r.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of And; read the fields by name
