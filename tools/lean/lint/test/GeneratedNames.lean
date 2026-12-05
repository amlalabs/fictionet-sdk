/-! Generated names (`_hrNNNN`) carrying one positional read from pattern to
pattern: this file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  obtain ⟨_, _, _hr0001⟩ := h
  obtain ⟨_, _, _hr0002⟩ := _hr0001
  exact _hr0002
-- error: fragile proof (slots): a hypothesis read by position in 5 slots across 2 patterns and projections (more than 4) of And; read the fields by name
