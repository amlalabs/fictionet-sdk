/-! A tuple pattern with more than 4 slots: this file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  obtain ⟨_, _, _, _, x⟩ := h
  exact x
-- error: fragile proof (slots): a pattern with 5 slots (more than 4) of And; read the fields by name

example : a ∧ b ∧ c ∧ d ∧ e → e := by
  rintro ⟨_, _, _, ⟨_, x⟩⟩
  exact x
-- error: fragile proof (slots): a pattern with 5 slots (more than 4); read the fields by name
