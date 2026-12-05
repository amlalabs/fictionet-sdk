/-! One hypothesis read by position across `simp … at h` and `rw … at h`:
the new `h` goes on the old one's chain. This file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ id (c ∧ d ∧ e)) : e := by
  obtain ⟨_, _, h⟩ := h
  simp only [id] at h
  obtain ⟨_, _, x⟩ := h
  exact x
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4) of And; read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) (q : e = (e ∧ True)) : e := by
  obtain ⟨_, _, h⟩ := h
  rw [q] at h
  exact h.2.2.1
-- error: fragile proof (slots): a hypothesis read by position in 6 slots in 2 steps (more than 4) of And; read the fields by name
