/-! An `∧` read by its fields' positions through named projections
(`h.right.left`, `And.left`, `And.right`): this file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := h.right.right.right.right
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 1 step (more than 4); read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) : d := And.left (And.right (And.right (And.right h)))
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 4 steps (more than 4); read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) : d ∧ c := by
  have hd := h.right.right.right.left
  exact ⟨hd, h.2.2.1⟩
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4); read the fields by name

example (h : ∃ _n : Nat, a ∧ b ∧ c ∧ d) : d := by
  obtain ⟨_, hx⟩ := h
  exact hx.right.right.right
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4) of Exists; read the fields by name
