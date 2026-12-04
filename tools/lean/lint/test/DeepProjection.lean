/-! A projection chain longer than 3: this file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : d := h.2.2.2.1
-- error: fragile proof (projection): a projection chain of 4 (longer than 3) into And; make it a structure and read the field by name
