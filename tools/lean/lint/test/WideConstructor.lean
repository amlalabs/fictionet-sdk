/-! An anonymous constructor with more than 4 slots: this file must fail to build. -/

variable (a b c d e : Prop)

example (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : a ∧ b ∧ c ∧ d ∧ e :=
  ⟨ha, hb, ⟨hc, hd, he⟩⟩
-- error: fragile proof (slots): an anonymous constructor with 5 slots (more than 4) of And; build it with named fields
