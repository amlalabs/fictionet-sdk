/-! Propositions with more than 4 top-level conjuncts: this file must fail to build. -/

variable (a b c d e : Prop)

def Five : Prop := a ∧ b ∧ c ∧ d ∧ e
-- error: fragile proof (conjunction): the definition of Five has 5 conjuncts (more than 4); make it a structure with named fields

theorem five_left (h : a ∧ b ∧ c ∧ d ∧ e) : a := h.1
-- error: fragile proof (conjunction): the hypothesis of five_left has 5 conjuncts (more than 4); make it a structure with named fields

theorem five_of (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : a ∧ (b ∧ c) ∧ d ∧ e := by
  exact And.intro ha (And.intro (And.intro hb hc) (And.intro hd he))
-- error: fragile proof (slots): a goal built by position in 5 slots across 4 constructors (more than 4) of And; build it with named fields
-- error: fragile proof (conjunction): the statement of five_of has 5 conjuncts (more than 4); make it a structure with named fields
