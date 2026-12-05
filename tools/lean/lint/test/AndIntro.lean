/-! One goal built by position through nested `And.intro`, holes and
constructors in non-final slots: this file must fail to build. -/

variable (a b c d e : Prop)

example (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : a ∧ b ∧ c ∧ d ∧ e :=
  And.intro ha (And.intro hb (And.intro hc (And.intro hd he)))
-- error: fragile proof (slots): a goal built by position in 5 slots across 4 constructors (more than 4) of And; build it with named fields

example (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : a ∧ b ∧ c ∧ d ∧ e := by
  refine ⟨ha, hb, ?_⟩
  refine ⟨hc, ?_⟩
  exact ⟨hd, he⟩
-- error: fragile proof (slots): a goal built by position in 5 slots across 3 constructors (more than 4) of And; build it with named fields

example (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : a ∧ b ∧ c ∧ d ∧ e := by
  constructor
  · exact ha
  constructor
  · exact hb
  exact ⟨hc, hd, he⟩
-- error: fragile proof (slots): a goal built by position in 5 slots across 3 constructors (more than 4); build it with named fields

example (ha : a) (hb : b) (hc : c) (hd : d) (he : e) : (a ∧ b) ∧ (c ∧ d) ∧ e :=
  ⟨⟨ha, hb⟩, ⟨hc, hd⟩, he⟩
-- error: fragile proof (slots): a goal built by position in 5 slots across 3 constructors (more than 4) of And; build it with named fields
