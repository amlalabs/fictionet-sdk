/-! A disjunct chosen by position more than 4 deep: this file must fail to
build. -/

variable (a b c d e : Prop)

example (he : e) : a ∨ b ∨ c ∨ d ∨ e := Or.inr (Or.inr (Or.inr (Or.inr he)))
-- error: fragile proof (slots): a goal built by position in 5 slots across 4 constructors (more than 4) of Or; build it with named fields

example (he : e) : a ∨ b ∨ c ∨ d ∨ e := by
  refine Or.inr (Or.inr ?_)
  exact .inr (.inr he)
-- error: fragile proof (slots): a goal built by position in 5 slots across 4 constructors (more than 4) of Or; build it with named fields

example (he : e) : a ∨ b ∨ c ∨ d ∨ e := by
  right
  right
  right
  right
  exact he
-- error: fragile proof (slots): a goal built by position in 5 slots across 4 constructors (more than 4); build it with named fields
