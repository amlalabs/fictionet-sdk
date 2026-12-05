/-! One hypothesis read by position through `match` and `fun` patterns and
the reads after: this file must fail to build. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d ∧ e) : e :=
  match h with
  | ⟨_, _, r⟩ => match r with
    | ⟨_, _, x⟩ => x
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4); read the fields by name

example : (∃ _n : Nat, a ∧ b ∧ c ∧ d) → d :=
  fun ⟨_, hx⟩ => hx.2.2.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4); read the fields by name

example (h : a ∧ b ∧ c ∧ d ∧ e) : e := by
  match h with
  | ⟨_, _, _, r⟩ => exact r.2
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 2 steps (more than 4); read the fields by name
