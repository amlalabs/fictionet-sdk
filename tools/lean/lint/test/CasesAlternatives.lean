/-! A disjunct taken by position: nested `cases … with | inl | inr` or
`rcases` alternatives over more than 4 disjuncts. This file must fail to
build. -/

variable (a b c d e : Prop)

example (h : a ∨ b ∨ c ∨ d ∨ e) : True := by
  cases h with
  | inl _ => trivial
  | inr h =>
    cases h with
    | inl _ => trivial
    | inr h =>
      cases h with
      | inl _ => trivial
      | inr h =>
        cases h with
        | inl _ => trivial
        | inr _ => trivial
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 4 steps (more than 4); read the fields by name

example (h : a ∨ b ∨ c ∨ d ∨ e) : True := by
  rcases h with _ | _ | _ | _ | _ <;> trivial
-- error: fragile proof (slots): a hypothesis read by position in 5 slots in 1 step (more than 4); read the fields by name
