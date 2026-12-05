/-! Witnesses given by position with `exists`, alone or after `refine`:
this file must fail to build. -/

example : ∃ _a _b _c _d : Nat, True := by
  exists 1, 2, 3, 4
-- error: fragile proof (slots): a goal built by position in 5 slots in 1 step (more than 4); build it with named fields

example : ∃ _a _b _c _d : Nat, True := by
  refine ⟨1, ?_⟩
  exists 2, 3, 4
-- error: fragile proof (slots): a goal built by position in 5 slots in 2 steps (more than 4) of Exists; build it with named fields
