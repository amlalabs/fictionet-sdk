import Http3EngineSpec.PushGoaway

namespace Http3Engine.Refinement

def RequestsWithin (bound : Nat) (pending : List Nat) (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → row.receivingOpen = true →
    row.kind = .request → id < bound ∨ id ∈ pending

def ProcessedWithin (bound : Nat) (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → row.receivingOpen = true →
    row.kind = .request → row.processed = true → id < bound

theorem request_goaway_fold (c : Config) (bound : Nat) (ids : List Nat) {state : Connection}
    (within : RequestsWithin bound ids state) (processed : ProcessedWithin bound state) :
    RequestsWithin bound [] (ids.foldl (fun next id =>
      match next.streams id with
      | some row => if row.kind = .request ∧ bound ≤ id ∧ row.processed = false then
          Http3Engine.cancelStream c next id .requestRejected true else next
      | none => next) state) := by
  induction ids generalizing state with
  | nil => exact within
  | cons id rest ih =>
    simp only [List.foldl_cons]
    cases located : state.streams id with
    | none =>
      dsimp only
      apply ih _ processed
      intro other row found opened kind
      rcases within other row found opened kind with below | member
      · exact Or.inl below
      · rcases List.mem_cons.mp member with same | tail
        · subst other
          simp [located] at found
        · exact Or.inr tail
    | some current =>
      dsimp only
      split
      · apply ih
        · intro other row found opened kind
          obtain ⟨different, previous⟩ := cancel_open_before c state id .requestRejected true found opened
          rcases within other row previous opened kind with below | member
          · exact Or.inl below
          · rcases List.mem_cons.mp member with same | tail
            · exact False.elim (different same)
            · exact Or.inr tail
        · intro other row found opened kind begun
          have previous := (cancel_open_before c state id .requestRejected true found opened).2
          exact processed other row previous opened kind begun
      · rename_i kept
        apply ih _ processed
        intro other row found opened kind
        rcases within other row found opened kind with below | member
        · exact Or.inl below
        · rcases List.mem_cons.mp member with same | tail
          · subst other
            have equal : row = current := Option.some.inj (found.symm.trans located)
            subst row
            by_cases started : current.processed = true
            · exact Or.inl (processed id current located opened kind started)
            · have notStarted : current.processed = false := by
                simpa using started
              have below : id < bound := by
                by_contra over
                exact kept ⟨kind, by omega, notStarted⟩
              exact Or.inl below
          · exact Or.inr tail

#print axioms request_goaway_fold

end Http3Engine.Refinement
