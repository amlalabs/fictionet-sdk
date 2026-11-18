import Http3EngineSpec.PendingFrames

namespace Http3Engine.Refinement

open Classical
variable {c : Config}

theorem field_placement_message (state : Connection) (row : Stream) (frame : Frame)
    (field : PendingField frame) (active : row.kind ≠ .ignored)
    (placed : placementError c state row frame = none) :
    row.kind = .request ∨ ∃ push, row.kind = .push push := by
  cases kind : row.kind with
  | request => exact Or.inl rfl
  | push push => exact Or.inr ⟨push, rfl⟩
  | ignored => exact False.elim (active kind)
  | control | «prefix» | pushPrefix | encoder | decoder =>
    cases frame <;> simp only [PendingField] at field
    all_goals simp only [placementError, kind] at placed
    all_goals first | cases placed | split_ifs at placed

def pendingSeed (push : Option Nat) : Frame :=
  match push with
  | none => .headers ⟨0, 0, 0, false, 0, []⟩
  | some p => .pushPromise p ⟨0, 0, 0, false, 0, []⟩

theorem pending_seed_field (push : Option Nat) (wire : ∀ value, push = some value → VarInt value) :
    PendingField (pendingSeed push) := by
  cases push with
  | none => trivial
  | some p => exact wire p rfl

theorem PendingState.receiveSectionRequired {state : Connection} (valid : PendingState state)
    (id : Nat) (push : Option Nat) (encoded : Nat)
    (wire : ∀ value, push = some value → VarInt value) :
    PendingState (Http3Engine.receiveSectionRequired c state id push encoded) := by
  unfold Http3Engine.receiveSectionRequired
  dsimp only
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i active
      have live : row.receivingOpen = true := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)).1
      have notIgnored : row.kind ≠ .ignored := by
        simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)).2
      split
      · exact valid
      · rename_i placed
        have message := field_placement_message (c := c) state row (pendingSeed push)
          (pending_seed_field push wire) notIgnored placed
        split
        · exact valid
        · rename_i required decoded
          have retained := PendingRow.install row [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩]
            (.required _ wire) live message
          split
          · exact valid.connectionError _
          exact valid.putStream id _ retained

theorem PendingState.receiveSectionPrefix {state : Connection} (valid : PendingState state)
    (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix)
    (wire : ∀ value, push = some value → VarInt value) :
    PendingState (Http3Engine.receiveSectionPrefix c state id push pfx) := by
  unfold Http3Engine.receiveSectionPrefix
  split
  · exact valid
  · rename_i row found
    split
    · rename_i count held
      split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · rename_i base decoded
            have occupied : row.pending ≠ [] := by simp [held]
            have source := (valid id row found).2 occupied
            exact valid.putStream id _ (PendingRow.install row _ (.started _ wire) source.1 source.2)
    · exact valid

theorem PendingState.receiveSectionComplete {state : Connection} (valid : PendingState state)
    (id : Nat) (sec : Section) (duplicates excess repair : Bool) :
    PendingState (Http3Engine.receiveSectionComplete c state id sec duplicates excess repair) := by
  unfold Http3Engine.receiveSectionComplete
  split
  · exact valid
  · rename_i row found
    split
    · split
      · exact valid
      · dsimp only
        have cleared := valid.putStream id { row with pending := [] } (PendingRow.empty _ rfl)
        split
        · exact cleared.oversizedHeaders id _
        · exact cleared.processFrame id _ _ duplicates excess repair (PendingRow.empty _ rfl)
    · exact valid

theorem PendingState.receiveSectionTooLarge {state : Connection} (valid : PendingState state)
    (id : Nat) : PendingState (Http3Engine.receiveSectionTooLarge c state id) := by
  unfold Http3Engine.receiveSectionTooLarge
  split
  · exact valid
  · exact valid.oversizedHeaders id _

#print axioms field_placement_message
#print axioms PendingState.receiveSectionRequired
#print axioms PendingState.receiveSectionPrefix
#print axioms PendingState.receiveSectionComplete

end Http3Engine.Refinement
