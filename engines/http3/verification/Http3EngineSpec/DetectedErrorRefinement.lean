import Http3EngineSpec.ErrorChoiceRefinement

namespace Http3Engine.Refinement

open Classical

/-- Detection refers to the newly appended suffix, not an older queued
abort with the same code. This fact is used when interpreting alternatives. -/
theorem detected_stream_append {before after : Connection} {fresh : List Lower} {id : Nat} {error : Error}
    (appended : after.lower = before.lower ++ fresh) :
    DetectedStreamError before after id error ↔ .reset id error ∈ fresh ∨ .stop id error ∈ fresh := by
  constructor
  · rintro ⟨added, produced, member⟩
    have same : fresh = added := List.append_cancel_left (appended.symm.trans produced)
    simpa only [same] using member
  · exact fun member => ⟨fresh, appended, member⟩

theorem detected_stream_same_lower {before after : Connection} {id : Nat} {error : Error}
    (same : after.lower = before.lower) : ¬ DetectedStreamError before after id error := by
  rw [detected_stream_append (fresh := []) (by simpa using same)]
  simp

theorem detected_stream_base {before alternate after : Connection} {id : Nat} {error : Error}
    (same : alternate.lower = before.lower) :
    DetectedStreamError alternate after id error ↔ DetectedStreamError before after id error := by
  simp only [DetectedStreamError, same]

theorem detected_connection_error (state : Connection) (code error : Error) (id : Nat) :
    ¬ DetectedStreamError state (connectionError state code) id error := by
  rw [detected_stream_append (fresh := [.close code]) rfl]
  simp

theorem abandon_lower (c : Config) (state : Connection) (id : Nat) :
    (abandon c state id).lower = state.lower := by
  unfold abandon
  split
  · rfl
  · split <;> rfl

theorem cancel_stream_lower (c : Config) (state : Connection) (id : Nat) (error : Error) (known : Bool) :
    (cancelStream c state id error known).lower = state.lower ++
      (match state.streams id with
      | none => []
      | some row =>
        let wire := if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
          then .requestCancelled else error
        (if row.sendingOpen then [.reset id wire] else []) ++
          (if row.receivingOpen then [.stop id wire] else [])) := by
  cases found : state.streams id with
  | none => simp [cancelStream, found]
  | some row =>
    simp only [cancelStream, found, emit]
    cases row.kind <;> dsimp only
    all_goals try { rw [abandon_lower]; rfl }
    split <;> (try dsimp only [putPush])
    all_goals rw [abandon_lower]; rfl

/-- A cancellation cannot explain a fault on another stream or invent an
unrelated code. The only normalization is the specified client-side handling
of an unrequested H3_REQUEST_REJECTED. -/
theorem cancel_stream_error_origin (c : Config) (state : Connection) (id target : Nat)
    (required actual : Error) (known : Bool)
    (detected : DetectedStreamError state (cancelStream c state id required known) target actual) :
    target = id ∧ (actual = required ∨ required = .requestRejected ∧ actual = .requestCancelled) := by
  rw [detected_stream_append (cancel_stream_lower c state id required known)] at detected
  cases found : state.streams id with
  | none => simp [found] at detected
  | some row =>
    simp only [found] at detected
    by_cases normalized : c.role = .client ∧ required = .requestRejected ∧ row.peerAskedRejected = false
    · simp only [ite_eq_left normalized] at detected
      have codes : target = id ∧ actual = .requestCancelled := by
        cases hs : row.sendingOpen <;> cases hr : row.receivingOpen <;> simp_all
      exact ⟨codes.1, Or.inr ⟨normalized.2.1, codes.2⟩⟩
    · simp only [ite_eq_right normalized] at detected
      have codes : target = id ∧ actual = required := by
        cases hs : row.sendingOpen <;> cases hr : row.receivingOpen <;> simp_all
      exact ⟨codes.1, Or.inl codes.2⟩

theorem cancel_stream_error_exact (c : Config) (state : Connection) (id target : Nat)
    (required actual : Error) (known : Bool) (notRejected : required ≠ .requestRejected)
    (detected : DetectedStreamError state (cancelStream c state id required known) target actual) :
    target = id ∧ actual = required := by
  obtain ⟨same, chosen | ⟨rejected, _⟩⟩ := cancel_stream_error_origin c state id target required actual known detected
  · exact ⟨same, chosen⟩
  · exact False.elim (notRejected rejected)

#print axioms detected_stream_append
#print axioms cancel_stream_lower
#print axioms cancel_stream_error_origin

end Http3Engine.Refinement
