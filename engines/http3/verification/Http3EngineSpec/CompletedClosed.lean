import Http3EngineSpec.CompletedHistoryStability

namespace Http3Engine.Refinement

/-- A client marks a push delivered only after its receiving half has
finished. Its stream name remains linked until the push itself retires. -/
def CompletedClosed (c : Config) (state : Connection) : Prop :=
  c.role = .client → ∀ push previous, state.pushes push = some previous → previous.delivered = true →
    ∃ id, previous.stream = some id ∧ ∀ row, state.streams id = some row → row.receivingOpen = false

theorem initial_completed_closed (c : Config) (negotiated : Negotiated) :
    CompletedClosed c (initial c negotiated) := by simp [CompletedClosed, initial]

theorem CompletedClosed.linked {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (client : c.role = .client) {push : Nat} {previous : Push}
    (found : state.pushes push = some previous) (delivered : previous.delivered = true) :
    previous.stream ≠ none := by
  obtain ⟨id, linked, _⟩ := valid client push previous found delivered
  simp [linked]

theorem CompletedClosed.closed {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (client : c.role = .client) {push id : Nat} {previous : Push} {row : Stream}
    (found : state.pushes push = some previous) (delivered : previous.delivered = true)
    (linked : previous.stream = some id) (located : state.streams id = some row) : row.receivingOpen = false := by
  obtain ⟨other, stream, closed⟩ := valid client push previous found delivered
  have same : other = id := Option.some.inj (stream.symm.trans linked)
  subst other
  exact closed row located

theorem CompletedClosed.putStreamClosed {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (row : Stream) (closed : row.receivingOpen = false) :
    CompletedClosed c (Http3Engine.putStream state id row) := by
  intro client push previous found delivered
  obtain ⟨stream, linked, quiet⟩ := valid client push previous found delivered
  refine ⟨stream, linked, ?_⟩
  intro current present
  simp only [Http3Engine.putStream] at present
  split at present
  · cases present
    exact closed
  · exact quiet current present

theorem CompletedClosed.keep {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {old : Stream} (found : state.streams id = some old) (next : Stream)
    (opened : next.receivingOpen = true → old.receivingOpen = true) :
    CompletedClosed c (Http3Engine.putStream state id next) := by
  intro client push previous present delivered
  obtain ⟨stream, linked, quiet⟩ := valid client push previous present delivered
  refine ⟨stream, linked, ?_⟩
  intro row located
  simp only [Http3Engine.putStream] at located
  split at located
  · rename_i equal
    subst stream
    cases located
    have closed := quiet old found
    cases live : next.receivingOpen
    · rfl
    · have incompatible := opened live
      simp [closed] at incompatible
  · exact quiet row located

theorem CompletedClosed.putOther {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (row : Stream) (unused : c.role = .client → ProviderNoRetainedAlias state id) :
    CompletedClosed c (Http3Engine.putStream state id row) := by
  intro client push previous found delivered
  obtain ⟨stream, linked, quiet⟩ := valid client push previous found delivered
  have different : stream ≠ id := by
    intro equal
    exact unused client push previous found (equal ▸ linked)
  refine ⟨stream, linked, ?_⟩
  intro current present
  exact quiet current (by simpa [Http3Engine.putStream, different] using present)

theorem CompletedClosed.emit {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    CompletedClosed c (Http3Engine.emit state lower upper) := valid

theorem CompletedClosed.putPush {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) (next : Push)
    (proved : c.role = .client → next.delivered = true →
      ∃ id, next.stream = some id ∧ ∀ row, state.streams id = some row → row.receivingOpen = false) :
    CompletedClosed c (Http3Engine.putPush state push next) := by
  intro client other previous found delivered
  simp only [Http3Engine.putPush] at found
  split at found
  · cases found
    exact proved client delivered
  · exact valid client other previous found delivered

theorem CompletedClosed.putDefault {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) (next : Push)
    (delivered : next.delivered = true → ((state.pushes push).getD { firstSeen := state.now }).delivered = true)
    (stream : next.stream = ((state.pushes push).getD { firstSeen := state.now }).stream) :
    CompletedClosed c (Http3Engine.putPush state push next) := by
  apply valid.putPush push next
  intro client complete
  have old := delivered complete
  cases found : state.pushes push with
  | none => simp [found] at old
  | some previous =>
    obtain ⟨id, linked, quiet⟩ := valid client push previous found (by simpa [found] using old)
    have sameStream : next.stream = previous.stream := by simpa [found] using stream
    exact ⟨id, sameStream.trans linked, quiet⟩

theorem CompletedClosed.emitControl {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (frame : Frame) : CompletedClosed c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem CompletedClosed.abandon {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) : CompletedClosed c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.cancelStream {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    CompletedClosed c (Http3Engine.cancelStream c state id error known) := by
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · dsimp only
    apply CompletedClosed.emit
    split
    · split
      · exact (valid.putStreamClosed id _ rfl).abandon id
      · rename_i previous present
        apply ((valid.putStreamClosed id _ rfl).abandon id).putDefault
        · simp [present]
        · simp [present]
    all_goals exact (valid.putStreamClosed id _ rfl).abandon id

theorem CompletedClosed.fold {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, CompletedClosed c next → CompletedClosed c (step next id)) :
    CompletedClosed c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

#print axioms initial_completed_closed
#print axioms CompletedClosed.keep
#print axioms CompletedClosed.cancelStream

end Http3Engine.Refinement
