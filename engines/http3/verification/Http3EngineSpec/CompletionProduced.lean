import Http3EngineSpec.LedgerPushHistory

namespace Http3Engine.Refinement

theorem process_finish_delivers {c : Config} {state : Connection} {id push : Nat} {row : Stream}
    (finished : FinishablePush row push) {promise : Push} (present : state.pushes push = some promise) :
    (Http3Engine.processFinish c state id row).lower = state.lower ∧
      (Http3Engine.processFinish c state id row).pushes push = some { promise with delivered := true } := by
  classical
  have complete : ¬ (row.receiving.phase = .body ∧ ¬ LengthComplete row row.receiving) := by
    rintro ⟨body, incomplete⟩
    exact incomplete (finished.2.2.2 body)
  simp [Http3Engine.processFinish, finished.1, finished.2.1, finished.2.2.1, complete,
    Http3Engine.putStream, Http3Engine.putPush, Http3Engine.emit, present]

theorem immediate_finish_delivers {c : Config} {state : Connection}
    (context : PushContext c state) (client : c.role = .client) {id push : Nat}
    (source : ImmediatePushFinish state id push) :
    (Http3Engine.receiveFinish c state id).lower = state.lower ∧
      ∃ promise, (Http3Engine.receiveFinish c state id).pushes push = some promise ∧ promise.delivered = true := by
  obtain ⟨row, found, pending, finished⟩ := source
  obtain ⟨promise, present, _, _⟩ := (context.row found).2.1 client push finished.1
  have result := process_finish_delivers (c := c) (id := id) finished present
  simpa only [Http3Engine.receiveFinish, found, finished.2.1, Bool.true_eq_false, ↓reduceIte,
    pending, List.any_nil, Bool.false_eq_true, List.isEmpty_nil] using
    And.intro result.1 ⟨{ promise with delivered := true }, result.2, rfl⟩

theorem resumed_finish_delivers {c : Config} {state : Connection}
    (context : PushContext c state) (client : c.role = .client) {id push : Nat}
    (source : ResumedPushFinish state id push) (duplicates excess repair : Bool) :
    (Http3Engine.resume c state id duplicates excess repair).lower = state.lower ∧
      ∃ promise, (Http3Engine.resume c state id duplicates excess repair).pushes push = some promise ∧
        promise.delivered = true := by
  classical
  obtain ⟨row, rest, found, pending, dependencies, ready, finished⟩ := source
  obtain ⟨promise, present, _, _⟩ := (context.row found).2.1 client push finished.1
  have nextFinished : FinishablePush { row with pending := rest } push := finished
  have result := process_finish_delivers (c := c) (id := id)
    (state := Http3Engine.putStream state id { row with pending := rest }) nextFinished present
  have lower : (Http3Engine.processFinish c (Http3Engine.putStream state id { row with pending := rest })
      id { row with pending := rest }).lower = state.lower := result.1
  simpa only [Http3Engine.resume, found, dependencies, ready, not_true_eq_false,
    or_self, ↓reduceIte, pending] using
    And.intro lower ⟨{ promise with delivered := true }, result.2, rfl⟩

theorem core_completion_produced {c : Config} {before after : Connection} {event : Event}
    (transition : CoreStep c before event after) (context : PushContext c before)
    (client : c.role = .client) {push : Nat} (source : PushFinishEvent before event push) :
    after.lower = before.lower ∧ ∃ promise, after.pushes push = some promise ∧ promise.delivered = true := by
  cases transition <;> simp only [PushFinishEvent] at source
  case finish id => exact immediate_finish_delivers context client source
  case resume id duplicates excess repair => exact resumed_finish_delivers context client source duplicates excess repair

theorem no_detected_error_of_same_lower {before after : Connection} (same : after.lower = before.lower)
    (id : Nat) (error : Error) : ¬ DetectedStreamError before after id error := by
  rintro ⟨added, appended, member⟩
  have empty : added = [] := by
    have sizes := congrArg List.length (same.symm.trans appended)
    simp only [List.length_append] at sizes
    exact List.eq_nil_of_length_eq_zero (by omega)
  simp [empty] at member

theorem result_completion_produced {c : Config} {before after : Connection} {event : Event}
    (transition : Result c before event after) (context : PushContext c before)
    (client : c.role = .client) {push : Nat} (source : PushFinishEvent before event push) :
    ∃ promise, after.pushes push = some promise ∧ promise.delivered = true := by
  cases transition with
  | core next core => exact (core_completion_produced core context client source).2
  | escalate next id error core live detected kind =>
    exact False.elim (no_detected_error_of_same_lower
      (core_completion_produced core context client source).1 id error detected)
  | errorResponse next id row status fields sec clean core live detected server =>
    rw [client] at server
    cases server
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
    have sizes := congrArg List.length continued
    rw [(core_completion_produced core context client source).1] at sizes
    simp at sizes
  | otherOversizedStatus next id row status fields sec added core found produced oversized =>
    have sizes := congrArg List.length produced
    rw [(core_completion_produced core context client source).1] at sizes
    have empty : added = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at sizes; omega)
    simp [empty] at oversized
  | cancelAfterReset id row error input =>
    subst event
    contradiction

theorem fold_pushes (state : Connection) (ids : List Nat) (f : Connection → Nat → Connection)
    (same : ∀ next id, (f next id).pushes = next.pushes) : (ids.foldl f state).pushes = state.pushes := by
  induction ids generalizing state with
  | nil => rfl
  | cons id rest ih => exact (ih (f state id)).trans (same state id)

theorem close_notifications_pushes (c : Config) (before after : Connection) :
    (Http3Engine.closeNotifications c before after).pushes = after.pushes := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply fold_pushes
    intro next id
    split <;> rfl
  · rfl

theorem step_completion_produced {c : Config} {before after : Connection} {event : Event}
    (transition : Step c before event after) (context : PushContext c before)
    (client : c.role = .client) {push : Nat} (source : PushFinishEvent before event push) :
    ∃ promise, after.pushes push = some promise ∧ promise.delivered = true := by
  rcases transition with ⟨_, _, result, chosen, outcome, choices, rfl⟩ |
    ⟨lower, upper, input, _, _, _, rfl⟩
  · obtain ⟨promise, found, delivered⟩ := result_completion_produced outcome context client source
    have same : chosen.pushes = result.pushes := by
      rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> rfl
    exact ⟨promise, by rw [close_notifications_pushes, same]; exact found, delivered⟩
  · subst event
    contradiction

#print axioms process_finish_delivers
#print axioms core_completion_produced
#print axioms result_completion_produced
#print axioms step_completion_produced

end Http3Engine.Refinement
