import Http3EngineSpec.HistoricalReception

namespace Http3Engine.Refinement

def RetainedCompletion (state : Connection) (push : Nat) : Prop :=
  ∃ previous, state.pushes push = some previous ∧ previous.delivered = true ∧
    ¬ DiscardedPush state push

theorem run_retained_completion {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {previous : Push} (found : state.pushes push = some previous)
    (delivered : previous.delivered = true) : RetainedCompletion state push :=
  ⟨previous, found, delivered, (run_linked_permission execution client).not_discarded found
    ((run_completed_closed execution).linked client found delivered)⟩

/-- Ghost selection retains a genuine historical completion. The existence
of this witness is proved from Run, not required of an engine input. -/
noncomputable def completedReception (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) (push : Nat) : Option Http3Spec.PushReception := by
  classical
  exact if RetainedCompletion state push then
    if historical : ∃ reception, HistoricalReception c negotiated events state push reception then
      some historical.choose
    else none
  else none

noncomputable def completedReceptions (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) : List Http3Spec.PushReception :=
  state.pushIds.eraseDups.filterMap (completedReception c negotiated events state)

noncomputable def fullReceptions (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) : List Http3Spec.PushReception :=
  liveReceptions state ++ completedReceptions c negotiated events state

noncomputable def fullPromiseSnapshot (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) : Http3Spec.ConnState :=
  { promiseSnapshot c state with receivedPushes := fullReceptions c negotiated events state }

theorem completed_reception_source {c : Config} {negotiated : Negotiated} {events : List Event}
    {state : Connection} {push : Nat} {reception : Http3Spec.PushReception}
    (read : completedReception c negotiated events state push = some reception) :
    RetainedCompletion state push ∧ HistoricalReception c negotiated events state push reception := by
  classical
  unfold completedReception at read
  split at read
  · rename_i retained
    split at read
    · rename_i history
      cases read
      exact ⟨retained, history.choose_spec⟩
    · cases read
  · cases read

theorem completed_receptions_source {c : Config} {negotiated : Negotiated} {events : List Event}
    {state : Connection} {reception : Http3Spec.PushReception}
    (member : reception ∈ completedReceptions c negotiated events state) :
    RetainedCompletion state reception.id ∧
      HistoricalReception c negotiated events state reception.id reception := by
  obtain ⟨push, _, read⟩ := List.mem_filterMap.mp member
  obtain ⟨retained, historical⟩ := completed_reception_source read
  rw [← historical.identity.1] at retained historical
  exact ⟨retained, historical⟩

theorem run_completed_history_complete {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} (retained : RetainedCompletion state push) :
    ∃ reception, reception ∈ completedReceptions c negotiated events state ∧ reception.id = push ∧
      HistoricalReception c negotiated events state push reception := by
  classical
  obtain ⟨previous, found, delivered, notDiscarded⟩ := retained
  have retained : RetainedCompletion state push := ⟨previous, found, delivered, notDiscarded⟩
  have history := historical_reception_exists (run_push_completion execution client found delivered)
  have read : completedReception c negotiated events state push = some history.choose := by
    simp only [completedReception, retained, history, ↓reduceDIte, ↓reduceIte]
  refine ⟨history.choose, List.mem_filterMap.mpr ⟨push, ?_, read⟩,
    history.choose_spec.identity.1, history.choose_spec⟩
  have catalog := ((initial_encoding_state c negotiated).run configuration execution).pushCatalog push
  simpa only [List.mem_eraseDups] using catalog.mpr ⟨previous, found⟩

theorem run_full_history_live_complete {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (⟨push, receivingMeaning row false, false⟩ : Http3Spec.PushReception) ∈
      fullReceptions c negotiated events state :=
  List.mem_append_left _ (run_live_history_complete configuration execution found live kind)

theorem run_full_history_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client) :
    ∀ reception ∈ fullReceptions c negotiated events state,
      (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised reception).1 = [] := by
  intro reception member
  rcases List.mem_append.mp member with live | completed
  · exact run_live_history_clean configuration execution reception live
  · obtain ⟨retained, historical⟩ := completed_receptions_source completed
    obtain ⟨_, _, _, notDiscarded⟩ := retained
    exact historical.clean configuration execution client notDiscarded

theorem recorded_promised_history (connection : Http3Spec.ConnState)
    (history : List Http3Spec.PushReception) (push : Nat) (raw : List FieldLine) (repair : Bool) :
    (promiseRecorded { connection with receivedPushes := history } push raw repair).promised =
      (promiseRecorded connection push raw repair).promised := by
  cases found : connection.promised.find? (fun previous => previous.1 == push) <;>
    simp only [promiseRecorded, found]

theorem run_full_history_recorded_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    (push : Nat) (raw : List FieldLine) (repair : Bool) :
    ∀ reception ∈ fullReceptions c negotiated events state,
      (Http3Spec.deferredPushCheck (promiseRecorded (promiseSnapshot c state) push raw repair).promised reception).1 = [] := by
  intro reception member
  rcases List.mem_append.mp member with live | completed
  · simpa only [livePromiseSnapshot, recorded_promised_history] using
      run_recorded_history_clean configuration execution push raw repair reception live
  · obtain ⟨retained, historical⟩ := completed_receptions_source completed
    obtain ⟨_, _, _, notDiscarded⟩ := retained
    exact historical.recorded_clean configuration execution client notDiscarded push raw repair

/-- An ended entry is excluded by the actual delivery/closed invariant,
not by filtering history against the currently selected stream. -/
theorem run_full_history_live_not_ended {c : Config}
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (fullReceptions c negotiated events state).any (fun reception => reception.id == push && reception.ended) = false := by
  apply Bool.eq_false_iff.mpr
  intro positive
  obtain ⟨reception, member, selected⟩ := List.any_eq_true.mp positive
  have identified : reception.id = push ∧ reception.ended = true := by simpa using selected
  rcases List.mem_append.mp member with living | completed
  · have quiet := live_receptions_not_ended state reception living
    simp [quiet] at identified
  · obtain ⟨retained, _⟩ := completed_receptions_source completed
    rw [identified.1] at retained
    obtain ⟨previous, present, delivered, _⟩ := retained
    have client := run_receiving_push_client execution found kind live
    obtain ⟨linkedPush, linkedFound, linked, _⟩ := run_push_preparation execution client found kind
    rw [present] at linkedFound
    cases linkedFound
    have closed := (run_completed_closed execution).closed client present delivered linked found
    simp [live] at closed

#print axioms run_completed_history_complete
#print axioms run_retained_completion
#print axioms run_full_history_clean
#print axioms run_full_history_recorded_clean
#print axioms run_full_history_live_not_ended

end Http3Engine.Refinement
