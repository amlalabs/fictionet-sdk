import Http3EngineSpec.PromiseContinuityRun

namespace Http3Engine.Refinement

theorem retained_method_continuity {first last : Connection}
    (firstEncoding : EncodingState first) (lastEncoding : EncodingState last)
    {push : Nat} {previous current : Push}
    (firstFound : first.pushes push = some previous) (lastFound : last.pushes push = some current)
    (same : current.fields.map protocolFields = previous.fields.map protocolFields) :
    Http3Spec.promisedMethod (livePromises last) push = Http3Spec.promisedMethod (livePromises first) push := by
  rw [promised_method_lookup, promised_method_lookup,
    live_promises_lookup lastEncoding push, live_promises_lookup firstEncoding push]
  simp only [firstFound, lastFound, Option.getD_some, same]

/-- Every genuine completed response still has a clean late-declaration
check in the current epoch, unless its identity was actually discarded.
The historical row may already have been retired; the proof follows the
real suffix and preserves the original raw declaration across it. -/
theorem completed_history_stable {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client) {push : Nat}
    (completed : CompletedDuring c (initial c negotiated) events state state.epoch push) :
    ∃ earlier source event next suffix id row,
      events = earlier ++ event :: suffix ∧ Run c (initial c negotiated) earlier source ∧
      Step c source event next ∧ Run c next suffix state ∧ PushFinishEvent source event push ∧
      source.epoch = state.epoch ∧ source.streams id = some row ∧ FinishablePush row push ∧
      (DiscardedPush state push ∨
        (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
          ⟨push, receivingMeaning row false, true⟩).1 = []) := by
  obtain ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail, finished,
    sameEpoch, found, finishable, _⟩ := completed_history_witness configuration completed
  refine ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail, finished,
    sameEpoch, found, finishable, ?_⟩
  have sourceEncoding := (initial_encoding_state c negotiated).run configuration run
  have finalEncoding := (initial_encoding_state c negotiated).run configuration execution
  have sourceChecked := run_checked_receiving run id row found
  have sourceDeclaration := run_received_declaration run id row found
  have sourceMethod := (run_push_method configuration run client found finishable.1 false).symm
  obtain ⟨previous, present, linked, prepared⟩ := run_push_preparation run client found finishable.1
  cases fields : previous.fields with
  | none =>
    right
    have unknown : (values row.requestFields ":method").head? = none := by
      change Http3Spec.promisedMethod (livePromises source) push = (values row.requestFields ":method").head? at sourceMethod
      rw [promised_method_lookup, live_promises_lookup sourceEncoding push] at sourceMethod
      simpa only [present, Option.getD_some, fields, Option.map_none, Option.bind_none] using sourceMethod.symm
    exact finishable_push_unknown_deferred row _ push sourceChecked sourceDeclaration finishable unknown
  | some raw =>
    have continuation : Run c source (event :: suffix) state := .cons _ _ _ _ _ step tail
    have stable := PromiseContinuity.run client (run_push_direction run) (run_push_bound run) continuation
    rcases stable.declared sameEpoch push previous present (by simp [fields]) (by simp [linked]) with
      discarded | ⟨current, currentFound, currentFields, _⟩
    · exact Or.inl discarded
    · right
      apply finishable_push_deferred row _ push sourceChecked sourceDeclaration finishable
      exact (retained_method_continuity sourceEncoding finalEncoding present currentFound currentFields).trans sourceMethod

theorem delivered_history_stable {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {previous : Push} (found : state.pushes push = some previous)
    (delivered : previous.delivered = true) :
    ∃ earlier source event next suffix id row,
      events = earlier ++ event :: suffix ∧ Run c (initial c negotiated) earlier source ∧
      Step c source event next ∧ Run c next suffix state ∧ PushFinishEvent source event push ∧
      source.epoch = state.epoch ∧ source.streams id = some row ∧ FinishablePush row push ∧
      (DiscardedPush state push ∨
        (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
          ⟨push, receivingMeaning row false, true⟩).1 = []) :=
  completed_history_stable configuration execution client (run_push_completion execution client found delivered)

#print axioms retained_method_continuity
#print axioms completed_history_stable
#print axioms delivered_history_stable

end Http3Engine.Refinement
