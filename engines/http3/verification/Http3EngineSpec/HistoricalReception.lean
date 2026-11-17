import Http3EngineSpec.CompletedClosedRun
import Http3EngineSpec.ReceptionObservation

namespace Http3Engine.Refinement

/-- A saved completed response names a real completion in this epoch.
Its message is the receive state immediately before FIN, even after the
engine retires that stream row. -/
def HistoricalReception (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) (push : Nat) (reception : Http3Spec.PushReception) : Prop :=
  ∃ earlier source event next suffix id row,
    events = earlier ++ event :: suffix ∧ Run c (initial c negotiated) earlier source ∧
    Step c source event next ∧ Run c next suffix state ∧ PushFinishEvent source event push ∧
    source.epoch = state.epoch ∧ source.streams id = some row ∧ FinishablePush row push ∧
    reception = ⟨push, receivingMeaning row false, true⟩

theorem historical_reception_exists {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {push : Nat}
    (completed : CompletedDuring c (initial c negotiated) events state state.epoch push) :
    ∃ reception, HistoricalReception c negotiated events state push reception := by
  obtain ⟨earlier, source, event, next, suffix, trace, run, step, tail, finished, epoch⟩ := completed.source
  obtain ⟨id, row, found, finishable⟩ := push_finish_event_row finished
  exact ⟨⟨push, receivingMeaning row false, true⟩, earlier, source, event, next, suffix, id, row,
    trace, run, step, tail, finished, epoch, found, finishable, rfl⟩

theorem HistoricalReception.identity {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {push : Nat} {reception : Http3Spec.PushReception}
    (historical : HistoricalReception c negotiated events state push reception) :
    reception.id = push ∧ reception.ended = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := historical
  exact ⟨rfl, rfl⟩

/-- Known methods remain unchanged along the actual suffix. If the method
was unknown at completion, the receiver's conservative checks already
support every later declaration. -/
theorem HistoricalReception.future_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {reception : Http3Spec.PushReception}
    (historical : HistoricalReception c negotiated events state push reception)
    (retained : ¬ DiscardedPush state push) (promises : List (Nat × Http3Spec.FieldList))
    (known : ∀ method, Http3Spec.promisedMethod (promiseSnapshot c state).promised push = some method →
      Http3Spec.promisedMethod promises push = some method) :
    (Http3Spec.deferredPushCheck promises reception).1 = [] := by
  obtain ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail, finished,
    sameEpoch, found, finishable, rfl⟩ := historical
  have sourceEncoding := (initial_encoding_state c negotiated).run configuration run
  have finalEncoding := (initial_encoding_state c negotiated).run configuration execution
  have checked := run_checked_receiving run id row found
  have declaration := run_received_declaration run id row found
  have sourceMethod := (run_push_method configuration run client found finishable.1 false).symm
  obtain ⟨previous, present, linked, prepared⟩ := run_push_preparation run client found finishable.1
  cases fields : previous.fields with
  | none =>
    have unknown : (values row.requestFields ":method").head? = none := by
      change Http3Spec.promisedMethod (livePromises source) push = (values row.requestFields ":method").head? at sourceMethod
      rw [promised_method_lookup, live_promises_lookup sourceEncoding push] at sourceMethod
      simpa only [present, Option.getD_some, fields, Option.map_none, Option.bind_none] using sourceMethod.symm
    exact finishable_push_unknown_deferred row promises push checked declaration finishable unknown
  | some raw =>
    have continuation : Run c source (event :: suffix) state := .cons _ _ _ _ _ step tail
    have stable := PromiseContinuity.run client (run_push_direction run) (run_push_bound run) continuation
    rcases stable.declared sameEpoch push previous present (by simp [fields]) (by simp [linked]) with
      discarded | ⟨current, currentFound, currentFields, _⟩
    · exact False.elim (retained discarded)
    · have method := (retained_method_continuity sourceEncoding finalEncoding present currentFound currentFields).trans sourceMethod
      cases oldMethod : (values row.requestFields ":method").head? with
      | none => exact finishable_push_unknown_deferred row promises push checked declaration finishable oldMethod
      | some value =>
        apply finishable_push_deferred row promises push checked declaration finishable
        exact (known value (method.trans oldMethod)).trans oldMethod.symm

theorem HistoricalReception.clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {reception : Http3Spec.PushReception}
    (historical : HistoricalReception c negotiated events state push reception)
    (retained : ¬ DiscardedPush state push) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised reception).1 = [] :=
  historical.future_clean configuration execution client retained _ (fun _ proof => proof)

theorem HistoricalReception.recorded_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {reception : Http3Spec.PushReception}
    (historical : HistoricalReception c negotiated events state push reception)
    (retained : ¬ DiscardedPush state push) (other : Nat) (raw : List FieldLine) (repair : Bool) :
    (Http3Spec.deferredPushCheck (promiseRecorded (promiseSnapshot c state) other raw repair).promised reception).1 = [] :=
  historical.future_clean configuration execution client retained _
    (fun method proof => recorded_known_method (promiseSnapshot c state) push other raw repair method proof)

#print axioms historical_reception_exists
#print axioms HistoricalReception.future_clean
#print axioms HistoricalReception.recorded_clean

end Http3Engine.Refinement
