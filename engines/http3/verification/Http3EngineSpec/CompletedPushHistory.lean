import Http3EngineSpec.PromiseHistoryProtocol
import Http3EngineSpec.PushCompletionRun

namespace Http3Engine.Refinement

/-- Completion provenance exposes its real earlier state and remaining
trace. A retired row's field values can therefore remain ghost history,
without adding another retained field list to the engine. -/
theorem CompletedDuring.source {c : Config} {before after : Connection} {events : List Event}
    {epoch push : Nat} (completed : CompletedDuring c before events after epoch push) :
    ∃ earlier source event next suffix,
      events = earlier ++ event :: suffix ∧ Run c before earlier source ∧
      Step c source event next ∧ Run c next suffix after ∧
      PushFinishEvent source event push ∧ source.epoch = epoch := by
  induction completed with
  | @here source next after event rest push transition tail finished =>
    exact ⟨[], source, event, next, rest, rfl, .nil _, transition, tail, finished, rfl⟩
  | @later before next after event rest epoch push transition completed ih =>
    obtain ⟨earlier, source, finishing, following, suffix, trace, run, step, tail, finished, sameEpoch⟩ := ih
    exact ⟨event :: earlier, source, finishing, following, suffix,
      by simp [trace], .cons _ _ _ _ _ transition run, step, tail, finished, sameEpoch⟩

theorem push_finish_event_row {state : Connection} {event : Event} {push : Nat}
    (finished : PushFinishEvent state event push) :
    ∃ id row, state.streams id = some row ∧ FinishablePush row push := by
  cases event <;> try contradiction
  case finish id =>
    obtain ⟨row, found, _, finishable⟩ := finished
    exact ⟨id, row, found, finishable⟩
  case resume id duplicates excess recover =>
    obtain ⟨row, rest, found, _, _, _, finishable⟩ := finished
    exact ⟨id, row, found, finishable⟩

theorem finishable_push_deferred (row : Stream) (promises : List (Nat × Http3Spec.FieldList))
    (push : Nat) (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (finished : FinishablePush row push)
    (method : Http3Spec.promisedMethod promises push = (receivingMeaning row false).method) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row false, true⟩).1 = [] := by
  cases status : row.receiving.status with
  | none => simp [Http3Spec.deferredPushCheck, receivingMeaning, status]
  | some value =>
    have known : row.receiving.status ≠ none := by simp [status]
    apply checked_push_deferred row false promises push true checked declaration finished.2.1 finished.1 method
    intro _
    rcases checked.active finished.2.1 known with body | trailers
    · exact finished.2.2.2 body
    · exact checked.ended finished.2.1 trailers known

theorem finishable_push_unknown_deferred (row : Stream) (promises : List (Nat × Http3Spec.FieldList))
    (push : Nat) (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (finished : FinishablePush row push) (unknown : (values row.requestFields ":method").head? = none) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row false, true⟩).1 = [] := by
  cases method : Http3Spec.promisedMethod promises push with
  | none => simp [Http3Spec.deferredPushCheck, method]
  | some value =>
    let fields : List FieldLine := [⟨ascii ":method", value, false⟩]
    let next := { row with requestFields := fields }
    have nextChecked : CheckedReceiving next := checked.reveal next rfl rfl rfl rfl (Or.inl unknown)
    have nextFinished : FinishablePush next push := by
      refine ⟨finished.1, finished.2.1, finished.2.2.1, ?_⟩
      intro body applies
      exact finished.2.2.2 body (length_applies_reveal row next rfl rfl (Or.inl unknown) applies)
    have clean := finishable_push_deferred next promises push nextChecked declaration nextFinished
      (by simp [next, fields, receivingMeaning, values, method])
    simpa only [next, deferred_request_fields] using clean

/-- An ended historical response is safe under any later declaration when
its method was unknown, or under the unchanged known method. This depends
on the actual completion checks, including trailers ending the content. -/
theorem finishable_history_future_clean (row : Stream) (promises : List (Nat × Http3Spec.FieldList))
    (push : Nat) (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (finished : FinishablePush row push)
    (method : (values row.requestFields ":method").head? = none ∨
      Http3Spec.promisedMethod promises push = (receivingMeaning row false).method) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row false, true⟩).1 = [] := by
  rcases method with unknown | same
  · exact finishable_push_unknown_deferred row promises push checked declaration finished unknown
  · exact finishable_push_deferred row promises push checked declaration finished same

/-- A genuine completion supplies both the saved message and its clean
ended=true late-declaration check at the historical state. The witness
survives current stream-row retirement because it belongs to the Run trace. -/
theorem completed_history_witness {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {epoch push : Nat}
    (completed : CompletedDuring c (initial c negotiated) events state epoch push) :
    ∃ earlier source event next suffix id row,
      events = earlier ++ event :: suffix ∧ Run c (initial c negotiated) earlier source ∧
      Step c source event next ∧ Run c next suffix state ∧ PushFinishEvent source event push ∧
      source.epoch = epoch ∧ source.streams id = some row ∧ FinishablePush row push ∧
      (Http3Spec.deferredPushCheck (promiseSnapshot c source).promised
        ⟨push, receivingMeaning row false, true⟩).1 = [] := by
  obtain ⟨earlier, source, event, next, suffix, trace, run, step, tail, finished, sameEpoch⟩ := completed.source
  obtain ⟨id, row, found, finishable⟩ := push_finish_event_row finished
  refine ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail, finished,
    sameEpoch, found, finishable, ?_⟩
  exact finishable_push_deferred row _ push (run_checked_receiving run id row found)
    (run_received_declaration run id row found) finishable
    (run_push_method configuration run
      (run_receiving_push_client run found finishable.1 finishable.2.1) found finishable.1 false).symm

/-- Once a promised method is known, recording another first declaration
or a repeat never changes it. This is a protocol history property, not yet
the engine's cross-transition declaration correspondence. -/
theorem recorded_known_method (connection : Http3Spec.ConnState) (own push : Nat)
    (raw : List FieldLine) (recover : Bool) (method : Bytes)
    (known : Http3Spec.promisedMethod connection.promised own = some method) :
    Http3Spec.promisedMethod (promiseRecorded connection push raw recover).promised own = some method := by
  cases earlier : connection.promised.find? (fun entry => entry.1 == push) with
  | some previous => simpa only [promiseRecorded, earlier] using known
  | none =>
    have different : own ≠ push := by
      intro equal
      simp [Http3Spec.promisedMethod, equal, earlier] at known
    simpa [promiseRecorded, earlier, Http3Spec.promisedMethod, List.find?_append, Ne.symm different] using known

theorem deferred_same_method (first next : List (Nat × Http3Spec.FieldList))
    (reception : Http3Spec.PushReception)
    (same : Http3Spec.promisedMethod first reception.id = Http3Spec.promisedMethod next reception.id) :
    Http3Spec.deferredPushCheck first reception = Http3Spec.deferredPushCheck next reception := by
  simp only [Http3Spec.deferredPushCheck, same]

theorem recorded_completed_clean (connection : Http3Spec.ConnState) (reception : Http3Spec.PushReception)
    (push : Nat) (raw : List FieldLine) (recover : Bool) (method : Bytes)
    (known : Http3Spec.promisedMethod connection.promised reception.id = some method)
    (clean : (Http3Spec.deferredPushCheck connection.promised reception).1 = []) :
    (Http3Spec.deferredPushCheck (promiseRecorded connection push raw recover).promised reception).1 = [] := by
  rw [← deferred_same_method connection.promised _ reception
    (known.trans (recorded_known_method connection reception.id push raw recover method known).symm)]
  exact clean

#print axioms CompletedDuring.source
#print axioms completed_history_witness
#print axioms finishable_history_future_clean
#print axioms recorded_known_method
#print axioms recorded_completed_clean

end Http3Engine.Refinement
