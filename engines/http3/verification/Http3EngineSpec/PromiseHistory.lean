import Http3EngineSpec.LivePushHistory
import Http3EngineSpec.PromiseProtocol

namespace Http3Engine.Refinement

/-- Late declaration validation recomputes method-dependent length metadata
from the saved final fields; changing only the retained request fields does
not change the body, phase, or fields being rechecked. -/
theorem deferred_request_fields (promises : List (Nat × Http3Spec.FieldList))
    (push : Nat) (row : Stream) (fields : List FieldLine) (interim ended : Bool) :
    Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning { row with requestFields := fields } interim, ended⟩ =
      Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row interim, ended⟩ := by
  unfold Http3Spec.deferredPushCheck
  cases method : Http3Spec.promisedMethod promises push <;>
    cases status : row.receiving.status <;>
    simp [receivingMeaning, status, Http3Spec.endOfMessage]

/-- A newly learned method is safe to check against the actual earlier
response cache, even if policy will cancel that response on this event.
The existing unknown-method grammar and trailer checks supply the proof. -/
theorem checked_push_deferred_reveal (row : Stream) (fields : List FieldLine)
    (promises : List (Nat × Http3Spec.FieldList)) (push : Nat)
    (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push)
    (unknown : (values row.requestFields ":method").head? = none)
    (method : Http3Spec.promisedMethod promises push = (values fields ":method").head?) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row false, false⟩).1 = [] := by
  let next := { row with requestFields := fields }
  have nextChecked : CheckedReceiving next :=
    checked.reveal next rfl rfl rfl rfl (Or.inl unknown)
  have clean := checked_push_deferred next false promises push false nextChecked declaration live kind
    (by simpa only [receivingMeaning] using method) (by simp)
  simpa only [next, deferred_request_fields] using clean

theorem checked_push_deferred_unknown (row : Stream)
    (promises : List (Nat × Http3Spec.FieldList)) (push : Nat)
    (checked : CheckedReceiving row) (declaration : ReceivedDeclaration row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push)
    (unknown : (values row.requestFields ":method").head? = none) :
    (Http3Spec.deferredPushCheck promises ⟨push, receivingMeaning row false, false⟩).1 = [] := by
  cases method : Http3Spec.promisedMethod promises push with
  | none => simp [Http3Spec.deferredPushCheck, method]
  | some value =>
    apply checked_push_deferred_reveal row ([⟨ascii ":method", value, false⟩] : List FieldLine)
      promises push checked declaration live kind unknown
    simp [values, method]

theorem recorded_deferred_clean (connection : Http3Spec.ConnState) (row : Stream) (own push : Nat)
    (raw : List FieldLine) (recover : Bool) (checked : CheckedReceiving row)
    (declaration : ReceivedDeclaration row) (live : row.receivingOpen = true) (kind : row.kind = .push own)
    (oldMethod : Http3Spec.promisedMethod connection.promised own = (receivingMeaning row false).method) :
    (Http3Spec.deferredPushCheck (promiseRecorded connection push raw recover).promised
      ⟨own, receivingMeaning row false, false⟩).1 = [] := by
  have before := checked_push_deferred row false connection.promised own false checked declaration live kind oldMethod
    (by simp)
  cases earlier : connection.promised.find? (fun entry => entry.1 == push) with
  | some previous =>
    simpa only [promiseRecorded, earlier] using before
  | none =>
    by_cases equal : own = push
    · have oldNone : (values row.requestFields ":method").head? = none := by
        simpa only [Http3Spec.promisedMethod, equal, earlier, Option.bind_none, receivingMeaning] using oldMethod.symm
      exact checked_push_deferred_unknown row _ own checked declaration live kind oldNone
    · apply checked_push_deferred row false _ own false checked declaration live kind
      · simpa [promiseRecorded, earlier, Http3Spec.promisedMethod,
          List.find?_append, Ne.symm equal] using oldMethod
      · simp

/-- Recording a first promise cannot introduce a late mandatory error on
any pre-event live pushed response. Existing promises keep their original
method; the first declaration uses the conservative unknown-method cache.
This covers rows that the same promise event subsequently cancels. -/
theorem run_recorded_history_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (push : Nat) (raw : List FieldLine) (recover : Bool) :
    ∀ reception ∈ liveReceptions state,
      (Http3Spec.deferredPushCheck
        (promiseRecorded (livePromiseSnapshot c state) push raw recover).promised reception).1 = [] := by
  intro reception member
  obtain ⟨id, row, _, found, live, kind, meaning, ended⟩ := live_receptions_source member
  have client := run_receiving_push_client execution found kind live
  have same : reception = ⟨reception.id, receivingMeaning row false, false⟩ := by
    cases reception
    simp_all
  rw [same]
  exact recorded_deferred_clean (livePromiseSnapshot c state) row reception.id push raw recover
    (run_checked_receiving execution id row found) (run_received_declaration execution id row found)
    live kind (run_push_method configuration execution client found kind false).symm

#print axioms deferred_request_fields
#print axioms checked_push_deferred_reveal
#print axioms checked_push_deferred_unknown
#print axioms recorded_deferred_clean
#print axioms run_recorded_history_clean

end Http3Engine.Refinement
