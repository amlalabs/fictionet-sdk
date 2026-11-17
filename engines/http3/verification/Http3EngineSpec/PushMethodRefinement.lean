import Http3EngineSpec.PushDeclarationsRun
import Http3EngineSpec.PreparedNames
import Http3EngineSpec.PromiseSnapshot
import Http3EngineSpec.ReceivingTransition

namespace Http3Engine.Refinement

theorem promised_method_lookup (promises : List (Nat × Http3Spec.FieldList)) (push : Nat) :
    Http3Spec.promisedMethod promises push =
      ((promises.find? (fun entry => entry.1 == push)).map Prod.snd).bind
        (fun fields => (Http3Spec.valuesOf fields ":method").head?) := by
  unfold Http3Spec.promisedMethod
  cases promises.find? (fun entry => entry.1 == push) <;> rfl

theorem retained_promise_method {c : Config} {state : Connection}
    (encoding : EncodingState state) {push : Nat} {promise : Push}
    (found : state.pushes push = some promise) (declaration : KnownPromise c promise) :
    Http3Spec.promisedMethod (livePromises state) push =
      (values (preparedPromise promise) ":method").head? := by
  have prepared := method_preparation (promise.fields.getD []) promise.repaired
  change values (preparedPromise promise) ":method" = values (promise.fields.getD []) ":method" at prepared
  rw [prepared, promised_method_lookup, live_promises_lookup encoding push]
  simp only [found, Option.getD_some]
  cases raw : promise.fields with
  | none => simp [values]
  | some fields =>
    have grammar := (declaration (by simp [raw])).1.1
    simp only [preparedPromise, raw, Option.getD_some] at grammar
    simp only [Option.map_some, Option.bind_some, Option.getD_some]
    rw [prepared_method_values_protocol grammar]

/-- The pushed response's method is the method in the actual retained raw
promise, after the receiver's recorded normalization and repair choice. -/
theorem run_push_method {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (interim : Bool := false) :
    (receivingMeaning row interim).method =
      Http3Spec.promisedMethod (promiseSnapshot c state).promised push := by
  obtain ⟨promise, present, linked, prepared⟩ := run_push_preparation execution client found kind
  have declared := run_push_declarations execution client push promise present
  have bounded := (initial_encoding_state c negotiated).run configuration execution
  simpa only [receivingMeaning, promiseSnapshot, prepared] using
    (retained_promise_method bounded present declared).symm

#print axioms retained_promise_method
#print axioms run_push_method

end Http3Engine.Refinement
