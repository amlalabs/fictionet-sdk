import Http3EngineSpec.DecodedHeadersProtocolRefinement

namespace Http3Engine.Refinement

theorem live_push_deferred_from_certificates {c : Config} {state : Connection}
    (encoding : EncodingState state) (responses : ResponseState state) (received : ReceivingState state)
    (context : PushContext c state) (declarations : PushDeclarations c state) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (interim : Bool) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
      ⟨push, receivingMeaning row interim, false⟩).1 = [] := by
  obtain ⟨promise, present, _, prepared⟩ := (context.row found).2.1 client push kind
  have method := retained_promise_method encoding present (declarations client push promise present)
  apply checked_push_deferred row interim _ push false (responses id row found) (received id row found)
    live kind
  · simpa only [promiseSnapshot, receivingMeaning, prepared] using method
  · simp

/-- Learning or repeating an actual declaration does not leave a new
mandatory late-promise error on any surviving live push. This uses the
post-transition rows and retained raw declaration history, independently of
the empty event-history list in the one-step snapshot. A refused linked push
is closed by the concrete cancellation effect. -/
theorem promise_live_deferred {c : Config} {state : Connection}
    (encoding : EncodingState state) (responses : ResponseState state) (received : ReceivingState state)
    (context : PushContext c state) (declarations : PushDeclarations c state) (client : c.role = .client)
    (parent push : Nat) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push)
    {id other : Nat} {row : Stream}
    (found : (promiseFields c state parent push raw recover).streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push other) (interim : Bool) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c (promiseFields c state parent push raw recover)).promised
      ⟨other, receivingMeaning row interim, false⟩).1 = [] :=
  live_push_deferred_from_certificates (encoding.promiseFields c parent push raw recover bounded)
    (responses.promiseFields c parent push raw recover context client)
    (received.promiseFields c parent push raw recover) (context.promiseFields parent push raw recover)
    (declarations.promiseFields parent push raw recover) client found live kind interim

theorem run_promise_live_deferred {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    (parent push : Nat) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push)
    {id other : Nat} {row : Stream}
    (found : (promiseFields c state parent push raw recover).streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push other) (interim : Bool) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c (promiseFields c state parent push raw recover)).promised
      ⟨other, receivingMeaning row interim, false⟩).1 = [] :=
  promise_live_deferred ((initial_encoding_state c negotiated).run configuration execution)
    (run_checked_receiving execution) (run_received_declaration execution)
    (run_push_context execution) (run_push_declarations execution) client parent push raw recover bounded
    found live kind interim

#print axioms live_push_deferred_from_certificates
#print axioms promise_live_deferred
#print axioms run_promise_live_deferred

end Http3Engine.Refinement
