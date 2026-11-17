import Http3EngineSpec.DecodedHeadersProtocolRefinement
import Http3EngineSpec.DecodedPromiseProtocolRefinement
import Http3EngineSpec.FinishProtocolRefinement
import Http3EngineSpec.MessagePlacementRefinement

namespace Http3Engine.Refinement

/-- Concrete receive certificates used between removal of a pending item and
its interpretation. Removing syntax does not create a new `Run` boundary.
These certificates describe caches and routing, never the next verdict. -/
structure MessageCertificates (c : Config) (state : Connection) (id : Nat) (row : Stream) : Prop where
  encoding : EncodingState state
  responses : ResponseState state
  received : ReceivingState state
  context : PushContext c state
  declarations : PushDeclarations c state
  found : state.streams id = some row
  live : row.receivingOpen = true
  message : row.kind = .request ∨ ∃ push, row.kind = .push push
  method : ∀ interim push, row.kind = .push push →
    Http3Spec.promisedMethod (promiseSnapshot c state).promised push = (receivingMeaning row interim).method
  rejection : ∀ interim, receivingRejection c state id row interim = false
  refreshed : ∀ interim, Http3Spec.refreshStream (promiseSnapshot c state)
    (receivingStream c id row (receivingMeaning row interim)) =
    receivingStream c id row (receivingMeaning row interim)

theorem run_message_certificates {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    MessageCertificates c state id row := by
  refine ⟨(initial_encoding_state c negotiated).run configuration execution,
    run_checked_receiving execution, run_received_declaration execution,
    run_push_context execution, run_push_declarations execution, found, live, message, ?_, ?_, ?_⟩
  · intro interim push pushed
    exact (run_push_method configuration execution
      (run_receiving_push_client execution found pushed live) found pushed interim).symm
  · exact fun interim => run_receiving_rejection_clear configuration execution found live message interim
  · exact fun interim => run_receiving_refresh configuration execution found live message interim

theorem pending_snapshot (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (pending : List Pending) :
    promiseSnapshot c (putStream state id { row with pending := pending }) = promiseSnapshot c state := by
  simp only [promiseSnapshot, livePromises, livePromiseFields, livePushChoices, livePushUsability,
    discardedPromises, DiscardedPush, grantedPushes, putStream]
  congr 1

theorem MessageCertificates.pending {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (facts : MessageCertificates c state id row) (pending : List Pending) :
    MessageCertificates c (putStream state id { row with pending := pending }) id
      { row with pending := pending } := by
  refine ⟨facts.encoding.putStream id _ (facts.encoding.streams id row facts.found),
    facts.responses.putStream id _ (facts.responses id row facts.found),
    facts.received.putStream id _ (facts.received id row facts.found),
    facts.context.keep facts.found _ rfl rfl (fun live => live),
    facts.declarations, ?_, facts.live, facts.message, ?_, ?_, ?_⟩
  · simp [putStream]
  · rw [pending_snapshot]
    exact facts.method
  · intro interim
    simpa only [receivingRejection, pending_snapshot, receivingStream, receivingMeaning] using facts.rejection interim
  · rw [pending_snapshot]
    exact facts.refreshed

theorem MessageCertificates.placement {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (facts : MessageCertificates c state id row) {raw : Http3Spec.RawFrame} {error : Error}
    (joined : MessagePlacementRefines c state row raw error) (interim recover : Bool) :
    ∃ code, error = Error.ofHttpError code ∧
      Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] recover)) (.connError code) := by
  obtain ⟨code, same, required⟩ := joined
  have rejection := facts.rejection interim
  refine ⟨code, same, ?_⟩
  rw [Http3Spec.step_checked_stream _ _ (.decodedFrame raw [] recover) trivial, facts.refreshed interim]
  apply Http3Spec.checked_stream_connection
  apply Or.inl
  apply List.mem_append_left
  rcases facts.message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep] using required [] interim recover .response
    | server =>
      have selected := required [] interim recover (fun value => .request id value row.peerAskedRejected)
      have clear : Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway id = false := by
        simpa [receivingRejection, receivingStream, request, role] using rejection
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, clear] using selected
  · have clear : (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
        Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability) = false := by
      simpa only [receivingRejection, receivingStream, pushed] using rejection
    simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
      pushed, Http3Spec.streamStep, clear] using required [] interim recover (.push push)

#print axioms run_message_certificates
#print axioms MessageCertificates.pending
#print axioms MessageCertificates.placement

end Http3Engine.Refinement
