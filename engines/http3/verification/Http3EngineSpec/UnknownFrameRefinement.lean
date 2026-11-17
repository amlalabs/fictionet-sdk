import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.FramePayload

namespace Http3Engine.Refinement

theorem run_unknown_stream_step {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (kind : Nat) (bytes : Bytes) (interim : Bool) (unknown : UnknownFrame kind) :
    let connection := promiseSnapshot c state
    let stream := receivingStream c id row (receivingMeaning row interim)
    let event := Http3Spec.Event.decodedFrame ⟨kind, bytes⟩ [] false
    Http3Spec.Allowed (Http3Spec.streamStep connection stream event) .ok ∧
      (Http3Spec.streamStep connection stream event).next = (connection, stream) := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa only [receivingStream, request, role, reduceCtorEq, ite_false, Http3Spec.streamStep] using
        unknown_message_allowed (promiseSnapshot c state) kind bytes .response (receivingMeaning row interim)
          .response unknown
    | server =>
      have below := run_request_goaway configuration execution role found request live
      simpa only [receivingStream, request, role, ite_true, Http3Spec.streamStep, promiseSnapshot, below] using
        unknown_message_allowed (promiseSnapshot c state) kind bytes .request (receivingMeaning row interim)
          (fun meaning => .request id meaning row.peerAskedRejected) unknown
  · have below : Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push = false :=
      run_push_goaway configuration execution found pushed live
    have usable := run_live_push_not_unusable configuration execution found pushed live
    simp only [receivingStream, pushed, Http3Spec.streamStep, below, usable, Bool.false_or]
    exact unknown_message_allowed (promiseSnapshot c state) kind bytes .push
      (receivingMeaning row interim) (.push push) unknown

/-- Unknown frames retain their actual payload and do not change message
state. The full protocol step, including deferred push checks, permits the
engine's ignore-and-account transition at every reachable live message row. -/
theorem run_unknown_message_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (kind : Nat) (bytes : Bytes) (interim : Bool) (unknown : UnknownFrame kind) :
    Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame ⟨kind, bytes⟩ [] false)) .ok := by
  have joined := run_unknown_stream_step configuration execution found live message kind bytes interim unknown
  rw [run_stream_protocol_expansion configuration execution found live message interim _ (by trivial)]
  apply Http3Spec.checked_stream_ok _ _ _ joined.1
  intro push meaning next
  rw [joined.2] at next ⊢
  rcases message with request | ⟨actual, pushed⟩
  · cases role : c.role <;> simp [receivingStream, request, role] at next
  · simp only [receivingStream, pushed, Http3Spec.StreamState.push.injEq] at next
    rcases next with ⟨rfl, rfl⟩
    simpa only [Http3Spec.eventEndsMessage, promiseSnapshot, List.any_nil, Bool.false_or] using
      run_live_push_deferred configuration execution
        (run_receiving_push_client execution found pushed live) found pushed live interim

theorem run_unknown_message_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (kind : Nat) (bytes : Bytes) (interim duplicates excess recover : Bool) (unknown : UnknownFrame kind) :
    receiveFrame c state id (.unknown kind bytes) duplicates excess recover =
      { state with unknownBytes := state.unknownBytes + bytes.length } ∧
    Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame ⟨kind, bytes⟩ [] false)) .ok := by
  constructor
  · rcases message with request | ⟨push, pushed⟩ <;>
      simp [receiveFrame, *, placementError, Frame.sec, Frame.unknownType, processFrame]
  · exact run_unknown_message_allowed configuration execution found live message kind bytes interim unknown

#print axioms run_unknown_stream_step
#print axioms run_unknown_message_allowed
#print axioms run_unknown_message_refines

end Http3Engine.Refinement
