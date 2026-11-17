import Http3EngineSpec.StopDispatchRefinement
import Http3EngineSpec.ProtocolStepLifting

namespace Http3Engine.Refinement

theorem run_push_stop_server {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (direction : ProviderSendDirection c.role id) :
    c.role = .server := by
  cases role : c.role with
  | server => rfl
  | client =>
    have context := run_push_context execution
    obtain ⟨promise, present, linked, _⟩ := (context.row found).2.1 role push kind
    have peerName := (context.reference role present linked).1
    simp [ProviderSendDirection, role, peerName] at direction

theorem run_message_stop_allowed {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (direction : ProviderSendDirection c.role id) (code : Nat) :
    Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
      (stoppingStream c id row) (.stopSending code)) .ok := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role <;>
      simp [stoppingStream, receivingStream, request, role, Http3Spec.step,
        Http3Spec.streamStep, Http3Spec.Allowed]
  · have server := run_push_stop_server execution found pushed direction
    simp [stoppingStream, pushed, server, Http3Spec.step, Http3Spec.streamStep, Http3Spec.Allowed]

inductive StopInputProtocolRefines (c : Config) (state : Connection) (id : Nat)
    (error : Error) : Connection → Prop where
  | absent (found : state.streams id = none) : StopInputProtocolRefines c state id error state
  | control (row : Stream) (found : state.streams id = some row) (kind : row.kind = .control)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (.own .control) (.stopSending error.code)) (.connError .closedCriticalStream)) :
      StopInputProtocolRefines c state id error (connectionError state .closedCritical)
  | qpack (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .encoder ∨ row.kind = .decoder)
      (required : Qpack.onCriticalStreamClosed = ⟨.h3ClosedCriticalStream, .connection⟩) :
      StopInputProtocolRefines c state id error (connectionError state .closedCritical)
  | ignored (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .prefix ∨ row.kind = .pushPrefix ∨ row.kind = .ignored)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (match row.kind with | .prefix => .awaitingType | .pushPrefix => .awaitingPushId | _ => .discarded)
        (.stopSending error.code)) .ok) :
      StopInputProtocolRefines c state id error state
  | message (row : Stream) (found : state.streams id = some row)
      (kind : row.kind = .request ∨ ∃ push, row.kind = .push push)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (stoppingStream c id row) (.stopSending error.code)) .ok)
      (meaning : PeerStopMeaning c state id row error.code code) :
      StopInputProtocolRefines c state id error (stopMessageEffect c state id row code)

/-- Numeric QUIC direction provenance rules out STOP_SENDING on a client's
receive-only push stream. Every remaining branch is accepted by the full
HTTP or QPACK state rule, with the actual peer code and half-close effect. -/
theorem run_stop_protocol_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (id : Nat) (error : Error) (direction : ProviderSendDirection c.role id) :
    StopInputProtocolRefines c state id error (receiveStop c state id error) := by
  have selected := receive_stop_refines c state id error
  generalize effect : receiveStop c state id error = next at selected ⊢
  cases selected with
  | absent found => exact .absent found
  | control row found kind _ =>
    apply StopInputProtocolRefines.control row found kind
    simp [Http3Spec.step, Http3Spec.streamStep, Http3Spec.Allowed]
  | qpack row found kind required => exact .qpack row found kind required
  | ignored row found kind _ =>
    apply StopInputProtocolRefines.ignored row found kind
    rcases kind with prefixKind | pushPrefix | ignored <;>
      simp [*, Http3Spec.step, Http3Spec.streamStep, Http3Spec.Allowed]
  | message row found kind _ meaning =>
    exact .message row found kind (run_message_stop_allowed execution found kind direction error.code) meaning

#print axioms run_push_stop_server
#print axioms run_message_stop_allowed
#print axioms run_stop_protocol_refines

end Http3Engine.Refinement
