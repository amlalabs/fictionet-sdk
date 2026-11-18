import Http3EngineSpec.HistoryPeerDispatch
import Http3EngineSpec.ProtocolAlternatives
import Http3EngineSpec.EncoderSending

namespace Http3Engine.Refinement

/-- The receiver selects a protocol interpretation and the local sender
follows the shared message machine. Neither constituent assumes CoreStep. -/
structure ProtocolDispatchAt (c : Config) (before : Connection) (history : List Http3Spec.PushReception) (event : Event)
    (after : Connection) : Prop where
  peer : PeerDispatchAt c before history event after
  sender : LocalMessageRefines c before event after
  fields : LocalFieldOutputRefines before event
  encoder : LocalEncoderRefines before event after
  control : LocalControlRefines c before event after

theorem run_protocol_dispatch_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c before history)
    (step : CoreStep c before event after) : ProtocolDispatchAt c before history event after :=
  ⟨run_core_peer_dispatch_with_history configuration negotiation execution historyValid step,
    core_local_message_refines step, core_field_output_refines configuration step,
    core_local_encoder_refines configuration execution step,
    run_local_control_refines configuration negotiation execution step⟩

/-- Composition rules for the optional responses in RFC 9114 4.1.2,
4.2.2 and 8, and RFC 9110 10.1.1. Their source is independently interpreted
by the HTTP/QPACK protocol relations. Faults must be newly produced by that
source, and replacement messages satisfy shared HTTP sending semantics.

This relation concerns alternatives after dispatch; it does not replace
the full protocol verdicts in ProtocolDispatchAt with engine steps. -/
inductive ProtocolAlternativeAt (c : Config) (before : Connection) (history : List Http3Spec.PushReception) (event : Event) : Connection → Prop where
  | direct (next : Connection) (source : ProtocolDispatchAt c before history event next) :
      ProtocolAlternativeAt c before history event next
  | promoted (next : Connection) (id : Nat) (error : Error)
      (source : ProtocolDispatchAt c before history event next) (live : next.closed = false)
      (fresh : DetectedStreamError before next id error)
      (cause : EscalationSource c before event id error)
      (streamCode : error ∈ [.message, .requestIncomplete, .decompression, .connect, .internal]) :
      ProtocolAlternativeAt c before history event (connectionError before error)
  | response (next : Connection) (id : Nat) (row : Stream) (status : Nat)
      (fields : List FieldLine) (sec : Section) (clean : Bool)
      (source : ProtocolDispatchAt c before history event next) (live : next.closed = false)
      (fresh : DetectedStreamError before next id .message)
      (incoming : MessageReceiveEvent event id)
      (server : c.role = .server) (found : before.streams id = some row)
      (request : row.kind = .request) (initial : row.sending.phase = .initial)
      (responseFields : ResponseSendFields row fields status) (clientError : 400 ≤ status ∧ status ≤ 499)
      (encoded : FieldOutputRefines next fields sec)
      (message : HttpSemantics.SentMessageValid .http3 (sendContext c row.requestFields row.requestTarget)
        (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
        ⟨Http3Spec.Fields.projectFields fields, [], []⟩) :
      ProtocolAlternativeAt c before history event
        (emit (afterSendSection c { next with lower := before.lower } id sec)
          ([.frame id (.headers sec)] ++ (if clean then [.finish id] else [.reset id .message]) ++
            (if .stop id .message ∈ next.lower.drop before.lower.length then [.stop id .message] else [])) [])
  | finalResponse (next base response : Connection) (id : Nat) (fields : List FieldLine)
      (sec : Section) (body : Bytes)
      (source : ProtocolDispatchAt c before history event next)
      (continued : next.lower = before.lower ++ [.frame id (.headers (literalSection (statusFields 100)))])
      (baseState : base = { next with lower := before.lower })
      (message : CompleteResponseProtocolRefines c base id fields sec body response) :
      ProtocolAlternativeAt c before history event response
  | sizeResponse (next : Connection) (id : Nat) (row : Stream) (status : Nat)
      (fields : List FieldLine) (sec : Section) (added : List Lower)
      (source : ProtocolDispatchAt c before history event next)
      (found : before.streams id = some row)
      (fresh : next.lower = before.lower ++ added)
      (refusal : .frame id (.headers (literalSection (statusFields 431))) ∈ added)
      (incoming : MessageReceiveEvent event id)
      (responseFields : ResponseSendFields row fields status) (clientError : 400 ≤ status ∧ status ≤ 499)
      (encoded : FieldOutputRefines next fields sec)
      (message : HttpSemantics.SentMessageValid .http3 (sendContext c row.requestFields row.requestTarget)
        (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
        ⟨Http3Spec.Fields.projectFields fields, [], []⟩) :
      ProtocolAlternativeAt c before history event
        (afterSendSection c { next with lower := before.lower ++ added.map (fun out =>
          if out = .frame id (.headers (literalSection (statusFields 431))) then .frame id (.headers sec) else out) } id sec)
  | resetResponse (id : Nat) (row : Stream) (error : Error)
      (input : event = .reset id error) (server : c.role = .server)
      (found : before.streams id = some row) (request : row.kind = .request)
      (openHalf : row.receivingOpen = true)
      (received : ResetReceptionAt c before history id error (receiveReset c before id error))
      (code : Http3Spec.CanSendCode .server (.resetStream .request) row.processed false
        (if row.processed then .requestCancelled else .requestRejected)) :
      ProtocolAlternativeAt c before history event
        (cancelStream c (receiveReset c before id error) id
          (if row.processed then .requestCancelled else .requestRejected) (!row.processed))

theorem result_protocol_alternative_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c before history)
    (selected : Result c before event after) : ProtocolAlternativeAt c before history event after := by
  have dispatch {next : Connection} (core : CoreStep c before event next) :=
    run_protocol_dispatch_with_history configuration negotiation execution historyValid core
  cases selected with
  | core next valid => exact .direct _ (dispatch valid)
  | escalate next id error valid live detected kind =>
    exact .promoted next id error (dispatch valid) live detected (core_escalation_source valid detected kind) kind
  | errorResponse next id row status fields sec clean valid live detected server found request initial
      statusFields clientError _ encoded shared incoming =>
    exact .response next id row status fields sec clean (dispatch valid) live detected incoming
      server found request initial statusFields clientError (admitted_field_output_refines configuration encoded)
      (checked_empty_response shared)
  | finalInsteadOfContinue next base response id fields sec body valid continued baseState responseValid =>
    exact .finalResponse next base _ id fields sec body (dispatch valid) continued baseState
      (complete_response_protocol_refines configuration responseValid)
  | otherOversizedStatus next id row status fields sec added valid found produced oversized
      statusFields clientError _ encoded shared incoming =>
    exact .sizeResponse next id row status fields sec added (dispatch valid) found produced oversized incoming
      statusFields clientError (admitted_field_output_refines configuration encoded) (checked_empty_response shared)
  | cancelAfterReset id row error input server found request live _ _ _ =>
    exact .resetResponse id row error input server found request live (receive_reset_with_history c before history id error)
      (reset_response_cancel_code row.processed)

#print axioms run_protocol_dispatch_with_history
#print axioms result_protocol_alternative_with_history

end Http3Engine.Refinement
