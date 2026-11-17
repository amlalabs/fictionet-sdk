import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.DecodedMessageRefinement

namespace Http3Engine.Refinement

open Classical

noncomputable def headerRules (c : Config) (row : Stream) (interim : Bool)
    (fields : List FieldLine) (size : Nat) :=
  Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
    Http3Spec.FrameType.headers size (protocolFields fields)
    (fun scheme => decide (c.http.mandatoryAuthority scheme))

theorem headers_message_summary (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (rejected : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (payload : Bytes)
    (raw : List FieldLine) (recover : Bool) :
    let fields := if recover then repairFields (normalize raw) else normalize raw
    let parsed := Http3Spec.msgFrame kind message Http3Spec.FrameType.headers payload.length
      (protocolFields fields) connection.schemes.mandatoryAuthority
    let verdict := Http3Spec.decodedMessageFrame connection kind message rejected make
      ⟨Http3Spec.FrameType.headers, payload⟩ raw recover
    verdict.must = parsed.1 ∧
      (∀ error, error ∈ parsed.2.1 → error ∈ verdict.may) ∧ verdict.pushMust = [] ∧
      verdict.mustReject = rejected ∧ verdict.next = (connection, make parsed.2.2) := by
  obtain ⟨required, permitted, next⟩ := decoded_headers_view connection kind message rejected make payload raw recover
  refine ⟨required, ?_, ?_, ?_, next⟩
  · intro error member
    rw [permitted]
    exact List.mem_append_left _ member
  all_goals cases kind <;>
    simp [Http3Spec.decodedMessageFrame, Http3Spec.checkPayload, Http3Spec.isReservedH2FrameType,
      Http3Spec.FrameType.headers, Http3Spec.FrameType.data]

theorem headers_stream_summary (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    let fields := if recover then repairFields (normalize raw) else normalize raw
    let parsed := headerRules c row interim fields payload.length
    let stream := receivingStream c id row (receivingMeaning row interim)
    let verdict := Http3Spec.streamStep (promiseSnapshot c state) stream
      (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover)
    verdict.must = parsed.1 ∧ (∀ error, error ∈ parsed.2.1 → error ∈ verdict.may) ∧
      verdict.pushMust = [] ∧
      verdict.mustReject = (match stream with
        | .request sid _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway sid
        | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
            Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
        | _ => false) ∧
      verdict.next = (promiseSnapshot c state, receivingStream c id row parsed.2.2) := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, headerRules, promiseSnapshot] using
        headers_message_summary (promiseSnapshot c state) .response (receivingMeaning row interim)
          false .response payload raw recover
    | server =>
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, headerRules, promiseSnapshot] using
        headers_message_summary (promiseSnapshot c state) .request (receivingMeaning row interim)
          (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway id)
          (fun value => .request id value row.peerAskedRejected) payload raw recover
  · simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
      pushed, Http3Spec.streamStep, headerRules, promiseSnapshot] using
      headers_message_summary (promiseSnapshot c state) .push (receivingMeaning row interim)
        (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability)
        (.push push) payload raw recover

theorem header_section_no_connection (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (fields : Http3Spec.FieldList) (schemes : Bytes → Bool) :
    (Http3Spec.headerSection kind message fields schemes).1.any Http3Spec.Err.isConn = false := by
  cases kind <;> simp only [Http3Spec.headerSection]
  · exact Http3Spec.conditional_message_no_connection _
  all_goals split <;> first
    | exact Http3Spec.conditional_message_no_connection _
    | (split <;> exact Http3Spec.conditional_message_no_connection _)

theorem header_error_no_connection (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (fields : Http3Spec.FieldList) (schemes : Bytes → Bool) (size : Nat)
    (error : Http3Spec.msgErr ∈
      (Http3Spec.msgFrame kind message Http3Spec.FrameType.headers size fields schemes).1 ++
      (Http3Spec.msgFrame kind message Http3Spec.FrameType.headers size fields schemes).2.1) :
    (Http3Spec.msgFrame kind message Http3Spec.FrameType.headers size fields schemes).1.any
      Http3Spec.Err.isConn = false := by
  cases tunnel : message.tunnel
  · cases phase : message.phase with
    | header interim =>
      simpa [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data] using header_section_no_connection kind message fields schemes
    | body =>
      simp [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, Http3Spec.conditional_message_no_connection,
        Http3Spec.end_of_message_no_connection]
    | trailers =>
      simp [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, Http3Spec.msgErr] at error
  · simp [Http3Spec.msgFrame, tunnel, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType, Http3Spec.msgErr] at error

theorem header_rules_initial (c : Config) (row : Stream) (interim : Bool)
    (fields : List FieldLine) (size : Nat) (checked : CheckedReceiving row)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false) :
    headerRules c row interim fields size = initialHeaderProtocol c row interim fields := by
  unfold headerRules
  rw [checked_initial_meaning checked initial notTunnel interim]
  simp [Http3Spec.msgFrame, initialMessageMeaning, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.data, initialHeaderProtocol, receivingMessageKind]

theorem header_rules_later (c : Config) (row : Stream) (interim : Bool)
    (fields : List FieldLine) (size : Nat) (later : row.receiving.phase ≠ .initial) :
    headerRules c row interim fields size =
      Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
        Http3Spec.FrameType.headers size (protocolFields fields) := by
  cases phase : row.receiving.phase <;>
    simp_all [headerRules, receivingMeaning, Http3Spec.msgFrame, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data]

#print axioms headers_stream_summary
#print axioms header_error_no_connection
#print axioms header_rules_initial
#print axioms header_rules_later

end Http3Engine.Refinement
