import Http3EngineSpec.ReceivingContext

namespace Http3Engine.Refinement

/-- The HTTP meaning of retained receiving fields. Length applicability
and strictness are computed by the protocol's own method/status rules. -/
def receivingMeaning (row : Stream) (sawInterim : Bool := false) : Http3Spec.MsgState :=
  let kind := if row.receiving.status = none then Http3Spec.MsgKind.request else .response
  let method := (values row.requestFields ":method").head?
  let rule := Http3Spec.contentLengthRule
    (Http3Spec.definedWithContent kind method row.receiving.status)
    (Http3Spec.contentLengthOf (protocolFields row.receiving.fields))
  { phase := match row.receiving.phase with
      | .initial => .header sawInterim
      | .body => .body
      | .trailers | .finished | .abandoned => .trailers
    method := method, contentLength := rule.2.1, clStrict := rule.2.2
    dataLen := row.receiving.content, tunnel := row.tunnel
    finalFields := if row.receiving.status = none then none else some (protocolFields row.receiving.fields)
    peerAskedRejected := row.peerAskedRejected }

/-- These are retained-field facts, not a transition/refinement premise.
Accepted initial headers establish them, and content/trailers preserve them. -/
def ReceivedDeclaration (row : Stream) : Prop :=
  row.receiving.length = contentLength row.receiving.fields

theorem received_declaration {row : Stream}
    (cached : row.receiving.length = contentLength row.receiving.fields) :
    ReceivedDeclaration row := cached

/-- FIN/trailer length checks agree with the actual protocol meaning of
the retained fields, including optional errors before a push method is known. -/
theorem length_complete_meaning (row : Stream) (interim : Bool)
    (declaration : ReceivedDeclaration row) (notTunnel : row.tunnel = false) :
    LengthComplete row row.receiving ↔
      Http3Spec.endOfMessage (receivingMeaning row interim) = ([], []) := by
  classical
  have cached := declaration
  unfold ReceivedDeclaration at cached
  cases present : HttpSemantics.contentLength .http3
    (Http3Spec.Fields.projectFields row.receiving.fields) <;>
    cases meaning : Http3Spec.definedWithContent
      (if row.receiving.status = none then .request else .response)
      (values row.requestFields ":method").head? row.receiving.status <;>
    try (rename_i defined; cases defined)
  all_goals simp [LengthComplete, LengthApplies, cached, contentLength, present, meaning,
    notTunnel, receivingMeaning, Http3Spec.contentLengthOf, protocolFields_semantics,
    Http3Spec.contentLengthRule, Http3Spec.endOfMessage]
  all_goals exact eq_comm

/-- The receiver's eager DATA-length rejection is precisely the error
the protocol permits before end of content. -/
theorem data_length_error (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (bytes : Bytes) (declaration : ReceivedDeclaration row)
    (body : row.receiving.phase = .body) (notTunnel : row.tunnel = false) :
    (LengthApplies row { row.receiving with content := row.receiving.content + bytes.length } ∧
      ∃ amount, row.receiving.length = some amount ∧ amount < row.receiving.content + bytes.length) ↔
    Http3Spec.msgErr ∈ (Http3Spec.msgFrame kind (receivingMeaning row interim)
      Http3Spec.FrameType.data bytes.length []).2.1 := by
  classical
  have cached := declaration
  unfold ReceivedDeclaration at cached
  cases present : HttpSemantics.contentLength .http3
    (Http3Spec.Fields.projectFields row.receiving.fields) <;>
    cases meaning : Http3Spec.definedWithContent
      (if row.receiving.status = none then .request else .response)
      (values row.requestFields ":method").head? row.receiving.status <;>
    try (rename_i defined; cases defined)
  all_goals simp [LengthApplies, cached, contentLength, present, meaning, notTunnel,
    Http3Spec.msgFrame, receivingMeaning, body, Http3Spec.contentLengthOf,
    protocolFields_semantics, Http3Spec.contentLengthRule, Http3Spec.errIf]

/-- Body DATA has the protocol's next message state. When a length is
exceeded, this engine chooses the protocol-permitted eager message error. -/
theorem messageData_body_protocol (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind) (bytes : Bytes)
    (declaration : ReceivedDeclaration row) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false) :
    let protocol := Http3Spec.msgFrame kind (receivingMeaning row interim)
      Http3Spec.FrameType.data bytes.length []
    let changed := { row with receiving :=
      { row.receiving with content := row.receiving.content + bytes.length } }
    protocol.1 = [] ∧ protocol.2.2 = receivingMeaning changed interim ∧
      messageData c state id row bytes =
        if Http3Spec.msgErr ∈ protocol.2.1 then cancelStream c state id .message
        else emit (putStream state id changed) [] [.data id bytes] := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Http3Spec.msgFrame, receivingMeaning, notTunnel, body]
  · simp [Http3Spec.msgFrame, receivingMeaning, notTunnel, body]
  · have same := data_length_error row interim kind bytes declaration body notTunnel
    simp only [messageData, notTunnel, Bool.false_eq_true, ite_false,
      body, ne_eq, not_true_eq_false]
    simp only [body] at same
    simp only [same]

theorem messageData_sequence_protocol (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind) (bytes : Bytes)
    (notTunnel : row.tunnel = false) (phase : row.receiving.phase ≠ .body) :
    messageData c state id row bytes = connectionError state .frameUnexpected ∧
      Http3Spec.Err.conn .frameUnexpected ∈
        (Http3Spec.msgFrame kind (receivingMeaning row interim)
          Http3Spec.FrameType.data bytes.length []).1 := by
  constructor
  · simp [messageData, notTunnel, phase]
  · cases interim <;> cases phaseEq : row.receiving.phase <;>
      simp_all [Http3Spec.msgFrame, receivingMeaning]

/-- One actual DATA observation either makes the protocol's message-state
transition, delivers tunnel bytes, or selects an error in its verdict. -/
inductive DataRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (kind : Http3Spec.MsgKind) (bytes : Bytes) : Connection → Prop where
  | sequence
      (error : Http3Spec.Err.conn .frameUnexpected ∈
        (Http3Spec.msgFrame kind (receivingMeaning row interim)
          Http3Spec.FrameType.data bytes.length []).1) :
      DataRefines c state id row interim kind bytes (connectionError state .frameUnexpected)
  | length
      (error : Http3Spec.msgErr ∈
        (Http3Spec.msgFrame kind (receivingMeaning row interim)
          Http3Spec.FrameType.data bytes.length []).2.1) :
      DataRefines c state id row interim kind bytes (cancelStream c state id .message)
  | tunnel
      (meaning : Http3Spec.msgFrame kind (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length [] = ([], [], receivingMeaning row interim)) :
      DataRefines c state id row interim kind bytes (emit state [] [.data id bytes])
  | content
      (allowed : (Http3Spec.msgFrame kind (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).1 = [])
      (next : (Http3Spec.msgFrame kind (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).2.2 =
          receivingMeaning { row with receiving :=
            { row.receiving with content := row.receiving.content + bytes.length } } interim) :
      DataRefines c state id row interim kind bytes
        (emit (putStream state id { row with receiving :=
          { row.receiving with content := row.receiving.content + bytes.length } }) [] [.data id bytes])

theorem messageData_protocol (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind) (bytes : Bytes)
    (declaration : ReceivedDeclaration row) :
    DataRefines c state id row interim kind bytes (messageData c state id row bytes) := by
  classical
  by_cases tunnel : row.tunnel = true
  · rw [tunnel_data c state id row bytes tunnel]
    apply DataRefines.tunnel
    exact tunnel_data_protocol kind _ bytes.length tunnel
  · have notTunnel : row.tunnel = false := Bool.eq_false_iff.mpr tunnel
    by_cases body : row.receiving.phase = .body
    · obtain ⟨allowed, next, selected⟩ :=
        messageData_body_protocol c state id row interim kind bytes declaration body notTunnel
      rw [selected]
      split
      · exact DataRefines.length (by assumption)
      · exact DataRefines.content allowed next
    · obtain ⟨selected, error⟩ :=
        messageData_sequence_protocol c state id row interim kind bytes notTunnel body
      rw [selected]
      exact DataRefines.sequence error

theorem trailer_admission_protocol (row : Stream) (interim : Bool)
    (kind : Http3Spec.MsgKind) (fields : List FieldLine) (response : Bool) (size : Nat)
    (declaration : ReceivedDeclaration row) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false) :
    (Fields fields response true ∧ LengthComplete row row.receiving) ↔
      let protocol := Http3Spec.msgFrame kind (receivingMeaning row interim)
        Http3Spec.FrameType.headers size (protocolFields fields)
      protocol.1 = [] ∧ protocol.2.1 = [] := by
  rw [trailer_fields_iff_protocol, length_complete_meaning row interim declaration notTunnel]
  have tunnel : (receivingMeaning row interim).tunnel = false := notTunnel
  have phase : (receivingMeaning row interim).phase = .body := by
    simp [receivingMeaning, body]
  have optional : (Http3Spec.trailersCheck (protocolFields fields)).may = false := rfl
  cases bad : (Http3Spec.trailersCheck (protocolFields fields)).must <;>
    cases ending : Http3Spec.endOfMessage (receivingMeaning row interim) <;>
    simp [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data, bad, optional, Http3Spec.errIf, ending]

theorem endOfMessage_error (message : Http3Spec.MsgState) :
    Http3Spec.endOfMessage message = ([], []) ∨
      Http3Spec.msgErr ∈ (Http3Spec.endOfMessage message).1 ++
        (Http3Spec.endOfMessage message).2 := by
  cases length : message.contentLength with
  | none => simp [Http3Spec.endOfMessage, length]
  | some amount =>
    by_cases equal : message.dataLen = amount
    · simp [Http3Spec.endOfMessage, length, equal]
    · cases strict : message.clStrict <;>
        simp [Http3Spec.endOfMessage, length, equal, strict]

theorem trailer_error_protocol (row : Stream) (interim : Bool)
    (kind : Http3Spec.MsgKind) (fields : List FieldLine) (response : Bool) (size : Nat)
    (declaration : ReceivedDeclaration row) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false)
    (rejected : ¬ (Fields fields response true ∧ LengthComplete row row.receiving)) :
    let protocol := Http3Spec.msgFrame kind (receivingMeaning row interim)
      Http3Spec.FrameType.headers size (protocolFields fields)
    Http3Spec.msgErr ∈ protocol.1 ++ protocol.2.1 := by
  have tunnel : (receivingMeaning row interim).tunnel = false := notTunnel
  have phase : (receivingMeaning row interim).phase = .body := by
    simp [receivingMeaning, body]
  have optional : (Http3Spec.trailersCheck (protocolFields fields)).may = false := rfl
  by_cases bad : (Http3Spec.trailersCheck (protocolFields fields)).must = true
  · simp [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data, bad, Http3Spec.errIf]
  · have good : (Http3Spec.trailersCheck (protocolFields fields)).must = false :=
      Bool.eq_false_iff.mpr bad
    have malformed : ¬ LengthComplete row row.receiving := by
      intro complete
      exact rejected ⟨(trailer_fields_iff_protocol fields response).mpr good, complete⟩
    rcases endOfMessage_error (receivingMeaning row interim) with complete | error
    · exact False.elim (malformed ((length_complete_meaning row interim declaration notTunnel).mpr complete))
    · simpa [Http3Spec.msgFrame, tunnel, phase, Http3Spec.FrameType.headers,
        Http3Spec.FrameType.data, good, optional, Http3Spec.errIf] using error

/-- Trailer field grammar and end-of-content errors are interpreted by
the protocol itself. The engine rejects optional malformed-message cases. -/
theorem messageHeaders_body_protocol (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (raw : List FieldLine) (repair : Bool) (size : Nat)
    (declaration : ReceivedDeclaration row) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    let protocol := Http3Spec.msgFrame kind (receivingMeaning row interim)
      Http3Spec.FrameType.headers size (protocolFields fields)
    let changed := { row with receiving := { row.receiving with phase := .trailers } }
    protocol.2.2 = receivingMeaning changed interim ∧
      messageHeaders c state id row raw repair =
        if protocol.1 = [] ∧ protocol.2.1 = [] then
          emit (putStream state id changed) [] [.trailers id (applicationFields fields)]
        else cancelStream c state id .message := by
  classical
  dsimp only
  constructor
  · simp [Http3Spec.msgFrame, receivingMeaning, body, notTunnel,
      Http3Spec.FrameType.headers, Http3Spec.FrameType.data]
  · have same := trailer_admission_protocol row interim kind
      (if repair then repairFields (normalize raw) else normalize raw)
      (decide (ReceivingResponse c row)) size declaration body notTunnel
    simp only [messageHeaders, within, notTunnel, body, Bool.false_eq_true, ite_false]
    simp only [same]

/-- At a clean FIN, a retained content-length mismatch produces the
same stream error named by the protocol's end-of-message verdict. -/
theorem finish_mismatch_protocol (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (interim : Bool) (kind : Http3Spec.MsgKind)
    (connection : Http3Spec.ConnState) (rejected : Bool)
    (makeStream : Http3Spec.MsgState → Http3Spec.StreamState)
    (declaration : ReceivedDeclaration row)
    (streamKind : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (open_ : row.receivingOpen = true) (body : row.receiving.phase = .body)
    (notTunnel : row.tunnel = false) (incomplete : ¬ LengthComplete row row.receiving) :
    processFinish c state id row =
      cancelStream c (putStream state id { row with receivingOpen := false }) id .message ∧
    let protocol := Http3Spec.messageFinish connection kind (receivingMeaning row interim)
      rejected makeStream []
    Http3Spec.msgErr ∈ protocol.must ++ protocol.may := by
  constructor
  · rcases streamKind with request | ⟨push, pushed⟩
    · simp [processFinish, request, open_, body, incomplete]
    · simp [processFinish, pushed, open_, body, incomplete]
  · have tunnel : (receivingMeaning row interim).tunnel = false := notTunnel
    have phase : (receivingMeaning row interim).phase = .body := by
      simp [receivingMeaning, body]
    rcases endOfMessage_error (receivingMeaning row interim) with complete | error
    · exact False.elim (incomplete ((length_complete_meaning row interim declaration notTunnel).mpr complete))
    · simpa [Http3Spec.messageFinish, tunnel, phase, Http3Spec.errIf] using error

#print axioms received_declaration
#print axioms length_complete_meaning
#print axioms data_length_error
#print axioms messageData_body_protocol
#print axioms messageData_protocol
#print axioms trailer_admission_protocol
#print axioms trailer_error_protocol
#print axioms messageHeaders_body_protocol
#print axioms finish_mismatch_protocol

end Http3Engine.Refinement
