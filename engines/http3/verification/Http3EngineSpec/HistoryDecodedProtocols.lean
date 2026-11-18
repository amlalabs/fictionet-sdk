import Http3EngineSpec.HistoryPromiseProtocols

namespace Http3Engine.Refinement

inductive DecodedHeadersProtocolAt (limits : Qpack.Limits) (c : Config) (state : Connection) (history : List Http3Spec.PushReception)
    (id : Nat) (row : Stream) (sec : Section) (body payload : Bytes)
    (excess recover interim : Bool) : Connection → Prop where
  | decompression
      (error : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.error Qpack.dfConnection)) :
      DecodedHeadersProtocolAt limits c state history id row sec body payload excess recover interim
        (connectionError state .decompression)
  | oversized
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized) :
      DecodedHeadersProtocolAt limits c state history id row sec body payload excess recover interim
        (oversizedHeaders c state id row)
  | message (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.decoded sec.required fields))
      (acknowledged : pendingAcknowledgments (acknowledgedSection state id sec) =
        (({ sectionContext c state with toAck := pendingAcknowledgments state }).afterSection id
          (.decoded sec.required fields)).toAck)
      (meaning : HeadersProtocolAt c (acknowledgedSection state id sec) history id row interim
        payload fields recover next) :
      DecodedHeadersProtocolAt limits c state history id row sec body payload excess recover interim next

theorem decoded_headers_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row) (bounded : VarInt id)
    {limits : Qpack.Limits} {sec : Section} {body payload : Bytes} {excess recover interim : Bool}
    (joined : DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim next) :
    DecodedHeadersProtocolAt limits c state history id row sec body payload excess recover interim next := by
  cases joined with
  | decompression error => exact .decompression error
  | oversized certificate => exact .oversized certificate
  | message fields references decoded allowed acknowledged meaning =>
      exact .message fields references decoded allowed acknowledged
        (headers_protocol_restore_history (historyValid.acknowledged id sec)
          (facts.acknowledged sec bounded) meaning)

theorem decoded_promise_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id push : Nat} {row : Stream} {limits : Qpack.Limits} {sec : Section} {body block : Bytes}
    {message : Http3Spec.MsgState} {wire : Http3Spec.RawFrame} {excess recover : Bool}
    (client : c.role = .client) (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false)
    (joined : DecodedPromiseProtocolRefines limits c state id push row sec body
      (promiseSnapshot c state) message wire excess recover next) :
    DecodedPromiseProtocolRefines limits c state id push row sec body
      { promiseSnapshot c state with receivedPushes := history } message wire excess recover next := by
  cases joined with
  | decompression error => exact .decompression error
  | oversized certificate => exact .oversized certificate
  | promise fields references decoded allowed acknowledged meaning =>
      refine .promise fields references decoded allowed acknowledged ?_
      rw [← acknowledged_snapshot c state id sec] at meaning ⊢
      exact promise_protocol_restore_history (historyValid.acknowledged id sec)
        client bounded parsed notTunnel meaning

#print axioms decoded_headers_restore_history
#print axioms decoded_promise_restore_history

end Http3Engine.Refinement

