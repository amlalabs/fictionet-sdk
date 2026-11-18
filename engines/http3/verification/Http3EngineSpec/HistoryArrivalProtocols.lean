import Http3EngineSpec.HistoryDecodedProtocols
import Http3EngineSpec.HeadersArrivalProtocolRefinement
import Http3EngineSpec.PromiseArrivalProtocolRefinement

namespace Http3Engine.Refinement

open Classical

inductive HeadersArrivalProtocolAt (limits : Qpack.Limits) (c : Config) (state : Connection) (history : List Http3Spec.PushReception)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover interim : Bool) : Connection → Prop where
  | placement
      (error : Http3Spec.Err.conn .frameUnexpected ∈
        (Http3Spec.msgFrame (receivingMessageKind c row) (receivingMeaning row interim)
          raw.type raw.payload.length []).1) :
      HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim
        (connectionError state .frameUnexpected)
  | prefix (bytes : Bytes)
      (payload : FieldPayload raw (.headers sec) bytes)
      (error : Qpack.SectionOutcomeAllowed limits ⟨excess⟩ (sectionContext c state) id bytes
        (.error Qpack.dfConnection)) :
      HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim
        (connectionError state .decompression)
  | oversized (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈
        Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest) :
      HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim
        (oversizedHeaders c state id row)
  | waiting (bytes rest : Bytes)
      (payload : FieldPayload raw (.headers sec) bytes)
      (protocol : Qpack.decodeSection limits ⟨excess⟩ (sectionContext c state) id bytes =
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
          .error Qpack.dfConnection else .blocked ⟨id, sec.required, sec.base, rest⟩) :
      HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim
        (if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.headers sec)] })) then
          connectionError (putStream state id { row with pending := [.frame (.headers sec)] }) .decompression
         else putStream state id { row with pending := [.frame (.headers sec)] })
  | interpreted (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (protocol : BoundedSectionRefines limits ⟨excess⟩ (sectionContext c state) id bytes sec
        (settingsValues c.localSettings).fields
        (decodeWithMaximum normativeStaticTable state.qpack.decoding sec (settingsValues c.localSettings).fields))
      (message : DecodedHeadersProtocolAt limits c state history id row sec rest raw.payload
        excess recover interim next) :
      HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim next

inductive PromiseArrivalProtocolAt (limits : Qpack.Limits) (c : Config) (state : Connection) (history : List Http3Spec.PushReception)
    (id push : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover : Bool) : Connection → Prop where
  | prefix (bytes : Bytes)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (error : Qpack.SectionOutcomeAllowed limits ⟨excess⟩ (sectionContext c state) id bytes
        (.error Qpack.dfConnection)) :
      PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover
        (connectionError state .decompression)
  | oversized (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈
        Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest) :
      PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover
        (oversizedHeaders c state id row)
  | waiting (bytes rest : Bytes)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (protocol : Qpack.decodeSection limits ⟨excess⟩ (sectionContext c state) id bytes =
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.pushPromise push sec)] })) then
          .error Qpack.dfConnection else .blocked ⟨id, sec.required, sec.base, rest⟩) :
      PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover
        (if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame (.pushPromise push sec)] })) then
          connectionError (putStream state id { row with pending := [.frame (.pushPromise push sec)] }) .decompression
         else putStream state id { row with pending := [.frame (.pushPromise push sec)] })
  | interpreted (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.pushPromise push sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (protocol : BoundedSectionRefines limits ⟨excess⟩ (sectionContext c state) id bytes sec
        (settingsValues c.localSettings).fields
        (decodeWithMaximum normativeStaticTable state.qpack.decoding sec (settingsValues c.localSettings).fields))
      (message : DecodedPromiseProtocolRefines limits c state id push row sec rest
        { promiseSnapshot c state with receivedPushes := history } (receivingMeaning row) raw excess recover next) :
      PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover next

theorem headers_arrival_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row) (bounded : VarInt id)
    {limits : Qpack.Limits} {raw : Http3Spec.RawFrame} {sec : Section} {excess recover interim : Bool}
    (joined : HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim next) :
    HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim next := by
  cases joined with
  | placement error => exact .placement error
  | «prefix» bytes payload error => exact .prefix bytes payload error
  | oversized bytes rest pfx payload read permission => exact .oversized bytes rest pfx payload read permission
  | waiting bytes rest payload protocol => exact .waiting bytes rest payload protocol
  | interpreted bytes rest pfx payload read protocol message =>
      exact .interpreted bytes rest pfx payload read protocol
        (decoded_headers_restore_history historyValid facts bounded message)

theorem promise_arrival_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id push : Nat} {row : Stream} (client : c.role = .client) (bounded : VarInt push)
    (notTunnel : row.tunnel = false)
    {limits : Qpack.Limits} {raw : Http3Spec.RawFrame} {sec : Section} {excess recover : Bool}
    (joined : PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover next) :
    PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover next := by
  cases joined with
  | «prefix» bytes payload error => exact .prefix bytes payload error
  | oversized bytes rest pfx payload read permission => exact .oversized bytes rest pfx payload read permission
  | waiting bytes rest payload protocol => exact .waiting bytes rest payload protocol
  | interpreted bytes rest pfx payload read protocol message =>
      exact .interpreted bytes rest pfx payload read protocol
        (decoded_promise_restore_history historyValid client bounded (promise_payload_clean payload).1 notTunnel message)

#print axioms headers_arrival_restore_history
#print axioms promise_arrival_restore_history

end Http3Engine.Refinement
