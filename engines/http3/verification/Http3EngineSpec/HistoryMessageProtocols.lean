import Http3EngineSpec.PendingProtocolContext
import Http3EngineSpec.DataProtocolRefinement
import Http3EngineSpec.ReceivingHistory

namespace Http3Engine.Refinement

theorem ReceivingHistory.message_allowed {c : Config} {state : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row) (interim : Bool)
    (event : Http3Spec.Event) (input : Http3Spec.MessageInput event) (notPromise : Http3Spec.NotPromiseInput event)
    (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim)) event) outcome) :
    Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
      (receivingStream c id row (receivingMeaning row interim)) event) outcome := by
  exact Http3Spec.message_step_history_allowed (promiseSnapshot c state) history _ event outcome
    (receiving_stream_message_state c id row interim facts.message) input notPromise
    (facts.refreshed interim) (historyValid.message_unended facts.found facts.live facts.message interim) simple allowed

theorem message_history_next_stream (connection : Http3Spec.ConnState)
    (history : List Http3Spec.PushReception) (stream : Http3Spec.StreamState) (event : Http3Spec.Event)
    (source : Http3Spec.MessageState stream) (input : Http3Spec.MessageInput event)
    (notPromise : Http3Spec.NotPromiseInput event) (refreshed : Http3Spec.refreshStream connection stream = stream) :
    (Http3Spec.step { connection with receivedPushes := history } stream event).next.2 =
      (Http3Spec.step { connection with receivedPushes := [] } stream event).next.2 := by
  have checked : Http3Spec.CheckedStreamEvent event := by
    cases event <;> simp only [Http3Spec.MessageInput] at input
    all_goals trivial
  have expansion (saved : List Http3Spec.PushReception) :
      (Http3Spec.step { connection with receivedPushes := saved } stream event).next.2 =
        (Http3Spec.streamStep { connection with receivedPushes := saved } stream event).next.2 := by
    rw [Http3Spec.step_checked_stream _ _ _ checked, Http3Spec.refresh_stream_history_independent,
      refreshed, checked_stream_next]
  rw [expansion history, expansion []]
  simpa only [Http3Spec.withoutPushHistory] using congrArg (fun verdict : Http3Spec.Verdict => verdict.next.2)
    (Http3Spec.message_stream_history_independent connection history stream event source input notPromise)

theorem headers_not_promise (payload : Bytes) (raw : List FieldLine) (recover : Bool) :
    Http3Spec.NotPromiseInput (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover) := by
  simp [Http3Spec.NotPromiseInput, Http3Spec.checkPayload, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.data, Http3Spec.isReservedH2FrameType]

noncomputable def headersVerdictAt (c : Config) (state : Connection)
    (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool) : Http3Spec.Verdict :=
  Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
    (receivingStream c id row (receivingMeaning row interim))
    (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover)

inductive HeadersProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool) : Connection → Prop where
  | sequence (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover)
      (.connError .frameUnexpected)) :
      HeadersProtocolAt c state history id row interim payload raw recover (connectionError state .frameUnexpected)
  | malformed (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover)
      (.streamError .messageError)) :
      HeadersProtocolAt c state history id row interim payload raw recover (cancelStream c state id .message)
  | request (direction : ¬ ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (next : (headersVerdictAt c state history id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning
          (requestHeaderRow row (if recover then repairFields (normalize raw) else normalize raw)) false))
      (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover) .ok) :
      HeadersProtocolAt c state history id row interim payload raw recover
        (requestHeaderOutput state id row (if recover then repairFields (normalize raw) else normalize raw))
  | informational (status : Nat)
      (direction : ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (parsed : Http3Spec.statusOf (protocolFields
        (if recover then repairFields (normalize raw) else normalize raw)) = some status)
      (small : status < 200)
      (next : (headersVerdictAt c state history id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning row true))
      (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover) .ok) :
      HeadersProtocolAt c state history id row interim payload raw recover
        (emit state [] [.informational id status
          (applicationFields (if recover then repairFields (normalize raw) else normalize raw))])
  | response (status : Nat)
      (direction : ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (parsed : Http3Spec.statusOf (protocolFields
        (if recover then repairFields (normalize raw) else normalize raw)) = some status)
      (final : 200 ≤ status)
      (next : (headersVerdictAt c state history id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning
          (responseHeaderRow row (if recover then repairFields (normalize raw) else normalize raw) status) false))
      (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover) .ok) :
      HeadersProtocolAt c state history id row interim payload raw recover
        (responseHeaderOutput c state id row
          (if recover then repairFields (normalize raw) else normalize raw) status)
  | trailers (body : row.receiving.phase = .body)
      (next : (headersVerdictAt c state history id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning (trailerHeaderRow row) interim))
      (allowed : Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover) .ok) :
      HeadersProtocolAt c state history id row interim payload raw recover
        (emit (putStream state id (trailerHeaderRow row)) []
          [.trailers id (applicationFields (if recover then repairFields (normalize raw) else normalize raw))])


inductive DataProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (interim : Bool) (bytes : Bytes) : Connection → Prop where
  | sequence (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) (.connError .frameUnexpected)) :
      DataProtocolAt c state history id row interim bytes (connectionError state .frameUnexpected)
  | length (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) (.streamError .messageError)) :
      DataProtocolAt c state history id row interim bytes (cancelStream c state id .message)
  | tunnel (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) .ok) :
      DataProtocolAt c state history id row interim bytes (emit state [] [.data id bytes])
  | content (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) .ok)
      (nextMeaning : (Http3Spec.msgFrame .request (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).2.2 =
          receivingMeaning { row with receiving :=
            { row.receiving with content := row.receiving.content + bytes.length } } interim) :
      DataProtocolAt c state history id row interim bytes
        (emit (putStream state id { row with receiving :=
          { row.receiving with content := row.receiving.content + bytes.length } }) [] [.data id bytes])


inductive FinishProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (interim : Bool) : Connection → Prop where
  | incomplete (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) (.streamError .requestIncomplete)) :
      FinishProtocolAt c state history id row interim
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .requestIncomplete)
  | malformed (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) (.streamError .messageError)) :
      FinishProtocolAt c state history id row interim
        (cancelStream c (putStream state id { row with receivingOpen := false }) id .message)
  | complete (allowed : Http3Spec.Allowed
      (Http3Spec.step { promiseSnapshot c state with receivedPushes := history } (receivingStream c id row (receivingMeaning row interim))
        (.finish [])) .ok) :
      FinishProtocolAt c state history id row interim (finishMessageOutput state id row)


theorem headers_protocol_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row)
    {interim : Bool} {payload : Bytes} {raw : List FieldLine} {recover : Bool}
    (joined : HeadersProtocolRefines c state id row interim payload raw recover next) :
    HeadersProtocolAt c state history id row interim payload raw recover next := by
  have permission (outcome : Http3Spec.Outcome)
      (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) outcome) :
      Http3Spec.Allowed (headersVerdictAt c state history id row interim payload raw recover) outcome :=
    ReceivingHistory.message_allowed historyValid facts interim _ (by trivial) (headers_not_promise payload raw recover) outcome simple allowed
  have sameNext : (headersVerdictAt c state history id row interim payload raw recover).next.2 =
      (headersVerdict c state id row interim payload raw recover).next.2 :=
    message_history_next_stream (promiseSnapshot c state) history _ _
      (receiving_stream_message_state c id row interim facts.message) trivial
      (headers_not_promise payload raw recover) (facts.refreshed interim)
  cases joined with
  | sequence allowed => exact .sequence (permission _ (Or.inr (Or.inl ⟨_, rfl⟩)) allowed)
  | malformed allowed => exact .malformed (permission _ (Or.inr (Or.inr ⟨_, rfl⟩)) allowed)
  | request direction initial successor allowed =>
      exact .request direction initial (sameNext.trans successor) (permission _ (Or.inl rfl) allowed)
  | informational status direction initial parsed small successor allowed =>
      exact .informational status direction initial parsed small (sameNext.trans successor)
        (permission _ (Or.inl rfl) allowed)
  | response status direction initial parsed final successor allowed =>
      exact .response status direction initial parsed final (sameNext.trans successor)
        (permission _ (Or.inl rfl) allowed)
  | trailers body successor allowed =>
      exact .trailers body (sameNext.trans successor) (permission _ (Or.inl rfl) allowed)

theorem data_protocol_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row)
    {interim : Bool} {bytes : Bytes}
    (joined : DataProtocolRefines c state id row interim bytes next) :
    DataProtocolAt c state history id row interim bytes next := by
  have notPromise : Http3Spec.NotPromiseInput (.frame ⟨Http3Spec.FrameType.data, bytes⟩ []) := by
    simp [Http3Spec.NotPromiseInput, Http3Spec.checkPayload, Http3Spec.FrameType.data, Http3Spec.isReservedH2FrameType]
  have permission (outcome : Http3Spec.Outcome)
      (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) outcome) :
      Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) outcome :=
    ReceivingHistory.message_allowed historyValid facts interim _ (by trivial) notPromise outcome simple allowed
  cases joined with
  | sequence allowed => exact .sequence (permission _ (Or.inr (Or.inl ⟨_, rfl⟩)) allowed)
  | length allowed => exact .length (permission _ (Or.inr (Or.inr ⟨_, rfl⟩)) allowed)
  | tunnel allowed => exact .tunnel (permission _ (Or.inl rfl) allowed)
  | content allowed successor => exact .content (permission _ (Or.inl rfl) allowed) successor

theorem finish_protocol_restore_history {c : Config} {state next : Connection}
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (facts : MessageCertificates c state id row) {interim : Bool}
    (joined : FinishProtocolRefines c state id row interim next) :
    FinishProtocolAt c state history id row interim next := by
  have permission (outcome : Http3Spec.Outcome)
      (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.finish [])) outcome) :
      Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.finish [])) outcome :=
    ReceivingHistory.message_allowed historyValid facts interim (.finish []) (by trivial) (by trivial) outcome simple allowed
  cases joined with
  | incomplete allowed => exact .incomplete (permission _ (Or.inr (Or.inr ⟨_, rfl⟩)) allowed)
  | malformed allowed => exact .malformed (permission _ (Or.inr (Or.inr ⟨_, rfl⟩)) allowed)
  | complete allowed => exact .complete (permission _ (Or.inl rfl) allowed)

#print axioms ReceivingHistory.message_allowed
#print axioms message_history_next_stream
#print axioms headers_protocol_restore_history
#print axioms data_protocol_restore_history
#print axioms finish_protocol_restore_history

end Http3Engine.Refinement
