import Http3EngineSpec.HeaderProtocolRules

namespace Http3Engine.Refinement

open Classical

noncomputable def headersVerdict (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool) : Http3Spec.Verdict :=
  Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
    (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover)

theorem checked_stream_next (connection : Http3Spec.ConnState) (stream : Http3Spec.StreamState)
    (event : Http3Spec.Event) :
    (Http3Spec.checkedStreamStep connection stream event).next.2 =
      (Http3Spec.streamStep connection stream event).next.2 := by
  unfold Http3Spec.checkedStreamStep Http3Spec.checkPushResult
  split <;> rfl

inductive HeadersProtocolRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool) : Connection → Prop where
  | sequence (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover)
      (.connError .frameUnexpected)) :
      HeadersProtocolRefines c state id row interim payload raw recover (connectionError state .frameUnexpected)
  | malformed (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover)
      (.streamError .messageError)) :
      HeadersProtocolRefines c state id row interim payload raw recover (cancelStream c state id .message)
  | request (direction : ¬ ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (next : (headersVerdict c state id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning
          (requestHeaderRow row (if recover then repairFields (normalize raw) else normalize raw)) false))
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) .ok) :
      HeadersProtocolRefines c state id row interim payload raw recover
        (requestHeaderOutput state id row (if recover then repairFields (normalize raw) else normalize raw))
  | informational (status : Nat)
      (direction : ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (parsed : Http3Spec.statusOf (protocolFields
        (if recover then repairFields (normalize raw) else normalize raw)) = some status)
      (small : status < 200)
      (next : (headersVerdict c state id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning row true))
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) .ok) :
      HeadersProtocolRefines c state id row interim payload raw recover
        (emit state [] [.informational id status
          (applicationFields (if recover then repairFields (normalize raw) else normalize raw))])
  | response (status : Nat)
      (direction : ReceivingResponse c row) (initial : row.receiving.phase = .initial)
      (parsed : Http3Spec.statusOf (protocolFields
        (if recover then repairFields (normalize raw) else normalize raw)) = some status)
      (final : 200 ≤ status)
      (next : (headersVerdict c state id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning
          (responseHeaderRow row (if recover then repairFields (normalize raw) else normalize raw) status) false))
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) .ok) :
      HeadersProtocolRefines c state id row interim payload raw recover
        (responseHeaderOutput c state id row
          (if recover then repairFields (normalize raw) else normalize raw) status)
  | trailers (body : row.receiving.phase = .body)
      (next : (headersVerdict c state id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning (trailerHeaderRow row) interim))
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) .ok) :
      HeadersProtocolRefines c state id row interim payload raw recover
        (emit (putStream state id (trailerHeaderRow row)) []
          [.trailers id (applicationFields (if recover then repairFields (normalize raw) else normalize raw))])

/-- The certificates describe retained rows, declared lengths, actual
promised methods, and the current rejection window. They also hold at the
internal ACK state, which need not itself be a Run boundary. -/
theorem headers_protocol_refines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool)
    (responses : ResponseState state) (found : state.streams id = some row)
    (declaration : ReceivedDeclaration row) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (method : ∀ push, row.kind = .push push →
      Http3Spec.promisedMethod (promiseSnapshot c state).promised push = (receivingMeaning row interim).method)
    (rejection : (match receivingStream c id row (receivingMeaning row interim) with
      | .request sid _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway sid
      | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
      | _ => false) = false)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    HeadersProtocolRefines c state id row interim payload raw recover
      (messageHeaders c state id row raw recover) := by
  let fields := if recover then repairFields (normalize raw) else normalize raw
  have checked := responses id row found
  have refresh : Http3Spec.refreshStream (promiseSnapshot c state)
      (receivingStream c id row (receivingMeaning row interim)) =
      receivingStream c id row (receivingMeaning row interim) := by
    rcases message with request | ⟨push, pushed⟩
    · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.refreshStream]
    · simp only [receivingStream, pushed, Http3Spec.refreshStream]
      exact checked_push_refresh row interim _ push checked (method push pushed)
  have expansion : headersVerdict c state id row interim payload raw recover =
      Http3Spec.checkedStreamStep (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim))
        (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover) := by
    unfold headersVerdict
    rw [Http3Spec.step_checked_stream _ _
      (.decodedFrame ⟨Http3Spec.FrameType.headers, payload⟩ raw recover) trivial, refresh]
  obtain ⟨required, permitted, noPush, rejected, next⟩ :=
    headers_stream_summary c state id row interim payload raw recover message
  have successor (changed : Stream) (nextInterim : Bool)
      (meaning : (headerRules c row interim fields payload.length).2.2 = receivingMeaning changed nextInterim) :
      (headersVerdict c state id row interim payload raw recover).next.2 =
        receivingStream c id row (receivingMeaning changed nextInterim) := by
    rw [expansion, checked_stream_next, next, meaning]
  have bad (error : Http3Spec.msgErr ∈ (headerRules c row interim fields payload.length).1 ++
      (headerRules c row interim fields payload.length).2.1) :
      Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) (.streamError .messageError) := by
    rw [expansion]
    apply Http3Spec.checked_stream_stream_error
    refine ⟨Or.inl ?_, ?_, noPush⟩
    · rcases List.mem_append.mp error with must | may
      · exact List.mem_append_left _ (required.symm ▸ must)
      · exact List.mem_append_right _ (permitted _ may)
    · rw [required]
      exact header_error_no_connection _ _ _ _ _ error
  have sequence (error : Http3Spec.Err.conn .frameUnexpected ∈
      (headerRules c row interim fields payload.length).1) :
      Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) (.connError .frameUnexpected) := by
    rw [expansion]
    apply Http3Spec.checked_stream_connection
    exact Or.inl (List.mem_append_left _ (required.symm ▸ error))
  have good (clean : (headerRules c row interim fields payload.length).1 = [])
      (changed : Stream) (nextInterim : Bool)
      (meaning : (headerRules c row interim fields payload.length).2.2 = receivingMeaning changed nextInterim)
      (nextChecked : CheckedReceiving changed) (nextDeclaration : ReceivedDeclaration changed)
      (nextLive : changed.receivingOpen = true) (nextKind : changed.kind = row.kind)
      (nextMethod : ∀ push, row.kind = .push push →
        Http3Spec.promisedMethod (promiseSnapshot c state).promised push = (receivingMeaning changed nextInterim).method) :
      Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) .ok := by
    rw [expansion]
    apply Http3Spec.checked_stream_ok
    · exact ⟨required.trans clean, noPush, rejected.trans rejection⟩
    · intro push nextMessage selected
      rw [next] at selected ⊢
      change (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
        ⟨push, nextMessage, false⟩).1 = []
      rcases message with request | ⟨actualPush, pushed⟩
      · cases role : c.role <;> simp [receivingStream, request, role] at selected
      · simp only [receivingStream, pushed, Http3Spec.StreamState.push.injEq] at selected
        obtain ⟨rfl, rfl⟩ := selected
        rw [meaning]
        exact checked_push_deferred changed nextInterim _ actualPush false nextChecked nextDeclaration
          nextLive (nextKind.trans pushed) (nextMethod actualPush pushed) (by simp)
  have preserved := responses.messageHeaders c id row raw recover checked message
  by_cases tunnel : row.tunnel = true
  · have effect : messageHeaders c state id row raw recover = connectionError state .frameUnexpected := by
      simp [messageHeaders, within, tunnel]
    rw [effect]
    apply HeadersProtocolRefines.sequence
    apply sequence
    simp [headerRules, Http3Spec.msgFrame, receivingMeaning, tunnel, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]
  · have notTunnel : row.tunnel = false := Bool.eq_false_iff.mpr tunnel
    by_cases initial : row.receiving.phase = .initial
    · have rules := header_rules_initial c row interim fields payload.length checked initial notTunnel
      have selected := messageHeaders_initial_refines c state id row raw recover interim initial notTunnel within
      generalize effect : messageHeaders c state id row raw recover = result at selected preserved ⊢
      cases selected with
      | rejected error =>
        apply HeadersProtocolRefines.malformed
        apply bad
        simpa only [rules] using error
      | request direction clean meaning =>
        apply HeadersProtocolRefines.request direction initial
          (successor _ false (rules.symm ▸ meaning))
        apply good (rules.symm ▸ clean) (requestHeaderRow row fields) false (rules.symm ▸ meaning)
        · exact preserved id _ (by simp [requestHeaderOutput, emit, putStream, fields])
        · rfl
        · exact live
        · rfl
        · intro push pushed
          exact False.elim (direction (Or.inr ⟨push, pushed⟩))
      | informational status direction parsed small clean meaning =>
        apply HeadersProtocolRefines.informational status direction initial parsed small
          (successor row true
            ((rules.symm ▸ meaning).trans (checked_initial_meaning checked initial notTunnel true).symm))
        apply good (rules.symm ▸ clean) row true
          ((rules.symm ▸ meaning).trans (checked_initial_meaning checked initial notTunnel true).symm)
          checked declaration live rfl
        exact method
      | response status direction parsed final clean meaning =>
        apply HeadersProtocolRefines.response status direction initial parsed final
          (successor _ false (rules.symm ▸ meaning))
        apply good (rules.symm ▸ clean) (responseHeaderRow row fields status) false (rules.symm ▸ meaning)
        · exact preserved id _ (by simp [responseHeaderOutput, emit, putStream, fields])
        · rfl
        · exact live
        · rfl
        · exact method
    · have rules := header_rules_later c row interim fields payload.length initial
      have selected := messageHeaders_refines c state id row raw recover interim payload.length declaration within
      generalize effect : messageHeaders c state id row raw recover = result at selected preserved ⊢
      cases selected with
      | initial phase _ => exact False.elim (initial phase)
      | sequence error =>
        apply HeadersProtocolRefines.sequence
        apply sequence
        simpa only [rules] using error
      | malformed error =>
        apply HeadersProtocolRefines.malformed
        apply bad
        simpa only [rules] using error
      | trailers body clean meaning =>
        apply HeadersProtocolRefines.trailers body (successor _ interim (rules.symm ▸ meaning))
        apply good (rules.symm ▸ clean) (trailerHeaderRow row) interim (rules.symm ▸ meaning)
        · exact preserved id _ (by simp [emit, putStream])
        · exact declaration
        · exact live
        · rfl
        · exact method

/-- A real reached live message row supplies every certificate, including
the promised method and current GOAWAY/usability decision. The decoded raw
fields and original payload remain the input to the complete protocol step. -/
theorem run_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (interim : Bool) (payload : Bytes) (raw : List FieldLine) (recover : Bool)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    HeadersProtocolRefines c state id row interim payload raw recover
      (messageHeaders c state id row raw recover) := by
  apply headers_protocol_refines c state id row interim payload raw recover
    (run_checked_receiving execution) found (run_received_declaration execution id row found) live message
  · intro push pushed
    exact (run_push_method configuration execution
      (run_receiving_push_client execution found pushed live) found pushed interim).symm
  · exact run_receiving_rejection_clear configuration execution found live message interim
  · exact within

#print axioms headers_protocol_refines
#print axioms checked_stream_next
#print axioms run_headers_protocol_refines

end Http3Engine.Refinement
