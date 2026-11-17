import Http3EngineSpec.ReceivingRequests

namespace Http3Engine.Refinement

def requestHeaderRow (row : Stream) (fields : List FieldLine) : Stream :=
  { row with
    receiving := { phase := .body, fields := fields, length := contentLength fields }
    requestFields := fields, processed := true }

noncomputable def responseHeaderRow (row : Stream) (fields : List FieldLine) (status : Nat) : Stream :=
  { row with
    receiving := { phase := .body, fields := fields, length := contentLength fields, status := some status }
    tunnel := @decide (SuccessfulConnect row status) (Classical.propDecidable _) }

noncomputable def requestHeaderOutput (state : Connection) (id : Nat) (row : Stream)
    (fields : List FieldLine) : Connection :=
  emit (putStream state id (requestHeaderRow row fields))
    (@ite (List Lower) (ExpectsContinue fields ∧ row.sending.phase = .initial)
      (Classical.propDecidable _) [.frame id (.headers (literalSection (statusFields 100)))] [])
    [.request id (applicationFields fields)]

noncomputable def responseHeaderOutput (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (fields : List FieldLine) (status : Nat) : Connection :=
  let changed := responseHeaderRow row fields status
  let delivery := match row.kind with
    | .push push => [.pushedResponse id push status (applicationFields fields)
        (@decide (c.http.cacheableResponse row.requestFields fields) (Classical.propDecidable _))]
    | _ => [.response id status (applicationFields fields)]
  emit (putStream state id changed) [] (delivery ++ if changed.tunnel then [.tunnel id] else [])

noncomputable def initialHeaderProtocol (c : Config) (row : Stream) (interim : Bool)
    (fields : List FieldLine) : List Http3Spec.Err × List Http3Spec.Err × Http3Spec.MsgState := by
  classical
  exact Http3Spec.headerSection
    (if ReceivingResponse c row then responseMessageKind row else .request)
    (initialMessageMeaning row interim) (protocolFields fields)
    (fun scheme => decide (c.http.mandatoryAuthority scheme))

/-- Initial field-section delivery chooses a protocol error, delivers an
informational response, or installs exactly the protocol's next message state.
Each successful alternative also fixes the complete automatic output. -/
inductive InitialHeadersRefine (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (fields : List FieldLine) : Connection → Prop where
  | rejected
      (error : Http3Spec.msgErr ∈ (initialHeaderProtocol c row interim fields).1 ++
        (initialHeaderProtocol c row interim fields).2.1) :
      InitialHeadersRefine c state id row interim fields (cancelStream c state id .message)
  | request
      (direction : ¬ ReceivingResponse c row)
      (allowed : (initialHeaderProtocol c row interim fields).1 = [])
      (next : (initialHeaderProtocol c row interim fields).2.2 =
        receivingMeaning (requestHeaderRow row fields) false) :
      InitialHeadersRefine c state id row interim fields (requestHeaderOutput state id row fields)
  | informational (status : Nat)
      (direction : ReceivingResponse c row)
      (parsed : Http3Spec.statusOf (protocolFields fields) = some status)
      (small : status < 200)
      (allowed : (initialHeaderProtocol c row interim fields).1 = [])
      (next : (initialHeaderProtocol c row interim fields).2.2 = initialMessageMeaning row true) :
      InitialHeadersRefine c state id row interim fields
        (emit state [] [.informational id status (applicationFields fields)])
  | response (status : Nat)
      (direction : ReceivingResponse c row)
      (parsed : Http3Spec.statusOf (protocolFields fields) = some status)
      (final : 200 ≤ status)
      (allowed : (initialHeaderProtocol c row interim fields).1 = [])
      (next : (initialHeaderProtocol c row interim fields).2.2 =
        receivingMeaning (responseHeaderRow row fields status) false) :
      InitialHeadersRefine c state id row interim fields (responseHeaderOutput c state id row fields status)

theorem response_header_scheme_independent (row : Stream) (interim : Bool)
    (fields : List FieldLine) (mandatory : Bytes → Bool) :
    Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields) mandatory =
    Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields) := by
  unfold responseMessageKind
  split <;> rfl

theorem messageHeaders_initial_refines (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw) :
    InitialHeadersRefine c state id row interim
      (if repair then repairFields (normalize raw) else normalize raw)
      (messageHeaders c state id row raw repair) := by
  classical
  let fields := if repair then repairFields (normalize raw) else normalize raw
  by_cases response : ReceivingResponse c row
  · have meaning (lines : List FieldLine) : initialHeaderProtocol c row interim lines =
        Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
          (protocolFields lines) := by
      simp [initialHeaderProtocol, response, response_header_scheme_independent]
    cases selected : (values fields ":status").head?.bind decimal with
    | none =>
      obtain ⟨actual, error⟩ := messageHeaders_initial_response_rejected c state id row raw repair
        interim initial notTunnel response within (Or.inl selected)
      rw [actual]
      apply InitialHeadersRefine.rejected
      simpa only [meaning] using error
    | some status =>
      by_cases valid : ReceivingResponseFields (values row.requestFields ":method").head? fields status
      · by_cases small : status < 200
        · obtain ⟨actual, allowed, next⟩ := messageHeaders_initial_interim c state id row raw repair
            interim status initial notTunnel response within valid small
          rw [actual]
          apply InitialHeadersRefine.informational status response
            (receiving_response_status_protocol valid) small
          · simpa only [meaning] using allowed
          · simpa only [meaning] using next
        · have final : 200 ≤ status := by omega
          obtain ⟨actual, allowed, next⟩ := messageHeaders_initial_response c state id row raw repair
            interim status initial notTunnel response within valid final
          rw [actual]
          apply InitialHeadersRefine.response status response
            (receiving_response_status_protocol valid) final
          · simpa only [meaning] using allowed
          · simpa only [meaning, responseHeaderRow] using next
      · obtain ⟨actual, error⟩ := messageHeaders_initial_response_rejected c state id row raw repair
          interim initial notTunnel response within (Or.inr ⟨status, selected, valid⟩)
        rw [actual]
        apply InitialHeadersRefine.rejected
        simpa only [meaning] using error
  · by_cases valid : ReceivingRequestFields fields c.http.mandatoryAuthority
    · obtain ⟨actual, allowed, next⟩ := messageHeaders_initial_request c state id row raw repair
        interim initial notTunnel response within valid
      rw [actual]
      apply InitialHeadersRefine.request response
      · simpa only [initialHeaderProtocol, response, ite_false, fields] using allowed
      · simpa only [initialHeaderProtocol, response, ite_false, fields, requestHeaderRow] using next
    · obtain ⟨actual, error⟩ := messageHeaders_initial_request_rejected c state id row raw repair
        interim initial notTunnel response within valid
      rw [actual]
      apply InitialHeadersRefine.rejected
      simpa only [initialHeaderProtocol, response, ite_false, fields] using error

#print axioms response_header_scheme_independent
#print axioms messageHeaders_initial_refines

end Http3Engine.Refinement
