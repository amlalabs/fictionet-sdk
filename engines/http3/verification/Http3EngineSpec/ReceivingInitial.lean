import Http3EngineSpec.ReceivingHeaders
import Http3EngineSpec.ReceivingGrammar

namespace Http3Engine.Refinement

theorem response_grammar_error (row : Stream) (interim : Bool) (fields : List FieldLine)
    (bad : (Http3Spec.responseHeaderCheck (protocolFields fields)).must = true) :
    Http3Spec.msgErr ∈
      (Http3Spec.headerSection (responseMessageKind row)
        (initialMessageMeaning row interim) (protocolFields fields)).1 := by
  unfold responseMessageKind
  split <;> simp only [Http3Spec.headerSection]
  all_goals split <;> simp [bad, Http3Spec.errIf]
  all_goals split <;> simp

/-- Rejection of selected response fields is one of the errors required
or permitted by the protocol, including its conditional length policy. -/
theorem response_rejection_protocol (row : Stream) (interim : Bool) (fields : List FieldLine)
    (status : Nat) (selected : (values fields ":status").head?.bind decimal = some status)
    (rejected : ¬ ReceivingResponseFields (values row.requestFields ":method").head? fields status) :
    let protocol := Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields)
    Http3Spec.msgErr ∈ protocol.1 ++ protocol.2.1 := by
  dsimp only
  cases bad : (Http3Spec.responseHeaderCheck (protocolFields fields)).must
  · have parsed := response_grammar_status bad selected
    have length : ¬ ReceivedFieldLength .response (values row.requestFields ":method").head?
        (some status) fields := by
      intro accepted
      exact rejected ((receiving_response_admission selected).mpr ⟨bad, accepted⟩)
    by_cases small : status < 200
    · apply False.elim
      apply length
      simp [ReceivedFieldLength, Http3Spec.definedWithContent, small, Http3Spec.contentLengthRule]
    · have optional : (Http3Spec.responseHeaderCheck (protocolFields fields)).may = false := rfl
      have kind : Http3Spec.definedWithContent .push (values row.requestFields ":method").head?
          (some status) = Http3Spec.definedWithContent .response
          (values row.requestFields ":method").head? (some status) := rfl
      simp only [ReceivedFieldLength, ← protocolFields_semantics] at length
      change ¬ ((Http3Spec.contentLengthRule
        (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
        (Http3Spec.contentLengthOf (protocolFields fields))).1.must = false ∧
        (Http3Spec.contentLengthRule
        (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
        (Http3Spec.contentLengthOf (protocolFields fields))).1.may = false) at length
      unfold responseMessageKind
      split
      all_goals cases required : (Http3Spec.contentLengthRule
        (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
        (Http3Spec.contentLengthOf (protocolFields fields))).1.must <;>
        cases permitted : (Http3Spec.contentLengthRule
        (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
        (Http3Spec.contentLengthOf (protocolFields fields))).1.may <;>
        simp_all [Http3Spec.headerSection, initialMessageMeaning, Http3Spec.errIf]
      all_goals simp [show ¬ status < 200 by omega]
  · exact List.mem_append_left _ (response_grammar_error row interim fields bad)

/-- The engine's status selection and the shared response grammar read
the same untrimmed pseudo-field and decimal value. -/
theorem receiving_status_selected {method : Option Bytes} {fields : List FieldLine}
    {status : Nat} (valid : ReceivingResponseFields method fields status) :
    (values fields ":status").head?.bind decimal = some status := by
  obtain ⟨raw, singleton, parsed⟩ := valid.2.2.1
  have lookup : values fields ":status" = [Http3Spec.protocolBytes raw] := by
    rw [← section_pseudo_values_protocol valid.1.1 ":status"
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    simp [Http3Spec.valuesOf, protocolFields_semantics, singleton]
  simp only [lookup, List.head?_cons, Option.bind_some, decimal,
    Http3Spec.semantics_protocol_bytes]
  unfold HttpSemantics.parseStatus at parsed
  split at parsed
  · exact (Option.filter_eq_some_iff.mp parsed).1
  · cases parsed

/-- Initial request delivery has the protocol's exact next message state
and does not overlook a mandatory malformed-message verdict. -/
theorem messageHeaders_initial_request (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (request : ¬ ReceivingResponse c row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (valid : ReceivingRequestFields (if repair then repairFields (normalize raw) else normalize raw)
      c.http.mandatoryAuthority) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    let changed := { row with
      receiving := { phase := .body, fields := fields, length := contentLength fields }
      requestFields := fields, processed := true }
    messageHeaders c state id row raw repair =
      emit (putStream state id changed)
        (@ite (List Lower) (ExpectsContinue fields ∧ row.sending.phase = .initial)
          (Classical.propDecidable _) 
          [.frame id (.headers (literalSection (statusFields 100)))] [])
        [.request id (applicationFields fields)] ∧
    (Http3Spec.headerSection .request (initialMessageMeaning row interim) (protocolFields fields)
      (fun scheme => @decide (c.http.mandatoryAuthority scheme) (Classical.propDecidable _))).1 = [] ∧
    (Http3Spec.headerSection .request (initialMessageMeaning row interim) (protocolFields fields)
      (fun scheme => @decide (c.http.mandatoryAuthority scheme) (Classical.propDecidable _))).2.2 =
      receivingMeaning changed false := by
  classical
  dsimp only
  refine ⟨?_, request_header_configured_errors row _ interim _ valid,
    request_header_meaning row _ interim _ valid notTunnel _⟩
  by_cases expects : ExpectsContinue (if repair then repairFields (normalize raw) else normalize raw) ∧
      row.sending.phase = .initial
  all_goals simp [messageHeaders, within, notTunnel, initial, request, valid, expects]

/-- An informational response emits only its notification and advances
the protocol's header phase without installing a final declaration. -/
theorem messageHeaders_initial_interim (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool) (status : Nat)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (response : ReceivingResponse c row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (valid : ReceivingResponseFields (values row.requestFields ":method").head?
      (if repair then repairFields (normalize raw) else normalize raw) status)
    (small : status < 200) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    messageHeaders c state id row raw repair =
      emit state [] [.informational id status (applicationFields fields)] ∧
    (Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields)).1 = [] ∧
    (Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields)).2.2 =
      initialMessageMeaning row true := by
  classical
  dsimp only
  refine ⟨?_, (response_header_errors row _ status interim valid).1,
    interim_header_meaning row _ status interim valid small⟩
  simp [messageHeaders, within, notTunnel, initial, response,
    receiving_status_selected valid, valid, small]

/-- A final response installs the interpreted declaration and the exact
CONNECT tunnel flag, while preserving the protocol's next message state. -/
theorem messageHeaders_initial_response (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool) (status : Nat)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (response : ReceivingResponse c row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (valid : ReceivingResponseFields (values row.requestFields ":method").head?
      (if repair then repairFields (normalize raw) else normalize raw) status)
    (final : 200 ≤ status) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    let tunnel := @decide (SuccessfulConnect row status) (Classical.propDecidable _)
    let changed := { row with
      receiving := { phase := .body, fields := fields, length := contentLength fields, status := some status }
      tunnel := tunnel }
    let delivery := match row.kind with
      | .push push => [.pushedResponse id push status (applicationFields fields)
          (@decide (c.http.cacheableResponse row.requestFields fields) (Classical.propDecidable _))]
      | _ => [.response id status (applicationFields fields)]
    messageHeaders c state id row raw repair =
      emit (putStream state id changed) [] (delivery ++ if tunnel then [.tunnel id] else []) ∧
    (Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields)).1 = [] ∧
    (Http3Spec.headerSection (responseMessageKind row) (initialMessageMeaning row interim)
      (protocolFields fields)).2.2 =
      receivingMeaning changed false := by
  classical
  dsimp only
  refine ⟨?_, (response_header_errors row _ status interim valid).1,
    response_header_meaning row _ status interim valid final⟩
  have notInterim : ¬ status < 200 := by omega
  simp only [messageHeaders, within, notTunnel, initial, response,
    receiving_status_selected valid, valid, notInterim]
  rfl

theorem messageHeaders_initial_response_rejected (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (response : ReceivingResponse c row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (rejected : let fields := if repair then repairFields (normalize raw) else normalize raw
      (values fields ":status").head?.bind decimal = none ∨
      ∃ status, (values fields ":status").head?.bind decimal = some status ∧
        ¬ ReceivingResponseFields (values row.requestFields ":method").head? fields status) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    let protocol := Http3Spec.headerSection (responseMessageKind row)
      (initialMessageMeaning row interim) (protocolFields fields)
    messageHeaders c state id row raw repair = cancelStream c state id .message ∧
      Http3Spec.msgErr ∈ protocol.1 ++ protocol.2.1 := by
  classical
  dsimp only at rejected ⊢
  rcases rejected with missing | ⟨status, selected, invalid⟩
  · refine ⟨?_, List.mem_append_left _
      (response_grammar_error row interim _ (response_status_missing_error missing))⟩
    simp [messageHeaders, within, notTunnel, initial, response, missing]
  · refine ⟨?_, response_rejection_protocol row interim _ status selected invalid⟩
    simp [messageHeaders, within, notTunnel, initial, response, selected, invalid]

/-- RFC 9110 section 9.3.6 requires ignoring Content-Length on a
successful CONNECT response, even when the field is not a decimal. -/
def ignoredLengthResponse : List FieldLine :=
  [{ «name» := ascii ":status", value := ascii "200" },
   { «name» := ascii "content-length", value := ascii "invalid" }]

theorem connect_invalid_length_admitted :
    ReceivingResponseFields (some (ascii "CONNECT")) ignoredLengthResponse 200 := by
  refine ⟨?_, by decide +kernel,
    ⟨HttpSemantics.ascii "200", by decide +kernel, by decide +kernel⟩, ?_⟩
  · unfold ReceivingFields
    decide +kernel
  · unfold ReceivedFieldLength
    decide +kernel

theorem get_invalid_length_rejected :
    ¬ ReceivingResponseFields (some (ascii "GET")) ignoredLengthResponse 200 := by
  intro valid
  have rejected : ¬ ReceivedFieldLength .response (some (ascii "GET")) (some 200)
      ignoredLengthResponse := by unfold ReceivedFieldLength; decide +kernel
  exact rejected valid.2.2.2

theorem connect_invalid_length_tunnel (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (initial : row.receiving.phase = .initial)
    (notTunnel : row.tunnel = false) (response : ReceivingResponse c row)
    (request : row.kind = .request)
    (connect : (values row.requestFields ":method").head? = some (ascii "CONNECT"))
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize ignoredLengthResponse) :
    messageHeaders c state id row ignoredLengthResponse false =
      emit (putStream state id { row with
        receiving := { phase := .body, fields := ignoredLengthResponse, length := none, status := some 200 }
        tunnel := true }) []
        [.response id 200 (applicationFields ignoredLengthResponse), .tunnel id] := by
  classical
  have normalized : normalize ignoredLengthResponse = ignoredLengthResponse := by decide +kernel
  have parsed : (values ignoredLengthResponse ":status").head?.bind decimal = some 200 :=
    receiving_status_selected connect_invalid_length_admitted
  have noLength : contentLength ignoredLengthResponse = none := by decide +kernel
  simp [messageHeaders, within, normalized, notTunnel, initial, response, parsed,
    connect, connect_invalid_length_admitted, SuccessfulConnect, request, noLength]

#print axioms receiving_status_selected
#print axioms response_rejection_protocol
#print axioms messageHeaders_initial_request
#print axioms messageHeaders_initial_interim
#print axioms messageHeaders_initial_response
#print axioms messageHeaders_initial_response_rejected
#print axioms connect_invalid_length_admitted
#print axioms get_invalid_length_rejected
#print axioms connect_invalid_length_tunnel

end Http3Engine.Refinement
