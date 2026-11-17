import Http3EngineSpec.ReceivingContext
import Http3EngineSpec.ReceivingTransition

namespace Http3Engine.Refinement

/-- Before a final header section, the protocol has no declared content.
The request method remains available for interpreting a response. -/
def initialMessageMeaning (row : Stream) (interim : Bool) : Http3Spec.MsgState :=
  { phase := .header interim, method := (values row.requestFields ":method").head?
    peerAskedRejected := row.peerAskedRejected }

theorem admitted_content_rule {fields : List FieldLine} {response : Bool}
    (valid : Fields fields response false) (defined : Option Bool) :
    (Http3Spec.contentLengthRule defined
      (Http3Spec.contentLengthOf (protocolFields fields))).1.must = false ∧
    (Http3Spec.contentLengthRule defined
      (Http3Spec.contentLengthOf (protocolFields fields))).1.may = false := by
  rcases valid.2.2 rfl with absent | ⟨amount, present⟩
  · cases defined with
    | none => simp [Http3Spec.contentLengthOf, protocolFields_semantics, absent, Http3Spec.contentLengthRule]
    | some b => cases b <;>
        simp [Http3Spec.contentLengthOf, protocolFields_semantics, absent, Http3Spec.contentLengthRule]
  · cases defined with
    | none => simp [Http3Spec.contentLengthOf, protocolFields_semantics, present, Http3Spec.contentLengthRule]
    | some b => cases b <;>
        simp [Http3Spec.contentLengthOf, protocolFields_semantics, present, Http3Spec.contentLengthRule]

theorem response_header_meaning (row : Stream) (fields : List FieldLine) (status : Nat)
    (interim : Bool)
    (valid : ReceivingResponseFields (values row.requestFields ":method").head? fields status)
    (final : 200 ≤ status) :
    (Http3Spec.headerSection .response (initialMessageMeaning row interim) (protocolFields fields)).2.2 =
      receivingMeaning { row with
        receiving := { phase := .body, fields := fields, length := contentLength fields, status := some status }
        tunnel := @decide (SuccessfulConnect row status) (Classical.propDecidable _) } false := by
  classical
  have parsed := receiving_response_status_protocol valid
  have notInterim : ¬ status < 200 := by omega
  have connect : ascii "CONNECT" = Http3Spec.lit "CONNECT" := by decide +kernel
  simp [Http3Spec.headerSection, parsed, notInterim, initialMessageMeaning,
    receivingMeaning, SuccessfulConnect, connect]
  apply Bool.eq_iff_iff.mpr
  simp

theorem request_header_meaning (row : Stream) (fields : List FieldLine) (interim : Bool)
    (requiresAuthority : Bytes → Prop) (valid : ReceivingRequestFields fields requiresAuthority)
    (notTunnel : row.tunnel = false) :
    (Http3Spec.headerSection .request (initialMessageMeaning row interim) (protocolFields fields)).2.2 =
      receivingMeaning { row with
        receiving := { phase := .body, fields := fields, length := contentLength fields }
        requestFields := fields, processed := true } false := by
  simp [Http3Spec.headerSection, initialMessageMeaning, receivingMeaning,
    receiving_method_values_protocol valid.1, notTunnel]

theorem interim_header_meaning (row : Stream) (fields : List FieldLine) (status : Nat)
    (interim : Bool)
    (valid : ReceivingResponseFields (values row.requestFields ":method").head? fields status)
    (small : status < 200) :
    (Http3Spec.headerSection .response (initialMessageMeaning row interim) (protocolFields fields)).2.2 =
      initialMessageMeaning row true := by
  simp [Http3Spec.headerSection, receiving_response_status_protocol valid, small, initialMessageMeaning]

theorem response_header_errors (row : Stream) (fields : List FieldLine) (status : Nat)
    (interim : Bool)
    (valid : ReceivingResponseFields (values row.requestFields ":method").head? fields status) :
    (Http3Spec.headerSection .response (initialMessageMeaning row interim) (protocolFields fields)).1 = [] ∧
    (Http3Spec.headerSection .response (initialMessageMeaning row interim) (protocolFields fields)).2.1 = [] := by
  have grammar := receiving_response_fields_protocol valid
  have optional : (Http3Spec.responseHeaderCheck (protocolFields fields)).may = false := rfl
  have content : (Http3Spec.contentLengthRule
    (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
    (Http3Spec.contentLengthOf (protocolFields fields))).1.must = false ∧
    (Http3Spec.contentLengthRule
    (Http3Spec.definedWithContent .response (values row.requestFields ":method").head? (some status))
    (Http3Spec.contentLengthOf (protocolFields fields))).1.may = false := by
    simpa only [ReceivedFieldLength, Http3Spec.contentLengthOf, protocolFields_semantics]
      using valid.2.2.2
  unfold Http3Spec.headerSection
  simp only [receiving_response_status_protocol valid]
  split
  · simp [grammar, optional, Http3Spec.errIf]
  · simp [initialMessageMeaning, grammar, content.1, content.2, optional, Http3Spec.errIf]

theorem request_header_errors (row : Stream) (fields : List FieldLine)
    (interim : Bool) (requiresAuthority : Bytes → Prop)
    (valid : ReceivingRequestFields fields requiresAuthority) :
    (Http3Spec.headerSection .request (initialMessageMeaning row interim) (protocolFields fields)).1 = [] := by
  have grammar := receiving_request_base_fields_protocol valid
  have content : (Http3Spec.contentLengthRule
    (Http3Spec.definedWithContent .request (values fields ":method").head? none)
    (Http3Spec.contentLengthOf (protocolFields fields))).1.must = false ∧
    (Http3Spec.contentLengthRule
    (Http3Spec.definedWithContent .request (values fields ":method").head? none)
    (Http3Spec.contentLengthOf (protocolFields fields))).1.may = false := by
    simpa only [ReceivedFieldLength, Http3Spec.contentLengthOf, protocolFields_semantics]
      using valid.2.2
  simp [Http3Spec.headerSection, receiving_method_values_protocol valid.1,
    grammar, content.1, Http3Spec.errIf]

#print axioms response_header_meaning
#print axioms request_header_meaning
#print axioms interim_header_meaning
#print axioms response_header_errors
#print axioms request_header_errors

end Http3Engine.Refinement
