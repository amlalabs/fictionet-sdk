import Http3EngineSpec.ReceivingInitial
import Http3EngineSpec.ReceivingRequestGrammar

namespace Http3Engine.Refinement

theorem request_admission_if_no_error (row : Stream) (interim : Bool)
    (fields : List FieldLine) (mandatory : Bytes → Prop)
    (required : (Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))).1 = [])
    (optional : (Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))).2.1 = []) :
    ReceivingRequestFields fields mandatory := by
  classical
  simp only [Http3Spec.headerSection, Http3Spec.errIf, Bool.or_eq_true,
    ite_eq_right_iff, List.cons_ne_self, imp_false, not_or, Bool.not_eq_true] at required optional
  have grammar : HttpSemantics.sectionFields .http3 .request (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true := by
    have checked := required.1
    simp [Http3Spec.requestHeaderCheckWith, HttpSemantics.sectionValid,
      protocolFields_semantics] at checked
    exact checked.1
  have method := section_pseudo_values_protocol grammar ":method"
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply receiving_request_admission_of_checks required.1 optional.1
  simpa only [ReceivedFieldLength, Http3Spec.contentLengthOf,
    protocolFields_semantics, method] using And.intro required.2 optional.2

/-- A request rejected by configured authority, pseudo-field or length
checks selects a mandatory or explicitly optional protocol message error. -/
theorem request_rejection_protocol (row : Stream) (interim : Bool)
    (fields : List FieldLine) (mandatory : Bytes → Prop)
    (rejected : ¬ ReceivingRequestFields fields mandatory) :
    let protocol := Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))
    Http3Spec.msgErr ∈ protocol.1 ++ protocol.2.1 := by
  classical
  dsimp only
  have noEmpty : ¬ ((Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields) (fun scheme => decide (mandatory scheme))).1 = [] ∧
      (Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields) (fun scheme => decide (mandatory scheme))).2.1 = []) := by
    rintro ⟨required, optional⟩
    exact rejected (request_admission_if_no_error row interim fields mandatory required optional)
  simp only [Http3Spec.headerSection, Http3Spec.errIf] at noEmpty ⊢
  repeat' first | split at noEmpty | split
  all_goals simp_all

theorem messageHeaders_initial_request_rejected (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair interim : Bool)
    (initial : row.receiving.phase = .initial) (notTunnel : row.tunnel = false)
    (request : ¬ ReceivingResponse c row)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (rejected : ¬ ReceivingRequestFields
      (if repair then repairFields (normalize raw) else normalize raw) c.http.mandatoryAuthority) :
    let fields := if repair then repairFields (normalize raw) else normalize raw
    let protocol := Http3Spec.headerSection .request (initialMessageMeaning row interim)
      (protocolFields fields)
      (fun scheme => @decide (c.http.mandatoryAuthority scheme) (Classical.propDecidable _))
    messageHeaders c state id row raw repair = cancelStream c state id .message ∧
      Http3Spec.msgErr ∈ protocol.1 ++ protocol.2.1 := by
  classical
  refine ⟨?_, request_rejection_protocol row interim _ _ rejected⟩
  simp [messageHeaders, within, notTunnel, initial, request, rejected]

#print axioms request_admission_if_no_error
#print axioms request_rejection_protocol
#print axioms messageHeaders_initial_request_rejected

end Http3Engine.Refinement
