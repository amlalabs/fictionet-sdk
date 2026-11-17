import Http3EngineSpec.ReceivingContext

namespace Http3Engine.Refinement

theorem response_pseudo_status {fields : List FieldLine}
    (response : HttpSemantics.responsePseudo (Http3Spec.Fields.projectFields fields) = true) :
    ∃ raw status,
      HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields)
        (HttpSemantics.ascii ":status") = [raw] ∧
      HttpSemantics.parseStatus raw = some status := by
  unfold HttpSemantics.responsePseudo at response
  split at response
  · rename_i raw singleton
    cases parsed : HttpSemantics.parseStatus raw with
    | none => simp [parsed] at response
    | some status => exact ⟨raw, status, singleton, parsed⟩
  · contradiction

/-- Response pseudo-field uniqueness is already forced by the shared
grammar: only :status is legal, and it occurs exactly once. -/
theorem response_pseudo_unique {fields : List FieldLine}
    (grammar : HttpSemantics.sectionFields .http3 .response (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true)
    (response : HttpSemantics.responsePseudo (Http3Spec.Fields.projectFields fields) = true) :
    HttpSemantics.pseudoUnique (Http3Spec.Fields.projectFields fields) = true := by
  obtain ⟨raw, status, singleton, parsed⟩ := response_pseudo_status response
  have canonical : ∀ field ∈ Http3Spec.Fields.projectFields fields,
      HttpSemantics.lower field.name = field.name := by
    intro field member
    change field ∈ fields.map Http3Spec.Fields.project at member
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    exact section_name_canonical grammar source sourceMember
  have matching : (Http3Spec.Fields.projectFields fields).filter
      (fun field => HttpSemantics.sameName field.name (HttpSemantics.ascii ":status")) =
      (Http3Spec.Fields.projectFields fields).filter
        (fun field => field.name == HttpSemantics.ascii ":status") := by
    apply List.filter_congr
    intro field member
    have lower : HttpSemantics.lower (HttpSemantics.ascii ":status") =
        HttpSemantics.ascii ":status" := by decide +kernel
    simp only [HttpSemantics.sameName, canonical field member, lower]
  have count : ((Http3Spec.Fields.projectFields fields).filter
      (fun field => field.name == HttpSemantics.ascii ":status")).length = 1 := by
    have length := congrArg List.length singleton
    simpa only [HttpSemantics.evaluatedValues, matching, List.length_map, List.length_cons,
      List.length_nil, Nat.zero_add] using length
  unfold HttpSemantics.pseudoUnique
  apply List.all_eq_true.mpr
  intro fieldName member
  obtain ⟨field, filtered, equal⟩ := List.mem_map.mp member
  subst fieldName
  obtain ⟨present, pseudo⟩ := List.mem_filter.mp filtered
  have checked := grammar
  simp only [HttpSemantics.sectionFields, Bool.and_eq_true] at checked
  have allowed := List.all_eq_true.mp checked.2 field present
  simp only [Bool.and_eq_true] at allowed
  have isStatus : field.name = HttpSemantics.ascii ":status" := by
    simpa [pseudo, HttpSemantics.pseudoAllowed] using allowed.2
  simp [isStatus, count]

theorem section_status_selected {fields : List FieldLine} {raw : Wire.Bytes} {status : Nat}
    (grammar : HttpSemantics.sectionFields .http3 .response (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true)
    (singleton : HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields)
      (HttpSemantics.ascii ":status") = [raw])
    (parsed : HttpSemantics.parseStatus raw = some status) :
    (values fields ":status").head?.bind decimal = some status := by
  have lookup : values fields ":status" = [Http3Spec.protocolBytes raw] := by
    rw [← section_pseudo_values_protocol grammar ":status"
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    simp [Http3Spec.valuesOf, protocolFields_semantics, singleton]
  simp only [lookup, List.head?_cons, Option.bind_some, decimal,
    Http3Spec.semantics_protocol_bytes]
  unfold HttpSemantics.parseStatus at parsed
  split at parsed
  · exact (Option.filter_eq_some_iff.mp parsed).1
  · cases parsed

theorem response_grammar_parts {fields : List FieldLine}
    (valid : (Http3Spec.responseHeaderCheck (protocolFields fields)).must = false) :
    HttpSemantics.sectionFields .http3 .response (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true ∧
    HttpSemantics.responsePseudo (Http3Spec.Fields.projectFields fields) = true := by
  simpa [Http3Spec.responseHeaderCheck, Http3Spec.responseHeaderCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics] using valid

/-- A failed status selection cannot be hidden by the broader response
grammar: that grammar demands one parsable status. -/
theorem response_status_missing_error {fields : List FieldLine}
    (missing : (values fields ":status").head?.bind decimal = none) :
    (Http3Spec.responseHeaderCheck (protocolFields fields)).must = true := by
  cases bad : (Http3Spec.responseHeaderCheck (protocolFields fields)).must
  · obtain ⟨grammar, response⟩ := response_grammar_parts bad
    obtain ⟨raw, status, singleton, parsed⟩ := response_pseudo_status response
    have selected := section_status_selected grammar singleton parsed
    rw [missing] at selected
    cases selected
  · rfl

/-- Once the actual status is selected, the receiver's remaining
response conditions are exactly shared grammar and Content-Length policy. -/
theorem receiving_response_admission {method : Option Bytes} {fields : List FieldLine}
    {status : Nat} (selected : (values fields ":status").head?.bind decimal = some status) :
    ReceivingResponseFields method fields status ↔
      (Http3Spec.responseHeaderCheck (protocolFields fields)).must = false ∧
        ReceivedFieldLength .response method (some status) fields := by
  constructor
  · intro valid
    exact ⟨receiving_response_fields_protocol valid, valid.2.2.2⟩
  · rintro ⟨valid, length⟩
    obtain ⟨grammar, response⟩ := response_grammar_parts valid
    obtain ⟨raw, actual, singleton, parsed⟩ := response_pseudo_status response
    have same := section_status_selected grammar singleton parsed
    rw [selected] at same
    cases Option.some.inj same
    exact ⟨⟨grammar, response_pseudo_unique grammar response⟩,
      response, ⟨raw, singleton, parsed⟩, length⟩

theorem response_grammar_status {fields : List FieldLine} {status : Nat}
    (valid : (Http3Spec.responseHeaderCheck (protocolFields fields)).must = false)
    (selected : (values fields ":status").head?.bind decimal = some status) :
    Http3Spec.statusOf (protocolFields fields) = some status := by
  obtain ⟨grammar, response⟩ := response_grammar_parts valid
  obtain ⟨raw, actual, singleton, parsed⟩ := response_pseudo_status response
  have same := section_status_selected grammar singleton parsed
  rw [selected] at same
  cases Option.some.inj same
  have sameLength : (Http3Spec.protocolBytes raw).length = raw.length := by
    simp [Http3Spec.protocolBytes]
  simp only [Http3Spec.statusOf, Http3Spec.valuesOf, protocolFields_semantics,
    singleton, List.map_cons, List.map_nil, Http3Spec.parseStatus,
    Http3Spec.semantics_protocol_bytes, sameLength]
  unfold HttpSemantics.parseStatus at parsed
  split at parsed
  · rename_i length
    simp only [length, ite_true]
    exact (Option.filter_eq_some_iff.mp parsed).1
  · cases parsed

#print axioms response_pseudo_status
#print axioms response_pseudo_unique
#print axioms section_status_selected
#print axioms response_status_missing_error
#print axioms receiving_response_admission
#print axioms response_grammar_status

end Http3Engine.Refinement
