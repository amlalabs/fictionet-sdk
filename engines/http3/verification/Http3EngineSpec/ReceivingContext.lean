import Http3EngineSpec.MessageReceiving

namespace Http3Engine.Refinement

theorem section_name_canonical {fields : List FieldLine} {kind : HttpSemantics.Section}
    (grammar : HttpSemantics.sectionFields .http3 kind (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true)
    (field : FieldLine) (member : field ∈ fields) :
    HttpSemantics.lower (Http3Spec.semanticsBytes field.name) =
      Http3Spec.semanticsBytes field.name := by
  apply Http3Spec.Fields.received_name_canonical
  simp only [HttpSemantics.sectionFields, Bool.and_eq_true] at grammar
  exact List.all_eq_true.mp grammar.1.1.1.1.2 _ (List.mem_map.mpr ⟨field, member, rfl⟩)

theorem fields_name_canonical {fields : List FieldLine} {response trailers : Bool}
    (valid : Fields fields response trailers) (field : FieldLine) (member : field ∈ fields) :
    HttpSemantics.lower (Http3Spec.semanticsBytes field.name) =
      Http3Spec.semanticsBytes field.name := section_name_canonical valid.1 field member

theorem named_field_matches (field : FieldLine) (fieldName : String)
    (canonical : HttpSemantics.lower (Http3Spec.semanticsBytes field.name) =
      Http3Spec.semanticsBytes field.name)
    (lower : HttpSemantics.lower (HttpSemantics.ascii fieldName) = HttpSemantics.ascii fieldName)
    (bytes : Http3Spec.semanticsBytes (ascii fieldName) = HttpSemantics.ascii fieldName) :
    HttpSemantics.sameName (Http3Spec.Fields.project field).name (HttpSemantics.ascii fieldName) =
      (field.name == ascii fieldName) := by
  unfold HttpSemantics.sameName Http3Spec.Fields.project
  rw [canonical, lower, ← bytes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro equal
    have := congrArg Http3Spec.protocolBytes equal
    simpa only [Http3Spec.protocol_semantics_bytes] using this
  · intro equal
    rw [equal]

/-- Accepted lowercase pseudo-fields retain their exact values; unlike
regular fields, their values are not trimmed by HTTP normalization. -/
theorem section_pseudo_values_protocol {fields : List FieldLine} {kind : HttpSemantics.Section}
    (grammar : HttpSemantics.sectionFields .http3 kind (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true) (fieldName : String)
    (lower : HttpSemantics.lower (HttpSemantics.ascii fieldName) = HttpSemantics.ascii fieldName)
    (bytes : Http3Spec.semanticsBytes (ascii fieldName) = HttpSemantics.ascii fieldName)
    (pseudo : HttpSemantics.pseudo (HttpSemantics.ascii fieldName) = true) :
    Http3Spec.valuesOf (protocolFields fields) fieldName = values fields fieldName := by
  unfold Http3Spec.valuesOf
  rw [protocolFields_semantics]
  simp only [HttpSemantics.evaluatedValues, Http3Spec.Fields.projectFields,
    List.filter_map, List.map_map, Function.comp_def]
  have filtered : fields.filter (fun field =>
      HttpSemantics.sameName (Http3Spec.Fields.project field).name (HttpSemantics.ascii fieldName)) =
      fields.filter (fun field => field.name == ascii fieldName) := by
    apply List.filter_congr
    intro field member
    exact named_field_matches field fieldName (section_name_canonical grammar field member) lower bytes
  rw [filtered]
  unfold values
  apply List.map_congr_left
  intro field member
  have same := (List.mem_filter.mp member).2
  simp only [beq_iff_eq] at same
  simp only [HttpSemantics.evaluated, Http3Spec.Fields.project,
    same, bytes, pseudo, ite_true, Http3Spec.protocol_semantics_bytes]

theorem pseudo_values_protocol {fields : List FieldLine} {response trailers : Bool}
    (valid : Fields fields response trailers) (fieldName : String)
    (lower : HttpSemantics.lower (HttpSemantics.ascii fieldName) = HttpSemantics.ascii fieldName)
    (bytes : Http3Spec.semanticsBytes (ascii fieldName) = HttpSemantics.ascii fieldName)
    (pseudo : HttpSemantics.pseudo (HttpSemantics.ascii fieldName) = true) :
    Http3Spec.valuesOf (protocolFields fields) fieldName = values fields fieldName :=
  section_pseudo_values_protocol valid.1 fieldName lower bytes pseudo

theorem receiving_method_values_protocol {fields : List FieldLine} {response : Bool}
    (valid : ReceivingFields fields response) :
    Http3Spec.valuesOf (protocolFields fields) ":method" = values fields ":method" :=
  section_pseudo_values_protocol valid.1 ":method" (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem method_values_protocol {fields : List FieldLine} {response trailers : Bool}
    (valid : Fields fields response trailers) :
    Http3Spec.valuesOf (protocolFields fields) ":method" = values fields ":method" :=
  pseudo_values_protocol valid ":method" (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem status_values_protocol {fields : List FieldLine} {response trailers : Bool}
    (valid : Fields fields response trailers) :
    Http3Spec.valuesOf (protocolFields fields) ":status" = values fields ":status" :=
  pseudo_values_protocol valid ":status" (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem response_status_protocol {fields : List FieldLine} {status : Nat}
    (valid : ResponseFields fields status) :
    Http3Spec.statusOf (protocolFields fields) = some status := by
  obtain ⟨raw, singleton, parsed⟩ := valid.2.2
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

theorem receiving_response_status_protocol {method : Option Bytes}
    {fields : List FieldLine} {status : Nat}
    (valid : ReceivingResponseFields method fields status) :
    Http3Spec.statusOf (protocolFields fields) = some status := by
  obtain ⟨raw, singleton, parsed⟩ := valid.2.2.1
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

theorem receiving_response_fields_protocol {method : Option Bytes}
    {fields : List FieldLine} {status : Nat}
    (valid : ReceivingResponseFields method fields status) :
    (Http3Spec.responseHeaderCheck (protocolFields fields)).must = false := by
  simp [Http3Spec.responseHeaderCheck, Http3Spec.responseHeaderCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics, valid.2.1]
  exact valid.1.1

theorem trailer_fields_iff_protocol (fields : List FieldLine) (response : Bool) :
    Fields fields response true ↔ (Http3Spec.trailersCheck (protocolFields fields)).must = false := by
  constructor
  · exact trailer_fields_protocol
  · intro accepted
    have grammar : HttpSemantics.sectionFields .http3 .trailers (fun _ => false)
        (Http3Spec.Fields.projectFields fields) = true := by
      simpa [Http3Spec.trailersCheck, Http3Spec.trailersCheckWith, HttpSemantics.sectionValid,
        protocolFields_semantics] using accepted
    refine ⟨grammar, ?_, by simp⟩
    have checked := grammar
    simp only [HttpSemantics.sectionFields, Bool.and_eq_true] at checked
    have noPseudo : (Http3Spec.Fields.projectFields fields).filter
        (fun field => HttpSemantics.pseudo field.name) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro field member
      have legal := List.all_eq_true.mp checked.2 field member
      simp only [HttpSemantics.pseudoAllowed, Bool.or_false, Bool.and_eq_true] at legal
      simpa using legal.2
    simp [HttpSemantics.pseudoUnique, noPseudo]

/-- An extension scheme may require additional authority information;
checking it never waives the base HTTP/HTTPS pseudo-field requirements. -/
theorem request_pseudo_base (fields : List HttpSemantics.Field) (mandatory : Wire.Bytes → Bool)
    (accepted : HttpSemantics.requestPseudo .http3 mandatory fields = true) :
    HttpSemantics.requestPseudo .http3 (fun _ => false) fields = true := by
  unfold HttpSemantics.requestPseudo at accepted ⊢
  dsimp only at accepted ⊢
  repeat' first | split at accepted | split
  all_goals simp_all [HttpSemantics.authorityMandatory]

theorem request_base_fields_protocol {fields : List FieldLine} {requiresAuthority : Bytes → Prop}
    (valid : RequestFields fields requiresAuthority) :
    (Http3Spec.requestHeaderCheck (protocolFields fields)).must = false := by
  have base := request_pseudo_base (Http3Spec.Fields.projectFields fields) _ valid.2
  simp [Http3Spec.requestHeaderCheck, Http3Spec.requestHeaderCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics, base]
  exact valid.1.1

theorem receiving_request_base_fields_protocol {fields : List FieldLine}
    {requiresAuthority : Bytes → Prop} (valid : ReceivingRequestFields fields requiresAuthority) :
    (Http3Spec.requestHeaderCheck (protocolFields fields)).must = false := by
  have base := request_pseudo_base (Http3Spec.Fields.projectFields fields) _ valid.2.1
  simp [Http3Spec.requestHeaderCheck, Http3Spec.requestHeaderCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics, base]
  exact valid.1.1

#print axioms method_values_protocol
#print axioms status_values_protocol
#print axioms response_status_protocol
#print axioms trailer_fields_iff_protocol
#print axioms request_base_fields_protocol
#print axioms receiving_response_status_protocol
#print axioms receiving_response_fields_protocol
#print axioms receiving_request_base_fields_protocol

end Http3Engine.Refinement
