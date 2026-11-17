import Http3EngineSpec.ReceivingGrammar

namespace Http3Engine.Refinement

/-- The mandatory request pseudo-fields are individually singletons;
CONNECT instead omits scheme and path. -/
theorem request_pseudo_counts (fields : List HttpSemantics.Field)
    (mandatory : Wire.Bytes → Bool)
    (valid : HttpSemantics.requestPseudo .http3 mandatory fields = true) :
    (HttpSemantics.evaluatedValues fields (HttpSemantics.ascii ":method")).length = 1 ∧
    (HttpSemantics.evaluatedValues fields (HttpSemantics.ascii ":scheme")).length ≤ 1 ∧
    (HttpSemantics.evaluatedValues fields (HttpSemantics.ascii ":path")).length ≤ 1 := by
  unfold HttpSemantics.requestPseudo at valid
  dsimp only at valid
  repeat' first | split at valid
  all_goals simp_all only [Bool.and_eq_true, Bool.false_eq_true, List.isEmpty_iff,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.le_refl, Nat.zero_le, and_self]

theorem section_named_count {fields : List FieldLine} {kind : HttpSemantics.Section}
    (grammar : HttpSemantics.sectionFields .http3 kind (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true)
    (fieldName : Wire.Bytes) (lower : HttpSemantics.lower fieldName = fieldName) :
    ((Http3Spec.Fields.projectFields fields).filter (fun field => field.name == fieldName)).length =
      (HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields) fieldName).length := by
  simp only [HttpSemantics.evaluatedValues, List.length_map]
  congr 1
  apply List.filter_congr
  intro field member
  change field ∈ fields.map Http3Spec.Fields.project at member
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
  have canonical := section_name_canonical grammar source sourceMember
  simp only [HttpSemantics.sameName, Http3Spec.Fields.project, canonical, lower]

/-- In HTTP/3 request grammar, the only remaining pseudo-field
multiplicity choice is repeated :authority, which may be rejected. -/
theorem request_pseudo_unique {fields : List FieldLine} {mandatory : Wire.Bytes → Bool}
    (grammar : HttpSemantics.sectionFields .http3 .request (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true)
    (request : HttpSemantics.requestPseudo .http3 mandatory (Http3Spec.Fields.projectFields fields) = true)
    (authority : (HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields)
      (HttpSemantics.ascii ":authority")).length ≤ 1) :
    HttpSemantics.pseudoUnique (Http3Spec.Fields.projectFields fields) = true := by
  have counts := request_pseudo_counts _ _ request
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
  have names : field.name = HttpSemantics.ascii ":method" ∨
      field.name = HttpSemantics.ascii ":scheme" ∨
      field.name = HttpSemantics.ascii ":authority" ∨ field.name = HttpSemantics.ascii ":path" := by
    simpa [pseudo, HttpSemantics.pseudoAllowed] using allowed.2
  have positive : 0 < ((Http3Spec.Fields.projectFields fields).filter
      (fun other => other.name == field.name)).length := by
    apply List.length_pos_iff.mpr
    intro empty
    have member : field ∈ (Http3Spec.Fields.projectFields fields).filter
        (fun other => other.name == field.name) := List.mem_filter.mpr ⟨present, by simp⟩
    rw [empty] at member
    contradiction
  have bounded : ((Http3Spec.Fields.projectFields fields).filter
      (fun other => other.name == field.name)).length ≤ 1 := by
    rcases names with method | scheme | auth | path
    · rw [method, section_named_count grammar _ (by decide +kernel)]
      omega
    · rw [scheme, section_named_count grammar _ (by decide +kernel)]
      exact counts.2.1
    · rw [auth, section_named_count grammar _ (by decide +kernel)]
      exact authority
    · rw [path, section_named_count grammar _ (by decide +kernel)]
      exact counts.2.2
  simp only [beq_iff_eq]
  omega

/-- Extension schemes use their actual authority requirements. Choosing
not to reject repeated :authority is the protocol's explicit MAY choice. -/
theorem receiving_request_admission_of_checks {fields : List FieldLine}
    {mandatory : Bytes → Prop}
    (required : (Http3Spec.requestHeaderCheckWith (fun _ => false)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))
      (protocolFields fields)).must = false)
    (optional : (Http3Spec.requestHeaderCheckWith (fun _ => false)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))
      (protocolFields fields)).may = false)
    (length : ReceivedFieldLength .request (values fields ":method").head? none fields) :
    ReceivingRequestFields fields mandatory := by
  classical
  have grammar : HttpSemantics.sectionFields .http3 .request (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true ∧
      HttpSemantics.requestPseudo .http3
        (fun scheme => decide (mandatory (Http3Spec.protocolBytes scheme)))
        (Http3Spec.Fields.projectFields fields) = true := by
    simpa [Http3Spec.requestHeaderCheckWith, HttpSemantics.sectionValid,
      protocolFields_semantics] using required
  have authority : (HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields)
      (HttpSemantics.ascii ":authority")).length ≤ 1 := by
    simpa [Http3Spec.requestHeaderCheckWith, Http3Spec.valuesOf,
      protocolFields_semantics] using optional
  exact ⟨⟨grammar.1, request_pseudo_unique grammar.1 grammar.2 authority⟩,
    grammar.2, length⟩

#print axioms request_pseudo_counts
#print axioms section_named_count
#print axioms request_pseudo_unique
#print axioms receiving_request_admission_of_checks

end Http3Engine.Refinement
