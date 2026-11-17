import Http3EngineSpec.ReceivingContext
import Http3EngineSpec.FieldPreparation

namespace Http3Engine.Refinement

def CanonicalNames (fields : List FieldLine) : Prop :=
  ∀ field ∈ fields, HttpSemantics.lower (Http3Spec.semanticsBytes field.name) =
    Http3Spec.semanticsBytes field.name

theorem canonical_normalize_before {fields : List FieldLine}
    (valid : CanonicalNames (normalize fields)) : CanonicalNames fields := by
  intro field member
  exact valid (Http3Spec.Fields.normalizeOne field) (List.mem_map.mpr ⟨field, member, rfl⟩)

theorem canonical_replace_before {fields : List FieldLine} {target value : Bytes} {never : Bool}
    (valid : CanonicalNames (Http3Spec.Fields.replaceFirst target value never fields)) :
    CanonicalNames fields := by
  induction fields with
  | nil => simp [CanonicalNames]
  | cons first rest ih =>
    unfold Http3Spec.Fields.replaceFirst at valid
    split at valid
    · rename_i selected
      intro field member
      have firstName := valid { first with value := value, neverIndex := never } (by simp)
      rcases List.mem_cons.mp member with rfl | tail
      · exact firstName
      · by_cases same : field.name = target
        · simpa only [same, selected] using firstName
        · exact valid field (by simp [tail, same])
    · intro field member
      rcases List.mem_cons.mp member with rfl | tail
      · exact valid field (by simp)
      · exact ih (fun item included => valid item (List.mem_cons_of_mem _ included)) field tail

theorem canonical_repair_length_before {fields : List FieldLine}
    (valid : CanonicalNames (Http3Spec.Fields.repairContentLength fields)) : CanonicalNames fields := by
  unfold Http3Spec.Fields.repairContentLength at valid
  dsimp only at valid
  split at valid
  · split at valid
    · exact canonical_normalize_before (canonical_replace_before valid)
    all_goals exact canonical_normalize_before valid
  · exact canonical_normalize_before valid

theorem canonical_repair_before {fields : List FieldLine}
    (valid : CanonicalNames (repairFields fields)) : CanonicalNames fields := by
  unfold repairFields at valid
  split at valid
  · exact valid
  · dsimp only at valid
    split at valid
    · exact canonical_repair_length_before valid
    · split at valid
      · exact canonical_repair_length_before (canonical_replace_before valid)
      · exact canonical_repair_length_before valid

theorem canonical_preparation_before {fields : List FieldLine} {repair : Bool}
    (valid : CanonicalNames (if repair then repairFields (normalize fields) else normalize fields)) :
    CanonicalNames fields := by
  split at valid
  · exact canonical_normalize_before (canonical_repair_before valid)
  · exact canonical_normalize_before valid

theorem canonical_method_values {fields : List FieldLine} (canonical : CanonicalNames fields) :
    Http3Spec.valuesOf (protocolFields fields) ":method" = values fields ":method" := by
  unfold Http3Spec.valuesOf
  rw [protocolFields_semantics]
  simp only [HttpSemantics.evaluatedValues, Http3Spec.Fields.projectFields,
    List.filter_map, List.map_map, Function.comp_def]
  have lower : HttpSemantics.lower (HttpSemantics.ascii ":method") =
      HttpSemantics.ascii ":method" := by decide +kernel
  have bytes : Http3Spec.semanticsBytes (ascii ":method") = HttpSemantics.ascii ":method" := by decide +kernel
  have pseudo : HttpSemantics.pseudo (HttpSemantics.ascii ":method") = true := by decide +kernel
  have filtered : fields.filter (fun field =>
      HttpSemantics.sameName (Http3Spec.Fields.project field).name (HttpSemantics.ascii ":method")) =
      fields.filter (fun field => field.name == ascii ":method") := by
    apply List.filter_congr
    intro field member
    exact named_field_matches field ":method" (canonical field member) lower bytes
  rw [filtered]
  unfold values
  apply List.map_congr_left
  intro field member
  have same := (List.mem_filter.mp member).2
  simp only [beq_iff_eq] at same
  simp only [HttpSemantics.evaluated, Http3Spec.Fields.project,
    same, bytes, pseudo, ite_true, Http3Spec.protocol_semantics_bytes]

theorem prepared_method_values_protocol {fields : List FieldLine} {repair : Bool}
    (valid : ReceivingFields (if repair then repairFields (normalize fields) else normalize fields) false) :
    Http3Spec.valuesOf (protocolFields fields) ":method" = values fields ":method" :=
  canonical_method_values (canonical_preparation_before (section_name_canonical valid.1))

#print axioms canonical_preparation_before
#print axioms prepared_method_values_protocol

end Http3Engine.Refinement
