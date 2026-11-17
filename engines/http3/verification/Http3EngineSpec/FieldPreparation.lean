import Http3EngineSpec

namespace Http3Engine.Refinement

theorem values_normalize_pseudo (fields : List FieldLine) (fieldName : String)
    (pseudo : HttpSemantics.pseudo (Http3Spec.semanticsBytes (ascii fieldName)) = true) :
    values (normalize fields) fieldName = values fields fieldName := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    by_cases same : field.name = ascii fieldName
    · simp [normalize, Http3Spec.Fields.normalize, Http3Spec.Fields.normalizeOne,
        Http3Spec.Fields.project, HttpSemantics.evaluated, same, pseudo,
        Http3Spec.protocol_semantics_bytes, values] at ih ⊢
      exact ih
    · simpa [normalize, Http3Spec.Fields.normalize, Http3Spec.Fields.normalizeOne,
        values, same] using ih

theorem filter_other_name (fields : List FieldLine) (target other : Bytes)
    (different : other ≠ target) :
    (fields.filter fun field => field.name != target).filter (fun field => field.name == other) =
      fields.filter (fun field => field.name == other) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro field _
  by_cases same : field.name = other <;> simp [same, different]

theorem values_replaceFirst_other (fields : List FieldLine) (target value : Bytes)
    (never : Bool) (fieldName : String) (different : ascii fieldName ≠ target) :
    values (Http3Spec.Fields.replaceFirst target value never fields) fieldName = values fields fieldName := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    by_cases same : field.name = target
    · simp only [Http3Spec.Fields.replaceFirst, same, ite_true]
      simp [values, same, Ne.symm different, filter_other_name rest target (ascii fieldName) different]
    · simp only [Http3Spec.Fields.replaceFirst, same, ite_false]
      by_cases selected : field.name = ascii fieldName <;> simp [values, selected] at ih ⊢ <;> exact ih

theorem values_replaceRepeated_other (fields : List FieldLine) (target value : Bytes)
    (fieldName : String) (different : ascii fieldName ≠ target) :
    values (Http3Spec.Fields.replaceRepeated fields target value) fieldName = values fields fieldName :=
  values_replaceFirst_other fields target value _ fieldName different

theorem values_repairLength_pseudo (fields : List FieldLine) (fieldName : String)
    (pseudo : HttpSemantics.pseudo (Http3Spec.semanticsBytes (ascii fieldName)) = true)
    (notLength : ascii fieldName ≠ Qpack.ascii "content-length") :
    values (Http3Spec.Fields.repairContentLength fields) fieldName = values fields fieldName := by
  unfold Http3Spec.Fields.repairContentLength
  dsimp only
  split
  · split
    · rw [values_replaceRepeated_other _ _ _ _ notLength]
      exact values_normalize_pseudo fields fieldName pseudo
    all_goals exact values_normalize_pseudo fields fieldName pseudo
  · exact values_normalize_pseudo fields fieldName pseudo

theorem method_preparation (fields : List FieldLine) (repair : Bool) :
    values (if repair then repairFields (normalize fields) else normalize fields) ":method" =
      values fields ":method" := by
  have pseudo : HttpSemantics.pseudo (Http3Spec.semanticsBytes (ascii ":method")) = true := by decide +kernel
  have notLength : ascii ":method" ≠ Qpack.ascii "content-length" := by decide +kernel
  have notAuthority : ascii ":method" ≠ ascii ":authority" := by decide +kernel
  cases repair
  · exact values_normalize_pseudo fields ":method" pseudo
  · simp only [ite_true, repairFields]
    split
    · exact values_normalize_pseudo fields ":method" pseudo
    · split
      · rw [values_repairLength_pseudo _ _ pseudo notLength]
        exact values_normalize_pseudo fields ":method" pseudo
      · split
        · rw [values_replaceRepeated_other _ _ _ _ notAuthority,
            values_repairLength_pseudo _ _ pseudo notLength]
          exact values_normalize_pseudo fields ":method" pseudo
        · rw [values_repairLength_pseudo _ _ pseudo notLength]
          exact values_normalize_pseudo fields ":method" pseudo

#print axioms values_normalize_pseudo
#print axioms values_replaceRepeated_other
#print axioms values_repairLength_pseudo
#print axioms method_preparation

end Http3Engine.Refinement
