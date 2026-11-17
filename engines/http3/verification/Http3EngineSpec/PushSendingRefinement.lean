import Http3EngineSpec.PushPreparation
import Http3EngineSpec.ReceivingRequestGrammar
import Http3EngineSpec.ReceivingHeaders

namespace Http3Engine.Refinement

theorem pseudo_unique_named_count (fields : List HttpSemantics.Field) (fieldName : Wire.Bytes)
    (pseudo : HttpSemantics.pseudo fieldName = true)
    (unique : HttpSemantics.pseudoUnique fields = true) :
    (fields.filter (fun field => field.name == fieldName)).length ≤ 1 := by
  by_cases empty : fields.filter (fun field => field.name == fieldName) = []
  · simp [empty]
  · obtain ⟨field, member⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨present, named⟩ := List.mem_filter.mp member
    have equal : field.name = fieldName := beq_iff_eq.mp named
    have listed : fieldName ∈ (fields.filter (fun field => HttpSemantics.pseudo field.name)).map (·.name) := by
      exact List.mem_map.mpr ⟨field, List.mem_filter.mpr ⟨present, equal.symm ▸ pseudo⟩, equal⟩
    have count := List.all_eq_true.mp unique fieldName listed
    exact Nat.le_of_eq (beq_iff_eq.mp count)

theorem request_fields_optional {fields : List FieldLine} {mandatory : Bytes → Prop}
    (valid : RequestFields fields mandatory) :
    (Http3Spec.requestHeaderCheckWith (fun _ => false)
      (fun scheme => @decide (mandatory scheme) (Classical.propDecidable _))
      (protocolFields fields)).may = false := by
  have count := pseudo_unique_named_count (Http3Spec.Fields.projectFields fields)
    (HttpSemantics.ascii ":authority") (by decide +kernel) valid.1.2.1
  rw [section_named_count valid.1.1 _ (by decide +kernel)] at count
  simpa [Http3Spec.requestHeaderCheckWith, Http3Spec.valuesOf, protocolFields_semantics]
    using Nat.not_lt_of_ge count

theorem request_sender_receivable {fields : List FieldLine} {mandatory : Bytes → Prop}
    (valid : RequestFields fields mandatory) : ReceivingRequestFields fields mandatory := by
  refine ⟨⟨valid.1.1, valid.1.2.1⟩, valid.2, ?_⟩
  simpa only [ReceivedFieldLength, Http3Spec.contentLengthOf, protocolFields_semantics]
    using admitted_content_rule valid.1
      (Http3Spec.definedWithContent .request (values fields ":method").head? none)

theorem pushed_sender_policy {c : Config} {fields : List FieldLine}
    (pushable : PushRequest c fields) :
    Http3Spec.pushFieldsUsable (pushRules c) fields = true :=
  (push_usable_shared c fields (request_sender_receivable pushable.1)).mpr pushable

#print axioms pseudo_unique_named_count
#print axioms request_fields_optional
#print axioms request_sender_receivable
#print axioms pushed_sender_policy

end Http3Engine.Refinement
