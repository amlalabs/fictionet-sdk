import Http3EngineSpec.FieldRefinement
import Http3EngineSpec.QueueSending

namespace Http3Engine.Refinement

/-- The section has QPACK octets under the actual peer capacity, and
its representations resolve in order to the submitted name/value fields.
Occurrence-level never-index requirements and the exact required count
are retained. This joins field meaning to encoding, not merely size. -/
def FieldOutputRefines (state : Connection) (fields : List FieldLine) (sec : Section) : Prop :=
  (∃ bytes, Qpack.Interface.SectionOctets state.peerSettings.table sec.required sec.base sec.lines bytes ∧
    bytes.length ≤ Http3Spec.varintMax) ∧
  ∃ actual refs,
    (sec.lines.mapM (fun rep =>
      (Qpack.resolveRep (tableView state.qpack.encoding) sec.required sec.base rep).toOption)).map
      (fun pairs => (pairs.map Prod.fst, pairs.filterMap Prod.snd)) = some (actual, refs) ∧
    (actual.map fun field => (field.«name», field.value)) =
      (fields.map fun field => (field.«name», field.value)) ∧
    actual.length = fields.length ∧
    (∀ pair ∈ actual.zip fields, pair.2.neverIndex = true → pair.1.neverIndex = true) ∧
    sec.required = Qpack.requiredInsertCount refs ∧
    HttpSemantics.teSendValid (Http3Spec.Fields.projectFields fields) = true

theorem admitted_field_output_refines {c : Config} (configuration : ConfigValid c)
    {state : Connection} {id : Nat} {fields : List FieldLine} {sec : Section}
    (accepted : EncodesFields c state id fields sec) : FieldOutputRefines state fields sec := by
  obtain ⟨_, ⟨bytes, octets, bound⟩, actual, refs, decoded, same, length, protection, required, _, te⟩ := accepted
  have static : c.staticTable = normativeStaticTable := configuration.2.1
  rw [static, section_fields_protocol] at decoded
  refine ⟨⟨bytes, octets, ?_⟩, actual, refs, decoded, same, length, protection, required, te⟩
  simpa only [VarInt, Nat.zero_add] using bound

theorem send_headers_encodes {c : Config} {state next : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : sendHeaders c state id fields sec overrideLimit = some next) :
    EncodesFields c state id fields sec := by
  classical
  cases found : state.streams id with
  | none => simp [sendHeaders, found] at accepted
  | some row =>
    by_contra missing
    simp [sendHeaders, found, missing] at accepted

def LocalFieldOutputRefines (state : Connection) : Event → Prop
  | .request _ _ fields sec _ | .headers _ fields sec _ | .promise _ _ fields sec _ =>
      FieldOutputRefines state fields sec
  | _ => True

theorem core_field_output_refines {c : Config} (configuration : ConfigValid c)
    {state next : Connection} {event : Event} (step : CoreStep c state event next) :
    LocalFieldOutputRefines state event := by
  cases step <;> try trivial
  case request id target fields sec overrideLimit accepted _ =>
    apply admitted_field_output_refines configuration
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, encoded, _⟩ := accepted
    exact encoded
  case headers id fields sec overrideLimit accepted =>
    exact admitted_field_output_refines configuration (send_headers_encodes accepted)
  case promise parent push fields sec overrideLimit accepted =>
    apply admitted_field_output_refines configuration
    obtain ⟨_, _, _, _, _, _, _, _, _, encoded, _⟩ := accepted
    exact encoded

#print axioms admitted_field_output_refines
#print axioms core_field_output_refines

end Http3Engine.Refinement
