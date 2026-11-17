import Http3EngineSpec.FieldFailureRefinement
import Http3EngineSpec.ResourceRefinement

namespace Http3Engine.Refinement

/-- Early size refusal has a successfully resolved, already excessive
front. It does not rely on the undecoded suffix being well formed. -/
theorem oversized_decoded_prefix (resolve : Rep → Option (FieldLine × Option Nat))
    (lines : List Rep) (budget : Nat) (large : decodeWithin resolve budget lines = .oversized) :
    ∃ front suffix pairs, lines = front ++ suffix ∧ front.mapM resolve = some pairs ∧
      budget < fieldSize (pairs.map Prod.fst) := by
  induction lines generalizing budget with
  | nil => cases large
  | cons rep rest ih =>
    cases head : resolve rep with
    | none => simp [decodeWithin, head] at large
    | some pair =>
      rcases pair with ⟨field, reference⟩
      by_cases exceeds : budget < field.name.length + field.value.length + 32
      · refine ⟨[rep], rest, [(field, reference)], rfl, ?_, ?_⟩
        · simp [List.mapM_cons, head]
        · simpa [fieldSize] using exceeds
      · simp only [decodeWithin, head, exceeds, ite_false] at large
        cases result : decodeWithin resolve (budget - (field.name.length + field.value.length + 32)) rest with
        | complete fields refs => simp [result] at large
        | invalid => simp [result] at large
        | oversized =>
          obtain ⟨front, suffix, pairs, rfl, resolved, size⟩ := ih _ result
          refine ⟨rep :: front, suffix, (field, reference) :: pairs, rfl, ?_, ?_⟩
          · simp [List.mapM_cons, head, resolved]
          · simp only [List.map_cons, fieldSize, List.map_cons, List.sum_cons] at size ⊢
            omega

theorem complete_body_protocol {limits : Qpack.Limits} {table : Table} {sec : Section}
    {bytes : Bytes} {fields : List FieldLine} {refs : List Nat}
    (parsed : Qpack.Interface.readReps limits bytes = .ok sec.lines)
    (decoded : decodeSection normativeStaticTable table sec = some (fields, refs))
    (reject request : Bool) :
    Qpack.BodyOutcomeAllowed limits ⟨reject⟩ (tableView table) sec.required sec.base bytes request
      (if reject = true ∧ requiredCount refs < sec.required then .error Qpack.dfConnection
       else .decoded sec.required fields) := by
  have result := decoded_fields_protocol parsed decoded request
  by_cases excess : reject = true ∧ requiredCount refs < sec.required
  · simp only [excess, Qpack.BodyOutcomeAllowed]
    apply Or.inl
    refine ⟨Qpack.dfConnection, ?_, ?_⟩
    · simp [Qpack.decodeBody, result, excess.2]
    · simp [Qpack.QpackError.allows, Qpack.dfConnection]
  · simp only [excess, ite_false, Qpack.BodyOutcomeAllowed]
    simp [Qpack.decodeBody, result, show ¬ (sec.required > requiredCount refs ∧ reject = true) by tauto]

/-- All outcomes of the bounded decoder either match the protocol's exact
body outcome or certify a concrete excessive front for HTTP refusal. -/
def BodyRefines (limits : Qpack.Limits) (table : Table) (sec : Section) (bytes : Bytes)
    (maximum : Option Nat) (reject request : Bool) : SectionDecoded → Prop
  | .invalid => Qpack.BodyOutcomeAllowed limits ⟨reject⟩ (tableView table)
      sec.required sec.base bytes request (.error Qpack.dfConnection)
  | .oversized => ∃ limit front suffix pairs, maximum = some limit ∧
      sec.lines = front ++ suffix ∧
      front.mapM (fun rep => (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) = some pairs ∧
      limit < Http3Spec.fieldListSize (protocolFields (pairs.map Prod.fst))
  | .complete fields refs =>
      Qpack.decodeLines limits (tableView table) sec.required sec.base bytes request =
        .ok (fields, requiredCount refs) ∧
      Qpack.BodyOutcomeAllowed limits ⟨reject⟩ (tableView table) sec.required sec.base bytes request
        (if reject = true ∧ requiredCount refs < sec.required then .error Qpack.dfConnection
         else .decoded sec.required fields)

theorem decode_body_refines {limits : Qpack.Limits} {table : Table} {sec : Section} {bytes : Bytes}
    (parsed : Qpack.Interface.readReps limits bytes = .ok sec.lines)
    (maximum : Option Nat) (reject request : Bool) :
    BodyRefines limits table sec bytes maximum reject request
      (decodeWithMaximum normativeStaticTable table sec maximum) := by
  cases maximum with
  | none =>
    unfold decodeWithMaximum
    cases decoded : decodeSection normativeStaticTable table sec with
    | none =>
      obtain ⟨error, failed, allowed⟩ := invalid_fields_protocol parsed decoded request
      exact Or.inl ⟨error, by simp [Qpack.decodeBody, failed], allowed⟩
    | some result =>
      rcases result with ⟨fields, refs⟩
      exact ⟨decoded_fields_protocol parsed decoded request, complete_body_protocol parsed decoded reject request⟩
  | some limit =>
    cases result : decodeWithMaximum normativeStaticTable table sec (some limit) with
    | invalid =>
      obtain ⟨error, failed, allowed⟩ := invalid_fields_protocol parsed (limited_invalid_fields result) request
      exact Or.inl ⟨error, by simp [Qpack.decodeBody, failed], allowed⟩
    | complete fields refs =>
      have decoded := (FieldDecode.limited_sound result).1
      exact ⟨decoded_fields_protocol parsed decoded request, complete_body_protocol parsed decoded reject request⟩
    | oversized =>
      obtain ⟨front, suffix, pairs, same, resolved, size⟩ :=
        oversized_decoded_prefix (resolveLine normativeStaticTable table sec) sec.lines limit result
      refine ⟨limit, front, suffix, pairs, rfl, same, ?_, ?_⟩
      · have resolve : resolveLine normativeStaticTable table sec = fun rep =>
            (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption := by
          funext rep
          exact representation_protocol table sec rep
        rw [← resolve]
        exact resolved
      · simpa only [protocol_field_size] using size

#print axioms oversized_decoded_prefix
#print axioms complete_body_protocol
#print axioms decode_body_refines

end Http3Engine.Refinement
