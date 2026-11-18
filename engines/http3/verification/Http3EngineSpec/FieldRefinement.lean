import Http3EngineSpec.QpackRefinement
import Http3EngineSpec.FieldDecode

/-! Field references use the protocol's static and dynamic table rules.
The size-limited engine decoder preserves the ordered fields and references
of every completed section. RFC 9204 sections 2.2.3 and 4.5.2–4.5.6. -/

namespace Http3Engine.Refinement

def referencedField (pair : Qpack.Entry × Option Nat) : FieldLine × Option Nat :=
  (⟨pair.1.name, pair.1.value, false⟩, pair.2)

theorem dynamic_field_protocol (table : Table) (absolute : Nat) :
    table.dynamicField absolute =
      ((tableView table).getAbs absolute).map (fun entry => ⟨entry.name, entry.value, false⟩) := by
  rw [Qpack.DynTable.getAbs_eq_entry]
  simp only [Table.dynamicField, tableView, List.getElem?_map]
  split
  · simp only [Option.map_map]
    rfl
  · rfl

theorem reference_protocol (table : Table) (sec : Section) (reference : FieldRef) :
    resolveReference normativeStaticTable table sec reference =
      (Qpack.resolveFieldRef (tableView table) sec.required sec.base reference).toOption.map
        referencedField := by
  cases reference with
  | static index =>
    simp only [resolveReference, normativeStaticTable, List.getElem?_map,
      Qpack.resolveFieldRef, Qpack.staticEntry]
    cases Qpack.staticTable[index]? <;> rfl
  | relative index =>
    simp only [resolveReference, Qpack.resolveFieldRef]
    split
    · simp only [Qpack.resolveFieldRef.resolveAbs]
      by_cases valid : sec.base - 1 - index < sec.required
      · simp only [valid, ite_true, show ¬ sec.base - 1 - index ≥ sec.required by omega, ite_false]
        rw [dynamic_field_protocol]
        cases (tableView table).getAbs (sec.base - 1 - index) <;> rfl
      · simp [valid, show sec.base - 1 - index ≥ sec.required by omega, Except.toOption]
    · rfl
  | postBase index =>
    simp only [resolveReference, Qpack.resolveFieldRef, Qpack.resolveFieldRef.resolveAbs]
    by_cases valid : sec.base + index < sec.required
    · simp only [valid, ite_true, show ¬ sec.base + index ≥ sec.required by omega, ite_false]
      rw [dynamic_field_protocol]
      cases (tableView table).getAbs (sec.base + index) <;> rfl
    · simp [valid, show sec.base + index ≥ sec.required by omega, Except.toOption]

/-- Both successful interpretation and failed reference resolution agree.
The N bit belongs to the representation, never the indexed table entry. -/
theorem representation_protocol (table : Table) (sec : Section) (rep : Rep) :
    resolveLine normativeStaticTable table sec rep =
      (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption := by
  cases rep with
  | indexed reference =>
    rw [resolveLine, reference_protocol, Qpack.resolveRep]
    cases Qpack.resolveFieldRef (tableView table) sec.required sec.base reference <;> rfl
  | literalRef never reference value =>
    simp only [resolveLine, reference_protocol, Qpack.resolveRep]
    cases Qpack.resolveFieldRef (tableView table) sec.required sec.base reference <;> rfl
  | literal never nameBytes value => rfl

theorem section_fields_protocol (table : Table) (sec : Section) :
    decodeSection normativeStaticTable table sec =
      (sec.lines.mapM (fun rep =>
        (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption)).map
          (fun pairs => (pairs.map Prod.fst, pairs.filterMap Prod.snd)) := by
  have same : resolveLine normativeStaticTable table sec = fun rep =>
      (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption := by
    funext rep
    exact representation_protocol table sec rep
  simp only [decodeSection, same]
  cases sec.lines.mapM (fun rep =>
    (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) <;> rfl

/-- An advertised field-size bound may stop decoding early. Whenever it
finishes, every field and dynamic reference is exactly the protocol result. -/
theorem limited_fields_protocol {table : Table} {sec : Section} {maximum : Nat}
    {fields : List FieldLine} {refs : List Nat}
    (decoded : decodeWithMaximum normativeStaticTable table sec (some maximum) =
      .complete fields refs) :
    (sec.lines.mapM (fun rep =>
      (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption)).map
        (fun pairs => (pairs.map Prod.fst, pairs.filterMap Prod.snd)) = some (fields, refs) ∧
      fieldSize fields ≤ maximum := by
  obtain ⟨same, bounded⟩ := FieldDecode.limited_sound decoded
  rw [section_fields_protocol] at same
  exact ⟨same, bounded⟩

def referenceNeed (need : Nat) (pair : FieldLine × Option Nat) : Nat :=
  match pair.2 with | some absolute => max need (absolute + 1) | none => need

private theorem decoded_octets_aux (limits : Qpack.Limits) (table : Qpack.DynTable)
    (required base : Nat) (request : Bool) (fuel : Nat) :
    ∀ bytes reps pairs acc need,
      Qpack.Interface.readRepsAux limits fuel bytes = .ok reps →
      reps.mapM (fun rep => (Qpack.resolveRep table required base rep).toOption) = some pairs →
      Qpack.decodeLines.go limits table required base request (fuel + 1) acc need bytes =
        .ok (acc.reverse ++ pairs.map Prod.fst, pairs.foldl referenceNeed need) := by
  induction fuel with
  | zero =>
    intro bytes reps pairs acc need parsed resolved
    cases bytes with
    | nil =>
      simp only [Qpack.Interface.readRepsAux, Except.ok.injEq] at parsed
      subst reps
      simp only [List.mapM_nil, pure, Option.some.injEq] at resolved
      subst pairs
      simp [Qpack.decodeLines.go]
    | cons first rest => cases parsed
  | succ fuel ih =>
    intro bytes reps pairs acc need parsed resolved
    cases bytes with
    | nil =>
      simp only [Qpack.Interface.readRepsAux, Except.ok.injEq] at parsed
      subst reps
      simp only [List.mapM_nil, pure, Option.some.injEq] at resolved
      subst pairs
      simp [Qpack.decodeLines.go]
    | cons first rest =>
      simp only [Qpack.Interface.readRepsAux] at parsed
      cases read : Qpack.parseRep limits (first :: rest) with
      | error fault => simp [read] at parsed
      | ok value =>
        rcases value with ⟨rep, suffix⟩
        simp only [read] at parsed
        cases tail : Qpack.Interface.readRepsAux limits fuel suffix with
        | error fault => simp [tail] at parsed
        | ok remaining =>
          simp only [tail, Except.ok.injEq] at parsed
          subst reps
          cases reference : Qpack.resolveRep table required base rep with
          | error fault => simp [List.mapM_cons, reference, Except.toOption] at resolved
          | ok pair =>
            have repResolved : (Qpack.resolveRep table required base rep).toOption = some pair := by
              rw [reference]
              rfl
            obtain ⟨results, more, rfl⟩ := FieldDecode.mapM_head repResolved resolved
            rw [Qpack.decodeLines.go]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, read, reference]
            cases referenceValue : pair.2 <;>
              simpa [referenceNeed, referenceValue, List.reverse_cons, List.append_assoc] using
                ih suffix remaining results (pair.1 :: acc) (referenceNeed need pair) tail more

private theorem references_need (pairs : List (FieldLine × Option Nat)) (need : Nat) :
    pairs.foldl referenceNeed need =
      (pairs.filterMap Prod.snd).foldl (fun n absolute => max n (absolute + 1)) need := by
  induction pairs generalizing need with
  | nil => rfl
  | cons pair rest ih =>
    cases pair with
    | mk field reference =>
      cases reference <;> simp [referenceNeed, ih]

/-- The actual protocol byte decoder produces the engine's ordered fields
and minimum Required Insert Count. This joins syntax and table resolution. -/
theorem decoded_fields_protocol {limits : Qpack.Limits} {table : Table} {sec : Section}
    {bytes : Bytes} {fields : List FieldLine} {refs : List Nat}
    (parsed : Qpack.Interface.readReps limits bytes = .ok sec.lines)
    (decoded : decodeSection normativeStaticTable table sec = some (fields, refs))
    (request : Bool) :
    Qpack.decodeLines limits (tableView table) sec.required sec.base bytes request =
      .ok (fields, requiredCount refs) := by
  rw [section_fields_protocol] at decoded
  cases resolved : sec.lines.mapM (fun rep =>
    (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) with
  | none => simp [resolved] at decoded
  | some pairs =>
    simp only [resolved, Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨rfl, rfl⟩ := decoded
    have same := decoded_octets_aux limits (tableView table) sec.required sec.base request
      bytes.length bytes sec.lines pairs [] 0 parsed resolved
    simpa only [Qpack.decodeLines, List.reverse_nil, List.nil_append, references_need,
      requiredCount, Qpack.requiredInsertCount] using same

#print axioms dynamic_field_protocol
#print axioms reference_protocol
#print axioms representation_protocol
#print axioms section_fields_protocol
#print axioms limited_fields_protocol
#print axioms decoded_fields_protocol

end Http3Engine.Refinement
