import Http3EngineSpec.FieldRefinement

namespace Http3Engine.Refinement

theorem reference_failure_scope (table : Qpack.DynTable) (required base : Nat)
    (reference : FieldRef) (error : Qpack.QpackError)
    (failed : Qpack.resolveFieldRef table required base reference = .error error) :
    error.allows ⟨.decompressionFailed, .connection⟩ := by
  cases reference <;> simp only [Qpack.resolveFieldRef, Qpack.resolveFieldRef.resolveAbs] at failed
  all_goals
    repeat' first | split at failed | cases failed
    all_goals simp [Qpack.QpackError.allows, Qpack.dfConnection, Qpack.dfEither]

theorem representation_failure_scope (table : Qpack.DynTable) (required base : Nat)
    (rep : Rep) (error : Qpack.QpackError)
    (failed : Qpack.resolveRep table required base rep = .error error) :
    error.allows ⟨.decompressionFailed, .connection⟩ := by
  cases rep with
  | literal => cases failed
  | indexed reference | literalRef never reference value =>
    simp only [Qpack.resolveRep] at failed
    cases resolved : Qpack.resolveFieldRef table required base reference with
    | ok pair => simp [resolved] at failed
    | error fault =>
      simp only [resolved, Except.error.injEq] at failed
      subst error
      exact reference_failure_scope table required base reference fault resolved

private theorem rejected_octets_aux (limits : Qpack.Limits) (table : Qpack.DynTable)
    (required base : Nat) (request : Bool) (fuel : Nat) :
    ∀ bytes reps acc need,
      Qpack.Interface.readRepsAux limits fuel bytes = .ok reps →
      reps.mapM (fun rep => (Qpack.resolveRep table required base rep).toOption) = none →
      ∃ error, Qpack.decodeLines.go limits table required base request (fuel + 1) acc need bytes =
        .error error ∧ error.allows ⟨.decompressionFailed, .connection⟩ := by
  induction fuel with
  | zero =>
    intro bytes reps acc need parsed failed
    cases bytes with
    | nil =>
      simp only [Qpack.Interface.readRepsAux, Except.ok.injEq] at parsed
      subst reps
      cases failed
    | cons first rest => cases parsed
  | succ fuel ih =>
    intro bytes reps acc need parsed failed
    cases bytes with
    | nil =>
      simp only [Qpack.Interface.readRepsAux, Except.ok.injEq] at parsed
      subst reps
      cases failed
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
          | error fault =>
            refine ⟨fault, ?_, representation_failure_scope table required base rep fault reference⟩
            rw [Qpack.decodeLines.go]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, read, reference]
          | ok pair =>
            have repResolved : (Qpack.resolveRep table required base rep).toOption = some pair := by
              rw [reference]
              rfl
            have remainingFailed : remaining.mapM
                (fun rep => (Qpack.resolveRep table required base rep).toOption) = none := by
              cases result : remaining.mapM
                  (fun rep => (Qpack.resolveRep table required base rep).toOption) with
              | none => rfl
              | some pairs =>
                simp only [List.mapM_cons, repResolved, bind, Option.bind, result, pure] at failed
                cases failed
            obtain ⟨error, rejected, allowed⟩ := ih suffix remaining (pair.1 :: acc)
              (referenceNeed need pair) tail remainingFailed
            refine ⟨error, ?_, allowed⟩
            rw [Qpack.decodeLines.go]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, read, reference]
            cases referenceValue : pair.2 <;>
              simpa [referenceNeed, referenceValue] using rejected

/-- A failed reference is rejected by the actual protocol byte decoder,
with precisely the decompression error that the engine raises. -/
theorem invalid_fields_protocol {limits : Qpack.Limits} {table : Table} {sec : Section}
    {bytes : Bytes} (parsed : Qpack.Interface.readReps limits bytes = .ok sec.lines)
    (failed : decodeSection normativeStaticTable table sec = none) (request : Bool) :
    ∃ error, Qpack.decodeLines limits (tableView table) sec.required sec.base bytes request =
      .error error ∧ error.allows ⟨.decompressionFailed, .connection⟩ := by
  rw [section_fields_protocol] at failed
  have unresolved : sec.lines.mapM
      (fun rep => (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) = none := by
    cases result : sec.lines.mapM
        (fun rep => (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) with
    | none => rfl
    | some pairs => simp [result] at failed
  exact rejected_octets_aux limits (tableView table) sec.required sec.base request
    bytes.length bytes sec.lines [] 0 parsed unresolved

theorem limited_invalid_fields {table : Table} {sec : Section} {maximum : Nat}
    (failed : decodeWithMaximum normativeStaticTable table sec (some maximum) = .invalid) :
    decodeSection normativeStaticTable table sec = none := by
  have correct := FieldDecode.decode_correct (resolveLine normativeStaticTable table sec)
    sec.lines maximum
  change decodeWithin _ _ _ = _ at failed
  rw [failed] at correct
  change sec.lines.mapM (resolveLine normativeStaticTable table sec) = none at correct
  simp [decodeSection, correct]

#print axioms reference_failure_scope
#print axioms representation_failure_scope
#print axioms invalid_fields_protocol
#print axioms limited_invalid_fields

end Http3Engine.Refinement
