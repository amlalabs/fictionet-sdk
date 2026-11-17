import Http3EngineSpec.SectionSize

/-!
Per-field decoded-size admission. RFC 9114 sections 4.2.2 and 10.5.1;
RFC 9204 sections 2.2.2, 4.5, 7.3 and 7.4. The successful result has exactly
the fields, order, occurrence protection and references of the batch reference.
Size refusal can occur at a prefix; it is not a QPACK reference error.
-/

namespace Http3Engine.FieldDecode

def Correct (resolve : Rep → Option (FieldLine × Option Nat)) (budget : Nat)
    (lines : List Rep) : SectionDecoded → Prop
  | .complete fields refs => ∃ pairs, lines.mapM resolve = some pairs ∧
      fields = pairs.map Prod.fst ∧ refs = pairs.filterMap Prod.snd ∧ fieldSize fields ≤ budget
  | .invalid => lines.mapM resolve = none
  | .oversized => ∀ pairs, lines.mapM resolve = some pairs → budget < fieldSize (pairs.map Prod.fst)

theorem mapM_head {resolve : Rep → Option (FieldLine × Option Nat)} {rep : Rep} {rest : List Rep}
    {pair : FieldLine × Option Nat} {pairs : List (FieldLine × Option Nat)}
    (head : resolve rep = some pair) (parsed : (rep :: rest).mapM resolve = some pairs) :
    ∃ tail, rest.mapM resolve = some tail ∧ pairs = pair :: tail := by
  simp only [List.mapM_cons, head, bind, Option.bind] at parsed
  cases tail : rest.mapM resolve with
  | none => simp [tail] at parsed
  | some values =>
    simp only [tail, pure, Option.some.injEq] at parsed
    exact ⟨values, rfl, parsed.symm⟩

theorem decode_correct (resolve : Rep → Option (FieldLine × Option Nat)) (lines : List Rep)
    (budget : Nat) : Correct resolve budget lines (decodeWithin resolve budget lines) := by
  induction lines generalizing budget with
  | nil => simp [decodeWithin, Correct, fieldSize]
  | cons rep rest ih =>
    cases head : resolve rep with
    | none => simp [decodeWithin, head, Correct, List.mapM_cons]
    | some pair =>
      rcases pair with ⟨field, reference⟩
      by_cases large : budget < field.name.length + field.value.length + 32
      · simp only [decodeWithin, head, large, ite_true, Correct]
        intro pairs parsed
        obtain ⟨tail, _, rfl⟩ := mapM_head head parsed
        simp only [List.map_cons, fieldSize, List.map_cons, List.sum_cons]
        omega
      · have tailCorrect := ih (budget - (field.name.length + field.value.length + 32))
        cases result : decodeWithin resolve (budget - (field.name.length + field.value.length + 32)) rest with
        | complete fields refs =>
          rw [result] at tailCorrect
          obtain ⟨pairs, parsed, fieldEq, refEq, within⟩ := tailCorrect
          simp only [decodeWithin, head, large, ite_false, result, Correct]
          refine ⟨(field, reference) :: pairs, ?_, ?_, ?_, ?_⟩
          · simp [List.mapM_cons, head, parsed]
          · simp [fieldEq]
          · cases reference <;> simp [refEq]
          · simp only [fieldSize, List.map_cons, List.sum_cons] at within ⊢
            omega
        | invalid =>
          rw [result] at tailCorrect
          change rest.mapM resolve = none at tailCorrect
          simp [decodeWithin, head, large, result, Correct, List.mapM_cons, tailCorrect]
        | oversized =>
          rw [result] at tailCorrect
          simp only [decodeWithin, head, large, ite_false, result, Correct]
          intro pairs parsed
          obtain ⟨tail, tailParsed, rfl⟩ := mapM_head head parsed
          have excessive := tailCorrect tail tailParsed
          simp only [List.map_cons, fieldSize, List.map_cons, List.sum_cons] at excessive ⊢
          omega

theorem decoded_within {resolve : Rep → Option (FieldLine × Option Nat)} {budget : Nat}
    {lines : List Rep} {fields : List FieldLine} {refs : List Nat}
    (decoded : decodeWithin resolve budget lines = .complete fields refs) :
    fieldSize fields ≤ budget := by
  have correct := decode_correct resolve lines budget
  rw [decoded] at correct
  exact correct.choose_spec.2.2.2

theorem refusal_justified {resolve : Rep → Option (FieldLine × Option Nat)} {budget : Nat}
    {lines : List Rep} {pairs : List (FieldLine × Option Nat)}
    (refused : decodeWithin resolve budget lines = .oversized)
    (decoded : lines.mapM resolve = some pairs) : budget < fieldSize (pairs.map Prod.fst) := by
  have correct := decode_correct resolve lines budget
  rw [refused] at correct
  exact correct pairs decoded

theorem decode_complete {resolve : Rep → Option (FieldLine × Option Nat)} {budget : Nat}
    {lines : List Rep} {pairs : List (FieldLine × Option Nat)}
    (parsed : lines.mapM resolve = some pairs) (within : fieldSize (pairs.map Prod.fst) ≤ budget) :
    decodeWithin resolve budget lines = .complete (pairs.map Prod.fst) (pairs.filterMap Prod.snd) := by
  have correct := decode_correct resolve lines budget
  cases decoded : decodeWithin resolve budget lines with
  | complete fields refs =>
    rw [decoded] at correct
    obtain ⟨actual, same, fieldsEq, refsEq, _⟩ := correct
    have equal : actual = pairs := Option.some.inj (same.symm.trans parsed)
    subst actual
    simp [fieldsEq, refsEq]
  | invalid =>
    rw [decoded] at correct
    simp only [Correct, parsed] at correct
    cases correct
  | oversized =>
    rw [decoded] at correct
    have large := correct pairs parsed
    omega

theorem limited_complete {staticTable : List FieldLine} {table : Table} {sec : Section}
    {maximum : Nat} {fields : List FieldLine} {refs : List Nat}
    (decoded : decodeSection staticTable table sec = some (fields, refs))
    (within : fieldSize fields ≤ maximum) :
    decodeWithMaximum staticTable table sec (some maximum) = .complete fields refs := by
  unfold decodeSection at decoded
  cases parsed : sec.lines.mapM (resolveLine staticTable table sec) with
  | none => simp [parsed] at decoded
  | some pairs =>
    simp only [parsed, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at decoded
    rcases decoded with ⟨rfl, rfl⟩
    exact decode_complete parsed within

theorem limited_sound {staticTable : List FieldLine} {table : Table} {sec : Section}
    {maximum : Nat} {fields : List FieldLine} {refs : List Nat}
    (decoded : decodeWithMaximum staticTable table sec (some maximum) = .complete fields refs) :
    decodeSection staticTable table sec = some (fields, refs) ∧ fieldSize fields ≤ maximum := by
  have correct := decode_correct (resolveLine staticTable table sec) sec.lines maximum
  change decodeWithin _ _ _ = _ at decoded
  rw [decoded] at correct
  obtain ⟨pairs, parsed, rfl, rfl, within⟩ := correct
  refine ⟨?_, within⟩
  simp [decodeSection, parsed]

theorem engine_decode_bounded {c : Config} {s : Connection} {sec : Section}
    {maximum : Nat} {fields : List FieldLine} {refs : List Nat}
    (advertised : (settingsValues c.localSettings).fields = some maximum)
    (decoded : decodeWithMaximum c.staticTable s.qpack.decoding sec
      (settingsValues c.localSettings).fields = .complete fields refs) :
    decodeSection c.staticTable s.qpack.decoding sec = some (fields, refs) ∧ fieldSize fields ≤ maximum := by
  rw [advertised] at decoded
  exact limited_sound decoded

theorem oversized_head {resolve : Rep → Option (FieldLine × Option Nat)} {budget : Nat}
    {rep : Rep} {rest : List Rep} {field : FieldLine} {reference : Option Nat}
    (resolved : resolve rep = some (field, reference))
    (large : budget < field.name.length + field.value.length + 32) :
    decodeWithin resolve budget (rep :: rest) = .oversized := by
  simp [decodeWithin, resolved, large]

/-- The actual recursive calls in `decodeWithin`. Retained fields describe
the caller stack as ghost proof data; the decoder has no runtime history.
The guard and remaining allowance are exactly those of the function. -/
inductive Call (resolve : Rep → Option (FieldLine × Option Nat)) (budget : Nat)
    (source : List Rep) : Nat → List Rep → List FieldLine → Prop where
  | start : Call resolve budget source budget source []
  | field {remaining : Nat} {rep : Rep} {rest : List Rep} {retained : List FieldLine}
      {value : FieldLine} {reference : Option Nat}
      (before : Call resolve budget source remaining (rep :: rest) retained)
      (resolved : resolve rep = some (value, reference))
      (fits : value.name.length + value.value.length + 32 ≤ remaining) :
      Call resolve budget source (remaining - (value.name.length + value.value.length + 32))
        rest (value :: retained)

theorem Call.conservation {resolve : Rep → Option (FieldLine × Option Nat)} {budget remaining : Nat}
    {source rest : List Rep} {retained : List FieldLine}
    (call : Call resolve budget source remaining rest retained) :
    remaining + fieldSize retained = budget := by
  induction call with
  | start => simp [fieldSize]
  | field before _ fits ih =>
    simp only [fieldSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem fields_overhead (fields : List FieldLine) : 32 * fields.length ≤ fieldSize fields := by
  induction fields with
  | nil => simp [fieldSize]
  | cons field rest ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one, fieldSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem Call.storage {resolve : Rep → Option (FieldLine × Option Nat)} {budget remaining : Nat}
    {source rest : List Rep} {retained : List FieldLine}
    (call : Call resolve budget source remaining rest retained) :
    fieldSize retained ≤ budget ∧ 32 * retained.length ≤ budget := by
  have balance := call.conservation
  have overhead := fields_overhead retained
  omega

namespace Examples

def getField : FieldLine := ⟨ascii ":method", ascii "GET", false⟩
def section_ : Section := { literalSection [] with lines := [.indexed (.static 17)] }
def invalid : Section := { section_ with lines := [.indexed (.static 999)] }

example : decodeWithMaximum normativeStaticTable {} section_ (some 42) =
    .complete [getField] [] := by decide +kernel
example : decodeWithMaximum normativeStaticTable {} section_ (some 41) = .oversized := by decide +kernel
example : decodeWithMaximum normativeStaticTable {} invalid (some 42) = .invalid := by decide +kernel

/-- A later invalid reference is never visited once the advertised size is
already exceeded. This is abandonment, not successful completion or an ACK. -/
example : decodeWithMaximum normativeStaticTable {}
    { section_ with lines := [.indexed (.static 17), .indexed (.static 999)] } (some 41) =
      .oversized := by decide +kernel

example : decodeFrameSection SectionSize.Examples.config SectionSize.Examples.waiting 0
    SectionSize.Examples.row (.headers section_) section_ false false =
      oversizedHeaders SectionSize.Examples.config SectionSize.Examples.waiting 0 SectionSize.Examples.row := by
  have refused : decodeWithMaximum SectionSize.Examples.config.staticTable
      SectionSize.Examples.waiting.qpack.decoding section_
      (settingsValues SectionSize.Examples.config.localSettings).fields = .oversized := by decide +kernel
  simp only [decodeFrameSection, refused]

example : decodeFrameSection SectionSize.Examples.config SectionSize.Examples.waiting 0
    SectionSize.Examples.row (.headers invalid) invalid false false =
      connectionError SectionSize.Examples.waiting .decompression := by
  have refused : decodeWithMaximum SectionSize.Examples.config.staticTable
      SectionSize.Examples.waiting.qpack.decoding invalid
      (settingsValues SectionSize.Examples.config.localSettings).fields = .invalid := by decide +kernel
  simp only [decodeFrameSection, refused]

end Examples

#print axioms decode_correct
#print axioms decoded_within
#print axioms refusal_justified
#print axioms limited_complete
#print axioms limited_sound
#print axioms engine_decode_bounded
#print axioms Call.storage

end Http3Engine.FieldDecode
