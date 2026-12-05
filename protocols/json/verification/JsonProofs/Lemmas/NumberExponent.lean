module

public import JsonProofs.Lemmas.MantissaScan

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The RFC permits either exponent sign and makes a positive sign optional. -/
def exponentDigitStart (source : Slice U8) (start : Nat) : Nat :=
  if source.val[start]? = some 43#u8 ∨ source.val[start]? = some 45#u8 then start + 1 else start

/-- The optional sign is followed by at least one digit. The capped fold
records its magnitude and the decimal run determines the source boundary. -/
def ExponentDigitsResult (source : Slice U8) (start : Nat) (marker : U8) :
    core.result.Result lex.Exp fictionet_proto_json.Error → Prop :=
  let digitsStart := exponentDigitStart source start
  let digits := exponentDigits source digitsStart
  let magnitude := digits.foldl (cappedExponent ((source.length : Int) + 400)) 0
  fun result =>
    match result with
    | .Err error => error = .Syntax ∧ digits = []
    | .Ok exponent =>
      digits ≠ [] ∧ exponent.end.val = digitsStart + digits.length ∧
        exponent.end.val ≤ source.length ∧
        exponent.value.val = (if source.val[start]? = some 45#u8 then -magnitude else magnitude) ∧
        exponent.spelling =
          (if marker = 101#u8 ∧ source.val[start]? ≠ some 43#u8 ∧ digits.head? ≠ some 48#u8
            then .Canonical else .Alternate)

private theorem exponent_signed_start (source : Slice U8) (start : Usize)
    (first : U8) (inside : start.val < source.length)
    (read : source.val[start.val]? = some first) :
    WP.spec (do
      let signed ← match first with
        | 43#uscalar => ok true
        | 45#uscalar => ok true
        | _ => ok false
      if signed then start + 1#usize else ok start)
      (fun next => next.val = exponentDigitStart source start.val ∧ next.val ≤ source.length) := by
  have bound := source.length_ineq
  unfold exponentDigitStart
  rw [read]
  split
  · simp only [bind_ok, ↓reduceIte, Option.some.injEq]
    apply WP.spec_mono (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    intro next advance
    exact ⟨advance, by scalar_tac⟩
  · simp only [bind_ok, ↓reduceIte, Option.some.injEq]
    apply WP.spec_mono (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    intro next advance
    exact ⟨advance, by scalar_tac⟩
  · rename_i _ noPlus noMinus
    have neither : ¬ (some first = some 43#u8 ∨ some first = some 45#u8) :=
      fun h => h.elim (noPlus ∘ Option.some.inj) (noMinus ∘ Option.some.inj)
    rw [ite_eq_right neither]
    simp [Nat.le_of_lt inside]

private theorem exponent_spelling (marker sign first : U8) :
    (if ((marker = 101#u8) && (sign != 43#u8)) && (first != 48#u8)
      then ok Spelling.Canonical else ok Spelling.Alternate) =
    ok (if marker = 101#u8 ∧ sign ≠ 43#u8 ∧ first ≠ 48#u8 then .Canonical else .Alternate) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
  split <;> rfl

/-- The translated signed exponent reader consumes exactly the RFC exponent
digits. It returns their capped signed magnitude and recognizes canonical
exponent spelling independently of the mantissa. -/
theorem exponent_digits_spec (source : Slice U8) (start : Usize) (marker : U8) :
    WP.spec (lex.exponent_digits source start marker) (ExponentDigitsResult source start.val marker) := by
  unfold lex.exponent_digits
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    let sign := source.val[start.val]
    have signRead : source.val[start.val]? = some sign := List.getElem?_eq_getElem inside
    rw [← Std.bind_assoc]
    apply WP.spec_bind (exponent_signed_start source start sign inside signRead)
    intro digitsStart startSpec
    obtain ⟨startEq, startBound⟩ := startSpec
    by_cases digitInside : digitsStart.val < source.length
    · rw [lexerByteInBounds source digitsStart digitInside]
      simp only [bind_ok, lexerDecimalDigit]
      let first := source.val[digitsStart.val]
      have firstRead : source.val[digitsStart.val]? = some first := List.getElem?_eq_getElem digitInside
      have head := decimal_run_head source digitsStart.val first firstRead
      change WP.spec (if decimalOctet first then _ else _) _
      by_cases decimal : decimalOctet first = true
      · simp only [decimal, ↓reduceIte]
        have lengthBound := source.length_ineq
        have lengthValue := Slice.len_val source
        have usizeBound : Usize.max ≤ 18446744073709551615 := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
        apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 (Slice.len source) (by scalar_tac))
        intro widened widenedEq
        apply WP.spec_bind (I128.add_spec (x := widened) (y := 400#i128)
          (by scalar_tac) (by scalar_tac))
        intro cap capSpec
        have capEq : cap.val = (source.length : Int) + 400 := by
          rw [capSpec, widenedEq, lengthValue]
          rfl
        apply WP.spec_bind (exponent_digits_loop_spec source digitsStart cap 0#i128 startBound
          (by rw [capEq]; scalar_tac) (by rw [capEq]; omega) (by decide)
          (by rw [capEq]; scalar_tac))
        rintro ⟨ending, magnitude⟩ result
        obtain ⟨endEq, endBound, valueEq, valueLower, _⟩ := result
        change (0 : Int) ≤ magnitude.val at valueLower
        have digits : exponentDigits source (exponentDigitStart source start.val) =
            first :: exponentDigits source (digitsStart.val + 1) := by
          simpa only [← startEq, decimal, ↓reduceIte] using head
        have nonempty : exponentDigits source (exponentDigitStart source start.val) ≠ [] := by
          rw [digits]
          exact List.cons_ne_nil _ _
        have endingEq : ending.val =
            exponentDigitStart source start.val +
              (exponentDigits source (exponentDigitStart source start.val)).length := by
          simpa only [← startEq] using endEq
        have magnitudeEq : magnitude.val =
            (exponentDigits source (exponentDigitStart source start.val)).foldl
              (cappedExponent ((source.length : Int) + 400)) 0 := by
          simpa only [← startEq, ← capEq, show (0#i128).val = 0 from rfl] using valueEq
        have spellingEq :
            (if marker = 101#u8 ∧ sign ≠ 43#u8 ∧ first ≠ 48#u8
              then Spelling.Canonical else .Alternate) =
            (if marker = 101#u8 ∧ source.val[start.val]? ≠ some 43#u8 ∧
                (exponentDigits source (exponentDigitStart source start.val)).head? ≠ some 48#u8
              then .Canonical else .Alternate) := by
          rw [signRead, digits]
          simp only [List.head?_cons, ne_eq, Option.some.injEq]
        dsimp only [uncurry]
        rw [exponent_spelling, bind_ok]
        change WP.spec (if sign = 45#u8 then _ else _) _
        by_cases negative : sign = 45#u8
        · simp only [negative, ↓reduceIte]
          have notMin : magnitude ≠ IScalar.min .I128 := by
            intro equal
            rw [equal] at valueLower
            scalar_tac
          apply WP.spec_bind (IScalar.neg_step magnitude notMin)
          intro signed signedEq
          rw [WP.spec_ok]
          refine ⟨nonempty, endingEq, endBound, ?_, spellingEq⟩
          · simpa [signRead, negative, magnitudeEq] using signedEq
        · simp only [negative, ↓reduceIte, WP.spec_ok]
          refine ⟨nonempty, endingEq, endBound, ?_, spellingEq⟩
          · simpa [signRead, negative] using magnitudeEq
      · simp only [decimal, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨rfl, by simpa only [← startEq, decimal, Bool.false_eq_true, ↓reduceIte] using head⟩
    · have outside := Nat.le_of_not_gt digitInside
      rw [lexerByteOutOfBounds source digitsStart outside]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        ExponentDigitsResult, ← startEq, exponentDigits, List.drop_eq_nil_of_le outside]
  · have outside := Nat.le_of_not_gt inside
    rw [lexerByteOutOfBounds source start outside]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      ExponentDigitsResult, exponentDigitStart, List.getElem?_eq_none outside, exponentDigits,
      List.drop_eq_nil_of_le outside]

/-- An absent exponent leaves the source position unchanged and contributes
zero. If present, its marker is either uppercase or lowercase E. -/
def ExponentResult (source : Slice U8) (start : Usize)
    (result : core.result.Result lex.Exp fictionet_proto_json.Error) : Prop :=
  match source.val[start.val]? with
  | some marker =>
    if marker = 101#u8 ∨ marker = 69#u8 then ExponentDigitsResult source (start.val + 1) marker result
    else result = .Ok ⟨start, 0#i128, .Canonical⟩
  | none => result = .Ok ⟨start, 0#i128, .Canonical⟩

/-- The optional exponent agrees with the wire marker, sign and digit run. -/
theorem scan_exponent_spec (source : Slice U8) (start : Usize)
    (bounded : start.val ≤ source.length) :
    WP.spec (lex.scan_exponent source start) (ExponentResult source start) := by
  unfold lex.scan_exponent
  dsimp only
  split
  · rename_i atEnd
    have endValue : start.val = source.val.length := by scalar_tac
    simp [ExponentResult, List.getElem?_eq_none endValue.ge]
  · rename_i beforeEnd
    have notEnd : start.val ≠ source.length := by
      intro same
      exact beforeEnd (UScalar.eq_of_val_eq (by simpa using same))
    have inside : start.val < source.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec source start inside)
    intro marker markerRead
    have read : source.val[start.val]? = some marker := by
      rw [List.getElem?_eq_getElem inside, markerRead]
    apply WP.spec_bind (Pₘ := fun classified => classified = decide (marker = 101#u8 ∨ marker = 69#u8))
    · split
      · rw [WP.spec_ok]
        exact (decide_eq_true (show (101#8#uscalar : U8) = 101#u8 ∨ _ from Or.inl rfl)).symm
      · rw [WP.spec_ok]
        exact (decide_eq_true (show _ ∨ (69#8#uscalar : U8) = 69#u8 from Or.inr rfl)).symm
      · rename_i _ notLower notUpper
        rw [WP.spec_ok]
        exact (decide_eq_false (show ¬ (marker = 101#u8 ∨ marker = 69#u8) from
          fun h => h.elim notLower notUpper)).symm
    intro classified agrees
    subst classified
    by_cases isMarker : marker = 101#u8 ∨ marker = 69#u8
    · simp only [isMarker, decide_true, ↓reduceIte]
      have total := source.length_ineq
      apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
      intro next advance
      have nextEq : next.val = start.val + 1 := advance
      apply WP.spec_mono (exponent_digits_spec source next marker)
      intro result checked
      simpa [ExponentResult, read, isMarker, ← nextEq] using checked
    · simp [ExponentResult, read, isMarker]

theorem ExponentResult.end_bound {source : Slice U8} {start : Usize} {exponent : lex.Exp}
    (bounded : start.val ≤ source.length)
    (scanned : ExponentResult source start (.Ok exponent)) :
    start.val ≤ exponent.end.val ∧ exponent.end.val ≤ source.length := by
  unfold ExponentResult at scanned
  split at scanned
  · split at scanned
    · obtain ⟨_, ending, within, _, _⟩ := scanned
      refine ⟨?_, within⟩
      unfold exponentDigitStart at ending
      split at ending <;> omega
    · cases scanned
      exact ⟨Nat.le_refl _, bounded⟩
  · cases scanned
    exact ⟨Nat.le_refl _, bounded⟩

end JsonProtoSpec
