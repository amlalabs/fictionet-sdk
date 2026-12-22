module

public import JsonProofs.Record.Lex.Number
public import JsonProofs.Effect.Lex.Byte
public import FictionetProtoJson.Groups.lex_accumulate_exponent
public import FictionetProtoJson.Groups.lex_exponent_digits_loop
public import FictionetProtoJson.Groups.lex_scan_exponent
import all FictionetProtoJson.Groups.lex_accumulate_exponent
import all FictionetProtoJson.Groups.lex_exponent_digits_loop
import all FictionetProtoJson.Groups.lex_scan_exponent

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- The accumulator step agrees with mathematical decimal arithmetic under
the lexer cap: at most the size of a Rust slice plus 400. -/
theorem lexerExponentDigit (value : I128) (digit : U8)
    (nonnegative : 0 ≤ value.val) (cap : value.val < (2 : Int) ^ 64 + 400)
    (low : 48 ≤ digit.val) (_high : digit.val ≤ 57) :
    WP.spec (lex.accumulate_exponent value digit)
      (fun next => next.val = 10 * value.val + ((digit.val : Int) - 48)) := by
  unfold lex.accumulate_exponent
  apply WP.spec_bind (I128.mul_spec (x := value) (y := 10#i128) (by scalar_tac) (by scalar_tac))
  intro scaled hScaled
  apply WP.spec_bind (U8.sub_spec (x := digit) (y := 48#u8) (by scalar_tac))
  intro reduced hReduced
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 reduced (by scalar_tac))
  intro widened hWidened
  apply WP.spec_mono (I128.add_spec (x := scaled) (y := widened)
    (by scalar_tac) (by scalar_tac))
  intro next hNext
  rw [hNext, hScaled, hWidened, hReduced.1]
  simp only [show (10#i128).val = 10 from rfl, show (48#u8).val = 48 from rfl]
  rw [Int.ofNat_sub low]
  omega

private theorem exponent_step (cap value : I128) (digit : U8)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9)
    (decimal : 48 ≤ digit.val ∧ digit.val ≤ 57) :
    WP.spec (if value < cap then lex.accumulate_exponent value digit else ok value)
      (fun next => next.val = cappedExponent cap.val value.val digit ∧
        0 ≤ next.val ∧ next.val ≤ 10 * cap.val + 9) := by
  simp only [IScalar.lt_equiv, cappedExponent]
  split
  · rename_i room
    apply WP.spec_mono (lexerExponentDigit value digit valueNonnegative (by omega) decimal.1 decimal.2)
    intro next computed
    exact ⟨computed, by omega, by omega⟩
  · simp [valueNonnegative, valueBound]

/-- The translated exponent loop terminates after consuming the consecutive
digit run. The output is its capped decimal fold, with checked arithmetic
and a final source position still within the byte slice. -/
theorem exponent_digits_loop_spec (source : Slice U8) (start : Usize) (cap value : I128)
    (inBounds : start.val ≤ source.length)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9) :
    WP.spec (lex.exponent_digits_loop source start cap value)
      (ExponentLoopOk source start cap value) := by
  induction rank : source.length - start.val using Nat.strong_induction_on generalizing start value with
  | h remaining ih =>
    rw [lex.exponent_digits_loop]
    simp only [UScalar.lt_equiv, Slice.len_val]
    split
    · rename_i inside
      apply WP.spec_bind (Slice.index_usize_spec source start inside)
      intro digit read
      have suffix : source.val.drop start.val = digit :: source.val.drop (start.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, read]
      rw [lexerDecimalDigit, bind_ok]
      change WP.spec (if decimalOctet digit then _ else _) _
      by_cases decimal : decimalOctet digit = true
      · simp only [decimal, ↓reduceIte]
        have valid : 48 ≤ digit.val ∧ digit.val ≤ 57 := of_decide_eq_true decimal
        apply WP.spec_bind (exponent_step cap value digit capBound capNonnegative valueNonnegative valueBound valid)
        intro updated updatedSpec
        have sourceBound : source.length ≤ Usize.max := source.length_ineq
        apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro next nextSpec
        have nextIndex : next.val = start.val + 1 := nextSpec
        have smaller : source.length - next.val < remaining := by
          change start.val < source.length at inside
          omega
        apply WP.spec_mono (ih _ smaller next updated (by
          change start.val < source.length at inside
          omega) updatedSpec.2.1 updatedSpec.2.2 rfl)
        intro result checked
        have position := checked.endEq
        have ending := checked.within
        have accumulator := checked.valueEq
        have run : exponentDigits source start.val = digit :: exponentDigits source next.val := by
          simp only [exponentDigits, suffix, nextIndex, List.takeWhile_cons, decimal, ↓reduceIte]
        exact {
          endEq := by rw [run]; simp only [List.length_cons]; omega
          within := ending
          valueEq := by rw [run, List.foldl_cons, ← updatedSpec.1]; exact accumulator
          lower := checked.lower
          upper := checked.upper
        }
      · have run : exponentDigits source start.val = [] := by
          simp [exponentDigits, suffix, decimal]
        simp only [decimal, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact {
          endEq := by simp [run]
          within := inBounds
          valueEq := by simp [run]
          lower := valueNonnegative
          upper := valueBound
        }
    · rename_i endOfSource
      have run : exponentDigits source start.val = [] := by
        have outside : source.val.length ≤ start.val := Nat.le_of_not_gt endOfSource
        simp [exponentDigits, List.drop_eq_nil_of_le outside]
      simp only [WP.spec_ok]
      exact {
        endEq := by simp [run]
        within := inBounds
        valueEq := by simp [run]
        lower := valueNonnegative
        upper := valueBound
      }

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
        have endEq := result.endEq
        have endBound := result.within
        have valueEq := result.valueEq
        have valueLower : (0 : Int) ≤ magnitude.val := result.lower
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
          exact {
            nonempty := nonempty
            endEq := endingEq
            within := endBound
            valueEq := by simpa [signRead, negative, magnitudeEq] using signedEq
            spellingEq := spellingEq
          }
        · simp only [negative, ↓reduceIte, WP.spec_ok]
          exact {
            nonempty := nonempty
            endEq := endingEq
            within := endBound
            valueEq := by simpa [signRead, negative] using magnitudeEq
            spellingEq := spellingEq
          }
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
      simpa only [ExponentResult, read, isMarker, ↓reduceIte, nextEq] using checked
    · simp [isMarker, ExponentResult, read]

/-- The capped accumulator does not shorten the translated exponent run.
After the cutoff it visits each remaining digit but keeps the accumulator. -/
def exponentDigitAdvance (cap : I128) (state : Usize × I128) (octet : U8) : Result (Usize × I128) := do
  let value ← if state.2 < cap then lex.accumulate_exponent state.2 octet else ok state.2
  let next ← state.1 + 1#usize
  ok (next, value)

theorem DigitLoopWork.exponent_result {source : Slice U8} {cap : I128}
    {start final : Usize × I128} {visits reads : Nat}
    (work : DigitLoopWork source Prod.fst (exponentDigitAdvance cap) start final visits reads) :
    lex.exponent_digits_loop source start.1 cap start.2 = ok final := by
  induction work with
  | exhausted outside =>
    rw [lex.exponent_digits_loop]
    simp [UScalar.lt_equiv, Nat.not_lt_of_ge outside]
  | stop inside read nondigit =>
    rw [lex.exponent_digits_loop]
    simp [UScalar.lt_equiv, inside, read, nondigit]
  | digit inside read decimal update _ _ ih =>
    rw [lex.exponent_digits_loop]
    simp only [UScalar.lt_equiv, Slice.len_val, inside, ↓reduceIte, read, bind_ok, decimal]
    obtain ⟨value, valueEq, update⟩ := (bind_returns _ _ _).mp update
    obtain ⟨next, nextEq, done⟩ := (bind_returns _ _ _).mp update
    rw [valueEq, bind_ok, nextEq, bind_ok]
    cases ok_injective done
    exact ih

/-- Witness of recursive work for a single `lex.exponent_digits_loop` run. -/
structure ExponentDigitWork (source : Slice U8) (start : Usize) (cap value : I128) where
  final : Usize × I128
  visits : Nat
  reads : Nat
  run : lex.exponent_digits_loop source start cap value = ok final
  work : DigitLoopWork source Prod.fst (exponentDigitAdvance cap) (start, value) final visits reads

/-- Each exponent digit is read exactly once by the translated exponent
loop, with at most one additional read to detect the end of the run. -/
theorem exponent_digit_loop_work (source : Slice U8) (start : Usize) (cap value : I128)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9) :
    Nonempty (ExponentDigitWork source start cap value) := by
  obtain ⟨final, visits, reads, work⟩ := digit_loop_witness source Prod.fst (exponentDigitAdvance cap)
    (fun state => 0 ≤ state.2.val ∧ state.2.val ≤ 10 * cap.val + 9) lexerDecimalDigit (by
      intro state octet valid inside decimal
      unfold exponentDigitAdvance
      apply WP.spec_bind (exponent_step cap state.2 octet capBound capNonnegative valid.1 valid.2
        (of_decide_eq_true decimal))
      intro next checked
      have bound := source.length_ineq
      apply WP.spec_bind (Usize.add_spec (x := state.1) (y := 1#usize) (by
        change state.1.val < source.length at inside
        scalar_tac))
      intro position valueEq
      rw [WP.spec_ok]
      exact ⟨checked.2, valueEq⟩) (start, value) ⟨valueNonnegative, valueBound⟩
  exact ⟨{
    final := final
    visits := visits
    reads := reads
    run := work.exponent_result
    work := work
  }⟩

/-- Absent and malformed exponents bypass the exponent digit loop. A
present digit run includes a terminal loop visit. -/
inductive ExponentLoopWork (source : Slice U8) : Nat → Nat → Prop where
  | skipped : ExponentLoopWork source 0 0
  | entered (trace : DigitLoopWork source Prod.fst (exponentDigitAdvance cap)
      (start, 0#i128) final visits reads) : ExponentLoopWork source visits reads

/-- Loop visit and read bounds for `lex.scan_exponent` and `lex.exponent_digits`. -/
structure ExponentLoopBounds (source : Slice U8) (start : Usize)
    (result : core.result.Result lex.Exp fictionet_proto_json.Error) where
  visits : Nat
  reads : Nat
  work : ExponentLoopWork source visits reads
  visitBound : visits ≤ source.length - start.val + 1
  readBound : reads ≤ source.length - start.val
  successBound : ∀ state, result = .Ok state → visits ≤ state.end.val - start.val + 1 ∧ reads ≤ visits

private theorem exponent_digits_work {source : Slice U8} {start : Usize} {marker : U8}
    {result : core.result.Result lex.Exp fictionet_proto_json.Error}
    (scanned : lex.exponent_digits source start marker = ok result) :
    Nonempty (ExponentLoopBounds source start result) := by
  unfold lex.exponent_digits at scanned
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at scanned
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at scanned
    obtain ⟨signed, classified, scanned⟩ := (bind_returns _ _ _).mp scanned
    obtain ⟨digits, moved, scanned⟩ := (bind_returns _ _ _).mp scanned
    have forward : start.val ≤ digits.val := by
      cases signed
      · have same : ok start = ok digits := by simpa using moved
        cases ok_injective same
        exact Nat.le_refl _
      · have run : start + 1#usize = ok digits := by simpa using moved
        have eq := UScalar.add_equiv start 1#usize
        rw [run] at eq
        have pos : digits.val = start.val + 1 := eq.2.1
        omega
    by_cases digitInside : digits.val < source.length
    · rw [lexerByteInBounds source digits digitInside] at scanned
      simp only [bind_ok] at scanned
      obtain ⟨decimal, _, scanned⟩ := (bind_returns _ _ _).mp scanned
      split at scanned
      · obtain ⟨widened, cast, scanned⟩ := (bind_returns _ _ _).mp scanned
        obtain ⟨cap, capped, scanned⟩ := (bind_returns _ _ _).mp scanned
        obtain ⟨⟨final, magnitude⟩, digitsRun, finished⟩ := (bind_returns _ _ _).mp scanned
        have lengthBound := source.length_ineq
        have lengthValue := Slice.len_val source
        have usizeBound : Usize.max ≤ 18446744073709551615 := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
        obtain ⟨sameWidth, widenedRead, widenedEq⟩ := ok_value
          (UScalar.hcast_inBounds_spec .I128 (Slice.len source) (by scalar_tac))
        change lift (UScalar.hcast .I128 (Slice.len source)) = ok widened at cast
        cases ok_injective (widenedRead.symm.trans cast)
        obtain ⟨sameCap, capRead, capValue⟩ := ok_value
          (I128.add_spec (x := widened) (y := 400#i128) (by scalar_tac) (by scalar_tac))
        have capEq := ok_injective (capRead.symm.trans capped)
        have actualCap : cap.val = (source.length : Int) + 400 := by
          rw [← capEq, capValue, widenedEq, lengthValue]
          rfl
        obtain ⟨loopWork⟩ := exponent_digit_loop_work source digits cap 0#i128
          (by rw [actualCap]; scalar_tac) (by rw [actualCap]; omega) (by decide)
          (by rw [actualCap]; scalar_tac)
        have finalEq : loopWork.final = (final, magnitude) :=
          ok_injective (loopWork.run.symm.trans digitsRun)
        have workAt : DigitLoopWork source Prod.fst (exponentDigitAdvance cap) (digits, 0#i128)
            (final, magnitude) loopWork.visits loopWork.reads := finalEq ▸ loopWork.work
        have counted := workAt.counts digitInside.le
        have ending := counted.bounded
        have visitEq := counted.visitsEq
        have readEq := counted.readsEq
        have readBound := counted.readsBound
        dsimp only at visitEq readEq readBound ending
        refine ⟨{
          visits := loopWork.visits
          reads := loopWork.reads
          work := .entered workAt
          visitBound := by omega
          readBound := by omega
          successBound := ?_
        }⟩
        intro state resultEq
        have beforeEnd : loopWork.visits ≤ final.val - start.val + 1 := by omega
        have readVisits : loopWork.reads ≤ loopWork.visits := by split at readEq <;> omega
        rw [resultEq] at finished
        obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
        split at finished
        · obtain ⟨_, _, finished⟩ := (bind_returns _ _ _).mp finished
          cases ok_injective finished
          exact ⟨beforeEnd, readVisits⟩
        · cases ok_injective finished
          exact ⟨beforeEnd, readVisits⟩
      · exact ⟨{
          visits := 0
          reads := 0
          work := .skipped
          visitBound := Nat.zero_le _
          readBound := Nat.zero_le _
          successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
        }⟩
    · exact ⟨{
        visits := 0
        reads := 0
        work := .skipped
        visitBound := Nat.zero_le _
        readBound := Nat.zero_le _
        successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
      }⟩
  · exact ⟨{
      visits := 0
      reads := 0
      work := .skipped
      visitBound := Nat.zero_le _
      readBound := Nat.zero_le _
      successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
    }⟩

theorem scan_exponent_loop_bounds {source : Slice U8} {start : Usize}
    {result : core.result.Result lex.Exp fictionet_proto_json.Error}
    (scanned : lex.scan_exponent source start = ok result) :
    Nonempty (ExponentLoopBounds source start result) := by
  unfold lex.scan_exponent at scanned
  dsimp only at scanned
  split at scanned
  · exact ⟨{
      visits := 0
      reads := 0
      work := .skipped
      visitBound := Nat.zero_le _
      readBound := Nat.zero_le _
      successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
    }⟩
  · obtain ⟨marker, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    obtain ⟨classified, _, scanned⟩ := (bind_returns _ _ _).mp scanned
    split at scanned
    · obtain ⟨next, advanced, scanned⟩ := (bind_returns _ _ _).mp scanned
      have applied := UScalar.add_equiv start 1#usize
      rw [advanced] at applied
      have offset : next.val = start.val + 1 := applied.2.1
      obtain ⟨bounds⟩ := exponent_digits_work scanned
      refine ⟨{
        visits := bounds.visits
        reads := bounds.reads
        work := bounds.work
        visitBound := by have h := bounds.visitBound; omega
        readBound := by have h := bounds.readBound; omega
        successBound := ?_
      }⟩
      intro state same
      obtain ⟨v, r⟩ := bounds.successBound state same
      exact ⟨by omega, r⟩
    · exact ⟨{
        visits := 0
        reads := 0
        work := .skipped
        visitBound := Nat.zero_le _
        readBound := Nat.zero_le _
        successBound := fun _ _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
      }⟩

end JsonProtoSpec
