module

public import JsonProofs.Lemmas.NumberSignificand
public import JsonProofs.Lemmas.NumberExponent
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The number of places between the first significant digit and the units
place. The decimal point occupies a byte without occupying a digit place. -/
def numberAdjustment (point first : Nat) : Int :=
  let offset := (point : Int) - first
  offset - if 0 < offset then 1 else 0

private theorem usize_to_int_bound (value : Usize) : value.val < 2 ^ 64 := by
  have bound := value.hBounds
  rw [UScalarTy.Usize_numBits_eq] at bound
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at bound
  · exact bound.trans (by decide)
  · exact bound

private theorem exponentDigits_decimal (source : Slice U8) (start : Nat) :
    ∀ byte ∈ exponentDigits source start, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  intro byte member
  simpa only [decimalOctet, decide_eq_true_eq] using
    List.mem_takeWhile_imp member

private theorem capped_exponent_bound (digits : List U8) (cap initial : Int)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val ∧ byte.val ≤ 57)
    (nonnegative : 0 ≤ initial) (within : initial ≤ 10 * cap + 9) :
    let result := digits.foldl (cappedExponent cap) initial
    0 ≤ result ∧ result ≤ 10 * cap + 9 := by
  induction digits generalizing initial with
  | nil => exact ⟨nonnegative, within⟩
  | cons byte tail ih =>
    have bounds := decimal byte (by simp)
    simp only [List.foldl_cons]
    apply ih _ (fun digit member => decimal digit (List.mem_cons_of_mem _ member))
    · unfold cappedExponent
      split <;> omega
    · unfold cappedExponent
      split <;> omega

/-- The capped exponent scanner leaves room for the decimal-point adjustment
in signed 128-bit arithmetic, even for a maximally sized slice. -/
theorem ExponentResult.arithmetic_bound {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) :
    -((2 : Int) ^ 80) ≤ exp.value.val ∧ exp.value.val ≤ (2 : Int) ^ 80 := by
  have size := source.length_ineq
  change source.length ≤ Usize.max at size
  have maxSize := usize_to_int_bound (core.num.Usize.MAX)
  have maxValue : (core.num.Usize.MAX : Usize).val = Usize.max := by simp [core.num.Usize.MAX]
  rw [maxValue] at maxSize
  norm_num at maxSize ⊢
  unfold ExponentResult at scanned
  split at scanned
  · split at scanned
    · obtain ⟨_, _, _, value, _⟩ := scanned
      rw [value]
      have bound := capped_exponent_bound (exponentDigits source (exponentDigitStart source (start.val + 1)))
        ((source.length : Int) + 400) 0 (exponentDigits_decimal _ _) (by omega) (by omega)
      dsimp only at bound
      split <;> omega
    · cases scanned
      simp
  · cases scanned
    simp

/-- Exact arithmetic for the exponent bytes recognized by the scanner. -/
def exactExponentValue (source : Slice U8) (start : Usize) : Int :=
  match source.val[start.val]? with
  | some marker =>
    if marker = 101#u8 ∨ marker = 69#u8 then
      let digitsStart := exponentDigitStart source (start.val + 1)
      let magnitude := (exponentDigits source digitsStart).foldl exactExponent 0
      if source.val[start.val + 1]? = some 45#u8 then -magnitude else magnitude
    else 0
  | none => 0

/-- The exponent cutoff cannot change the adjusted exponent while either
the capped or exact exponent remains in the binary64 envelope. -/
theorem ExponentResult.exact_adjustment {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) (shift : Int)
    (low : -(source.length : Int) ≤ shift) (high : shift ≤ source.length) :
    let capped := exp.value.val + shift
    let exactValue := exactExponentValue source start + shift
    capped = exactValue ∨ (308 < capped ∧ 308 < exactValue) ∨
      (capped < -324 ∧ exactValue < -324) := by
  cases read : source.val[start.val]? with
  | some marker =>
    by_cases markerFound : marker = 101#u8 ∨ marker = 69#u8
    · simp only [ExponentResult, read, markerFound, ↓reduceIte] at scanned
      obtain ⟨_, _, _, value, _⟩ := scanned
      simp only [exactExponentValue, read, markerFound, ↓reduceIte]
      rw [value]
      have decimal := exponentDigits_decimal source (exponentDigitStart source (start.val + 1))
      have agrees := exponent_cutoff_agrees _ source.length shift (fun digit member => (decimal digit member).1) low high
      dsimp only at agrees ⊢
      split
      · rcases agrees with same | outside
        · exact Or.inl same.2
        · exact Or.inr (Or.inr ⟨outside.2.2.1, outside.2.2.2⟩)
      · rcases agrees with same | outside
        · exact Or.inl same.1
        · exact Or.inr (Or.inl ⟨outside.1, outside.2.1⟩)
    · simp only [ExponentResult, read, markerFound, ↓reduceIte] at scanned
      cases scanned
      simp only [exactExponentValue, read]
      rw [ite_eq_right markerFound]
      exact Or.inl rfl
  | none =>
    simp only [ExponentResult, read] at scanned
    cases scanned
    simp only [exactExponentValue, read]
    exact Or.inl rfl

private theorem rangeOctets_bounds {digits : List U8} {adjusted : Int}
    (accepted : binary64RangeOctets digits adjusted = true) :
    -324 ≤ adjusted ∧ adjusted ≤ 308 := by
  unfold binary64RangeOctets at accepted
  by_cases outside : adjusted < -324 ∨ 308 < adjusted
  · simp [outside] at accepted
  · omega

/-- After finding the significant digits, the translated normalizer adds the
decimal-point adjustment exactly. On acceptance its signed 16-bit exponent
has that exact value and the number retains the scanned source positions. -/
theorem finish_nonzero_spec {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {digits : List U8}
    (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (integerBound : integer.val < Usize.max) (lastBound : mantissa.last.val < Usize.max)
    (exponentLow : -((2 : Int) ^ 80) ≤ exp.value.val)
    (exponentHigh : exp.value.val ≤ (2 : Int) ^ 80) :
    let adjusted := exp.value.val + numberAdjustment mantissa.point.val mantissa.first.val
    WP.spec (lex.finish_nonzero source integer mantissa exp sign) (fun result =>
      if binary64RangeOctets digits adjusted then
        ∃ number, result = .Ok number ∧ number.exponent.val = adjusted ∧
          number.end = exp.end ∧ number.first = mantissa.first ∧ number.last = mantissa.last ∧
          number.point = mantissa.point ∧ number.sign = sign ∧ number.magnitude = .Nonzero ∧
          number.spelling = (match exp.spelling with
            | .Alternate => .Alternate
            | .Canonical => if mantissa.first = integer ∧ mantissa.point.val = integer.val + 1 ∧
                mantissa.last.val + 1 = mantissa.end.val ∧ exp.value.val = adjusted
              then .Canonical else .Alternate)
      else result = .Err .NumberRange) := by
  dsimp only
  have pointBound := usize_to_int_bound mantissa.point
  have firstBound := usize_to_int_bound mantissa.first
  norm_num at pointBound firstBound exponentLow exponentHigh
  unfold lex.finish_nonzero
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 mantissa.point (by
    rw [IScalar.max_IScalarTy_I128_eq]
    scalar_tac))
  intro point pointValue
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I128 mantissa.first (by
    rw [IScalar.max_IScalarTy_I128_eq]
    scalar_tac))
  intro first firstValue
  apply WP.spec_bind (I128.sub_spec (x := point) (y := first) (by scalar_tac) (by scalar_tac))
  intro offset offsetValue
  simp only [lift, bind_ok]
  let correction := core.convert.num.FromI128Bool.from (decide (offset > 0#i128))
  have correctionValue : correction.val = if 0 < offset.val then 1 else 0 := by
    simp only [correction, core.convert.num.FromI128Bool.from, IScalar.lt_equiv,
      show (0#i128).val = 0 from rfl]
    by_cases positive : 0 < offset.val <;> simp [positive]
  have correctionBound : 0 ≤ correction.val ∧ correction.val ≤ 1 := by
    rw [correctionValue]
    split <;> omega
  apply WP.spec_bind (I128.sub_spec (x := offset) (y := correction) (by scalar_tac) (by scalar_tac))
  intro shift shiftValue
  have shiftEq : shift.val = numberAdjustment mantissa.point.val mantissa.first.val := by
    rw [shiftValue, correctionValue, offsetValue, pointValue, firstValue, numberAdjustment]
  apply WP.spec_bind (I128.add_spec (x := exp.value) (y := shift) (by scalar_tac) (by scalar_tac))
  intro adjusted adjustedValue
  have adjustedEq : adjusted.val = exp.value.val +
      numberAdjustment mantissa.point.val mantissa.first.val := by rw [adjustedValue, shiftEq]
  rw [← adjustedEq, check_range_refines run adjusted]
  cases range : binary64RangeOctets digits adjusted.val with
  | false => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | true =>
    simp only [↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := integer) (y := 1#usize) (by scalar_tac))
    intro nextInteger nextIntegerValue
    apply WP.spec_bind (Usize.add_spec (x := mantissa.last) (y := 1#usize) (by scalar_tac))
    intro nextLast nextLastValue
    have checked := rangeOctets_bounds range
    have exponentValue : (IScalar.cast .I16 adjusted).val = adjusted.val := by
      simpa only [lift, WP.spec_ok] using IScalar.cast_inBounds_spec .I16 adjusted (by
        simpa using (show I16.min ≤ adjusted.val ∧ adjusted.val ≤ I16.max from
          ⟨by scalar_tac, by scalar_tac⟩))
    cases expSpelling : exp.spelling
    all_goals
      simp only [bind_ok, Bool.and_eq_true, decide_eq_true_eq,
        UScalar.eq_equiv, IScalar.eq_equiv, nextIntegerValue, nextLastValue,
        show (1#usize).val = 1 from rfl]
    · split <;> rename_i spellingTest <;> rw [WP.spec_ok] <;>
        refine ⟨_, rfl, exponentValue, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · rw [ite_eq_left]
        simpa only [and_assoc, and_true, eq_comm (b := mantissa.end.val)] using spellingTest
      · rw [ite_eq_right]
        simpa only [and_assoc, and_true, eq_comm (b := mantissa.end.val)] using spellingTest
    · simp [WP.spec_ok, exponentValue]

end JsonProtoSpec
