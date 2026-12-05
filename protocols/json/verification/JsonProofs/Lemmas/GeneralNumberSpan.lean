module

public import JsonProofs.Lemmas.CanonicalNumberSpan
public import JsonProofs.Lemmas.GeneralDecimal
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.NumberBridge
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- A successful exponent scan reads a legal general exponent on the exact
consumed span, including either marker, any optional sign, and leading zeroes. -/
theorem ExponentResult.general_text {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) :
    GeneralExponentText (numberSpanChars source start.val exp.end.val) (exactExponentValue source start) := by
  cases markerRead : source.val[start.val]? with
  | none =>
    simp only [ExponentResult, markerRead] at scanned
    cases scanned
    simpa only [numberSpanChars, numberSpanOctets, Nat.sub_self, List.take_zero, List.map_nil,
      exactExponentValue, markerRead] using GeneralExponentText.omitted
  | some marker =>
    by_cases markerFound : marker = 101#u8 ∨ marker = 69#u8
    · simp only [ExponentResult, markerRead, markerFound, ↓reduceIte] at scanned
      obtain ⟨nonempty, ending, _, _, _⟩ := scanned
      let runStart := exponentDigitStart source (start.val + 1)
      let digits := exponentDigits source runStart
      change digits ≠ [] at nonempty
      change exp.end.val = runStart + digits.length at ending
      have decimal := exponent_digits_are_decimal source runStart
      change ∀ b ∈ digits, 48 ≤ b.val ∧ b.val ≤ 57 at decimal
      have afterMarker : start.val + 1 ≤ runStart := by
        change start.val + 1 ≤ exponentDigitStart source (start.val + 1)
        unfold exponentDigitStart
        split <;> omega
      have digitLength : 0 < digits.length := List.length_pos_iff.mpr nonempty
      rw [chars_span_signed markerRead (by omega : start.val < exp.end.val)]
      have allowed : Char.ofNat marker.val = 'e' ∨ Char.ofNat marker.val = 'E' := by
        rcases markerFound with rfl | rfl <;> decide
      have digitText : numberSpanChars source runStart exp.end.val = digits.map (fun byte => Char.ofNat byte.val) := by
        unfold numberSpanChars numberSpanOctets
        rw [ending, Nat.add_sub_cancel_left, decimal_span]
      have cast := exact_exponent_fold digits 0 (fun b mem => (decimal b mem).1)
      change digits.foldl exactExponent (0 : Int) = _ at cast
      have fold := octet_decimal_fold digits 0
      have digitsPresent : digits.map (fun byte => Char.ofNat byte.val) ≠ [] := by
        intro empty
        exact nonempty (List.map_eq_nil_iff.mp empty)
      have charsDecimal : ∀ c ∈ digits.map (fun byte => Char.ofNat byte.val), '0' ≤ c ∧ c ≤ '9' := by
        intro c member
        obtain ⟨byte, found, rfl⟩ := List.mem_map.mp member
        exact byte_char_decimal (decimal byte found)
      simp only [exactExponentValue, markerRead, markerFound, ↓reduceIte]
      change GeneralExponentText _ (if source.val[start.val + 1]? = some 45#u8
        then -(digits.foldl exactExponent 0) else digits.foldl exactExponent 0)
      simp only [cast, ← fold]
      by_cases minus : source.val[start.val + 1]? = some 45#u8
      · have afterSign : runStart = start.val + 1 + 1 := by
          simp [runStart, exponentDigitStart, minus]
        rw [ite_eq_left minus, chars_span_signed minus (by omega), ← afterSign, digitText]
        exact .present allowed .minus digitsPresent charsDecimal
      by_cases plus : source.val[start.val + 1]? = some 43#u8
      · have afterSign : runStart = start.val + 1 + 1 := by
          simp [runStart, exponentDigitStart, plus]
        rw [ite_eq_right minus, chars_span_signed plus (by omega), ← afterSign, digitText]
        exact .present allowed .plus digitsPresent charsDecimal
      · have noSign : runStart = start.val + 1 := by
          simp [runStart, exponentDigitStart, plus, minus]
        rw [ite_eq_right minus, ← noSign, digitText]
        exact .present allowed .omitted digitsPresent charsDecimal
    · simp only [ExponentResult, markerRead, markerFound, ↓reduceIte] at scanned
      cases scanned
      simpa only [numberSpanChars, numberSpanOctets, Nat.sub_self, List.take_zero, List.map_nil,
        exactExponentValue, markerRead, markerFound, ↓reduceIte] using GeneralExponentText.omitted

private theorem integer_span (source : Slice U8) (start : Nat) :
    numberSpanOctets source start (start + (integerDigits source start).length) = integerDigits source start := by
  by_cases zero : source.val[start]? = some 48#u8
  · rw [show integerDigits source start = [48#u8] by simp [integerDigits, zero]]
    rw [octets_span_head zero (by simp)]
    simp [numberSpanOctets]
  · simp only [numberSpanOctets, integerDigits, zero, ↓reduceIte, Nat.add_sub_cancel_left, decimal_span]

private theorem integer_decimal (source : Slice U8) (start : Nat) :
    ∀ byte ∈ integerDigits source start, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  intro byte member
  by_cases zero : source.val[start]? = some 48#u8
  · simp [integerDigits, zero] at member
    subst byte
    decide
  · simp only [integerDigits, zero, ↓reduceIte] at member
    exact exponent_digits_are_decimal source start byte member

private theorem integer_no_leading_zeroes (source : Slice U8) (start : Nat) :
    ¬ ((integerDigits source start).head? = some 48#u8 ∧ 1 < (integerDigits source start).length) := by
  rintro ⟨head, length⟩
  by_cases zero : source.val[start]? = some 48#u8
  · simp [integerDigits, zero] at length
  · have found := integer_run_read source start 0 (by omega)
    rw [Nat.add_zero, ← List.head?_eq_getElem?, head] at found
    exact zero found

private theorem fraction_point_read {source : Slice U8} {point : Nat} {digits : List U8}
    (read : fractionDigits source point = some digits) (nonempty : digits ≠ []) :
    source.val[point]? = some 46#u8 := by
  unfold fractionDigits at read
  split at read
  · assumption
  · exact (nonempty (Option.some.inj read).symm).elim

private theorem fraction_span {source : Slice U8} {point last : Nat} {digits : List U8}
    (read : fractionDigits source point = some digits)
    (ending : last = point + if digits.isEmpty then 0 else digits.length + 1) :
    numberSpanOctets source (point + 1) last = digits := by
  by_cases empty : digits = []
  · simp [empty, numberSpanOctets] at ending ⊢
    omega
  · have notEmpty : digits.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at ending
    have spanLength : last - (point + 1) = digits.length := by omega
    have run := fraction_run_source source point digits read empty
    unfold numberSpanOctets
    rw [spanLength, run, decimal_span]

private theorem fraction_decimal {source : Slice U8} {point : Nat} {digits : List U8}
    (read : fractionDigits source point = some digits) :
    ∀ byte ∈ digits, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  by_cases empty : digits = []
  · simp [empty]
  · rw [fraction_run_source source point digits read empty]
    exact exponent_digits_are_decimal source _

private theorem general_mantissa_span {source : Slice U8} {integer point last : Nat} {fraction : List U8}
    (marked : point = integer + (integerDigits source integer).length)
    (fractionRead : fractionDigits source point = some fraction)
    (ending : last = point + if fraction.isEmpty then 0 else fraction.length + 1) :
    numberSpanChars source integer last =
      (integerDigits source integer).map (fun byte => Char.ofNat byte.val) ++
        (if fraction.isEmpty then [] else '.' :: fraction.map (fun byte => Char.ofNat byte.val)) := by
  have firstBound : integer ≤ point := by omega
  have lastBound : point ≤ last := by omega
  rw [span_concat source _ _ _ firstBound lastBound]
  have integerChars : numberSpanChars source integer point =
      (integerDigits source integer).map (fun byte => Char.ofNat byte.val) := by
    rw [marked, numberSpanChars, integer_span]
  rw [integerChars]
  congr 1
  by_cases empty : fraction = []
  · simp only [empty, List.isEmpty_nil, ↓reduceIte, Nat.add_zero] at ending ⊢
    simp [ending, numberSpanChars, numberSpanOctets]
  · have notEmpty : fraction.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    have nonemptySpan : point < last := by simp [notEmpty] at ending; omega
    have pointRead := fraction_point_read fractionRead empty
    rw [chars_span_signed pointRead nonemptySpan, numberSpanChars, fraction_span fractionRead ending]
    simp [notEmpty]

private theorem nonzero_positions_empty_iff (base : Nat) (digits : List U8) :
    nonzeroPositions base digits = [] ↔ ∀ digit ∈ digits, digit = 48#u8 := by
  induction digits generalizing base with
  | nil => simp [nonzeroPositions]
  | cons byte tail ih =>
    by_cases zero : byte = 48#u8 <;>
      simp [nonzeroPositions, zero, ih]

private theorem scanned_zero_digits {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {fraction : List U8}
    (marked : mantissa.point.val = integer.val + (integerDigits source integer.val).length)
    (ending : mantissa.end.val = mantissa.point.val + if fraction.isEmpty then 0 else fraction.length + 1)
    (within : mantissa.end.val ≤ source.length)
    (first : MantissaOffsets mantissa
      ((nonzeroPositions integer.val (integerDigits source integer.val) ++
        nonzeroPositions (mantissa.point.val + 1) fraction).head?.getD Usize.max)
      ((nonzeroPositions integer.val (integerDigits source integer.val) ++
        nonzeroPositions (mantissa.point.val + 1) fraction).getLast?.getD integer.val))
    (sentinel : mantissa.first = core.num.Usize.MAX) :
    ∀ digit ∈ integerDigits source integer.val ++ fraction, digit = 48#u8 := by
  let whole := nonzeroPositions integer.val (integerDigits source integer.val)
  let decimals := nonzeroPositions (mantissa.point.val + 1) fraction
  have maxValue : (core.num.Usize.MAX : Usize).val = Usize.max := by simp [core.num.Usize.MAX]
  have maxBound := source.length_ineq
  change source.length ≤ Usize.max at maxBound
  have beforeEnd : ∀ pos ∈ whole ++ decimals, pos < mantissa.end.val := by
    intro pos mem
    rcases List.mem_append.mp mem with before | after
    · have bound := (nonzeroPositions_mem before).2
      omega
    · have bound := (nonzeroPositions_mem after).2
      have present : fraction.isEmpty = false := by
        cases fraction with
        | nil => simp [decimals, nonzeroPositions] at after
        | cons => rfl
      simp only [present, Bool.false_eq_true, ↓reduceIte] at ending
      omega
  have positionsEq : whole ++ decimals = [] := by
    by_contra notEmpty
    have headFound := first.1
    change mantissa.first.val = (whole ++ decimals).head?.getD Usize.max at headFound
    rw [List.head?_eq_some_head notEmpty, sentinel, maxValue] at headFound
    have inside := beforeEnd _ (List.head_mem notEmpty)
    simp at headFound
    omega
  obtain ⟨wholeEmpty, fractionEmpty⟩ := List.append_eq_nil_iff.mp positionsEq
  intro digit member
  rcases List.mem_append.mp member with inWhole | inFraction
  · exact (nonzero_positions_empty_iff _ _).mp wholeEmpty _ inWhole
  · exact (nonzero_positions_empty_iff _ _).mp fractionEmpty _ inFraction

private theorem map_decimal {bytes : List U8} (decimal : ∀ byte ∈ bytes, 48 ≤ byte.val ∧ byte.val ≤ 57) :
    ∀ c ∈ bytes.map (fun byte => Char.ofNat byte.val), '0' ≤ c ∧ c ≤ '9' := by
  intro c member
  obtain ⟨byte, found, rfl⟩ := List.mem_map.mp member
  exact byte_char_decimal (decimal byte found)

private theorem mapped_integer_leading {source : Slice U8} {integer : Nat} :
    ¬ (((integerDigits source integer).map (fun byte => Char.ofNat byte.val)).head? = some '0' ∧
      1 < ((integerDigits source integer).map (fun byte => Char.ofNat byte.val)).length) := by
  rintro ⟨first, length⟩
  rw [List.length_map] at length
  rw [List.head?_map] at first
  cases original : (integerDigits source integer).head? with
  | none => simp [original] at first
  | some digit =>
    have same : Char.ofNat digit.val = '0' := by
      simpa only [original, Option.map_some, Option.some.injEq] using first
    have zero : digit = 48#u8 := by
      by_contra different
      exact byte_char_nonzero different same
    exact integer_no_leading_zeroes source integer ⟨zero ▸ original, length⟩

/-- A mantissa containing only zero digits has exact zero meaning regardless
of the legal exponent suffix consumed by the translated scanner. -/
theorem general_zero_components {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} (sign : lex.Sign) (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (exponentScan : ExponentResult source mantissa.end (.Ok exp)) (zero : mantissa.first = core.num.Usize.MAX) :
    generalNumber ((if numberNegative sign then ['-'] else []) ++
      numberSpanChars source integer.val exp.end.val) = some .zero := by
  have progress := mantissaScan.progress
  obtain ⟨fraction, wholeNonempty, fractionRead, point, ending, within, offsets⟩ := mantissaScan
  rw [← point] at fractionRead ending offsets
  have onlyZero := scanned_zero_digits point ending within offsets zero
  let wholeChars := (integerDigits source integer.val).map (fun byte => Char.ofNat byte.val)
  let fractionChars := fraction.map (fun byte => Char.ofNat byte.val)
  have drops : (wholeChars ++ fractionChars).dropWhile (· == '0') = [] := by
    apply List.dropWhile_eq_nil_iff.mpr
    intro char member
    rw [← List.map_append] at member
    obtain ⟨byte, original, rfl⟩ := List.mem_map.mp member
    rw [onlyZero byte original]
    decide
  have integerCharsPresent : wholeChars ≠ [] := by
    intro empty
    exact wholeNonempty (List.map_eq_nil_iff.mp empty)
  have integerCharacters := map_decimal (integer_decimal source integer.val)
  have fractionCharacters := map_decimal (fraction_decimal fractionRead)
  have exponentCharacters := exponentScan.general_text
  have parsed := generalNumber_components (numberNegative sign) wholeChars fractionChars
    (numberSpanChars source mantissa.end.val exp.end.val) (exactExponentValue source mantissa.end)
    integerCharsPresent integerCharacters mapped_integer_leading fractionCharacters exponentCharacters
  have lexeme : numberSpanChars source integer.val exp.end.val =
      wholeChars ++ (if fractionChars.isEmpty then [] else '.' :: fractionChars) ++
        numberSpanChars source mantissa.end.val exp.end.val := by
    have endBound := (exponentScan.end_bound within).1
    rw [span_concat source _ mantissa.end.val _ (by omega) endBound,
      general_mantissa_span point fractionRead ending]
    simp only [wholeChars, fractionChars, List.isEmpty_map]
  rw [lexeme]
  simpa only [List.append_assoc, drops, List.isEmpty_nil, ↓reduceIte,
    Decimal.interoperable_zero, Int.reduceLT, or_self] using parsed

/-- A zero result in either spelling mode agrees with the independent
general number parser on the exact consumed span. -/
theorem scan_general_zero_span {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) (zero : number.magnitude = .Zero) :
    generalNumber (numberSpanChars source start.val number.end.val) = some .zero := by
  unfold lex.scan_number at accepted
  by_cases inside : start.val < source.length
  · rw [lexerByteInBounds source start inside] at accepted
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
    obtain ⟨sign, signRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨flag, flagRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨offset, offsetRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨integer, integerRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    have flagValue : flag = numberNegative sign := by
      cases sign <;> exact (ok_injective flagRead).symm
    have offsetValue : offset.val = if numberNegative sign then 1 else 0 := by
      have offsetEq := ok_injective offsetRead
      rw [← offsetEq, flagValue]
      cases sign <;> rfl
    have arithmetic := UScalar.add_equiv start offset
    rw [integerRead] at arithmetic
    have integerEq : integer.val = start.val + if numberNegative sign then 1 else 0 := by
      rw [arithmetic.2.1, offsetValue]
    have integerAfter : start.val ≤ integer.val := by omega
    have negativeRead : numberNegative sign = true → source.val[start.val]? = some 45#u8 := by
      intro negative
      split at signRead
      · rw [List.getElem?_eq_getElem inside]
        rename_i _ _ read
        rw [read]
        rfl
      · have state : sign = .Positive := (ok_injective signRead).symm
        rw [state] at negative
        contradiction
    obtain ⟨whole, mantissaRead, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases whole with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok mantissa =>
      simp only [bind_ok] at accepted
      have mantissaScan := scan_mantissa_spec source integer
      rw [mantissaRead, WP.spec_ok] at mantissaScan
      obtain ⟨option, exponentRead, accepted⟩ := (bind_returns _ _ _).mp accepted
      cases option with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok exp =>
        simp only [bind_ok] at accepted
        have mantissaProgress := mantissaScan.progress
        have exponentScan := scan_exponent_spec source mantissa.end mantissaProgress.2.2
        rw [exponentRead, WP.spec_ok] at exponentScan
        have expProgress := exponentScan.end_bound mantissaProgress.2.2
        split at accepted
        · rename_i sentinel
          obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
          have endEq : number.end = exp.end := by
            split at accepted <;>
              exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm
          rw [endEq]
          have parsed := general_zero_components sign mantissaScan exponentScan sentinel
          cases negative : numberNegative sign with
          | false =>
            have intStart : integer.val = start.val := by simp [negative] at integerEq; exact integerEq
            simpa only [negative, Bool.false_eq_true, ↓reduceIte, List.nil_append, intStart] using parsed
          | true =>
            have text := chars_span_signed (negativeRead negative) (by omega : start.val < exp.end.val)
            have intAfter : integer.val = start.val + 1 := by simp [negative] at integerEq; exact integerEq
            have minus : Char.ofNat (45#u8).val = '-' := rfl
            rw [minus, ← intAfter] at text
            rw [text]
            simpa only [negative, ↓reduceIte, List.singleton_append] using parsed
        · rename_i nonzero
          obtain ⟨digits, _, checked⟩ := finish_nonzero_interoperable (sign := sign) mantissaScan exponentScan nonzero
          rw [accepted, WP.spec_ok] at checked
          let expected := Decimal.nonzero (numberNegative sign) (decimalDigits digits)
            (exactExponentValue source mantissa.end + numberAdjustment mantissa.point.val mantissa.first.val -
              (digits.length - 1 : Nat))
          change (if expected.interoperable then _ else _) at checked
          by_cases interoperable : expected.interoperable = true
          · simp only [interoperable, ↓reduceIte] at checked
            obtain ⟨result, resultEq, _, _, _, _, _, _, magnitude, _⟩ := checked
            cases core.result.Result.Ok.inj resultEq
            rw [zero] at magnitude
            contradiction
          · simp only [interoperable, Bool.false_eq_true, ↓reduceIte] at checked
            contradiction
  · rw [lexerByteOutOfBounds source start (Nat.le_of_not_gt inside)] at accepted
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

end JsonProtoSpec
