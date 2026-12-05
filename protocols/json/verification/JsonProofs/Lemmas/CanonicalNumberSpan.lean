module

public import JsonProofs.Lemmas.CanonicalDecimal
public import JsonProofs.Lemmas.NumberBridge
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- Extract the octets of a number span. -/
def numberSpanOctets (source : Slice U8) (first last : Nat) : List U8 :=
  (source.val.drop first).take (last - first)

/-- ASCII conversion of a source interval recognized as a number lexeme. -/
def numberSpanChars (source : Slice U8) (first last : Nat) : List Char :=
  (numberSpanOctets source first last).map (fun byte => Char.ofNat byte.val)

private theorem byte_char_value (byte : U8) : (Char.ofNat byte.val).toNat = byte.val := by
  have bound : byte.val < 256 := by scalar_tac
  have valid : byte.val.isValidChar := Or.inl (by omega)
  rw [Char.ofNat, dite_eq_left valid]
  rfl

private theorem byte_char_decimal {byte : U8} (digit : 48 ≤ byte.val ∧ byte.val ≤ 57) :
    '0' ≤ Char.ofNat byte.val ∧ Char.ofNat byte.val ≤ '9' := by
  simpa only [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val, byte_char_value,
    show '0'.toNat = 48 from rfl, show '9'.toNat = 57 from rfl] using digit

private theorem byte_char_nonzero {byte : U8} (nonzero : byte ≠ 48#u8) :
    Char.ofNat byte.val ≠ '0' := by
  intro same
  apply nonzero
  apply UScalar.eq_of_val_eq
  simpa only [byte_char_value, show (48#u8).val = '0'.toNat from rfl] using congrArg Char.toNat same

private theorem octet_decimal_fold (digits : List U8) (initial : Nat) :
    (digits.map (fun (byte : U8) => Char.ofNat byte.val)).foldl
        (fun n c => 10 * n + (c.toNat - 48)) initial =
      digits.foldl (fun n digit => 10 * n + (digit.val - 48)) initial := by
  induction digits generalizing initial with
  | nil => rfl
  | cons byte digits ih => simp only [List.map_cons, List.foldl_cons, byte_char_value, ih]

private theorem exact_exponent_fold (digits : List U8) (initial : Nat)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val) :
    digits.foldl exactExponent (initial : Int) =
      (digits.foldl (fun n byte => 10 * n + (byte.val - 48)) initial : Nat) := by
  induction digits generalizing initial with
  | nil => rfl
  | cons byte rest ih =>
    have lower := decimal byte (by simp)
    simp only [List.foldl_cons, exactExponent]
    have next : (10 * initial + (byte.val - 48) : Nat) =
        (10 * (initial : Int) + ((byte.val : Int) - 48)) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub lower]
      rfl
    rw [← next]
    exact ih _ (fun byte member => decimal byte (List.mem_cons_of_mem _ member))

private theorem decimal_span (source : Slice U8) (start : Nat) :
    (source.val.drop start).take (exponentDigits source start).length = exponentDigits source start := by
  obtain ⟨suffix, rest⟩ := List.takeWhile_prefix (l := source.val.drop start) decimalOctet
  change exponentDigits source start ++ suffix = source.val.drop start at rest
  rw [← rest, List.take_left]

private theorem octets_span_head {source : Slice U8} {start last : Nat} {byte : U8}
    (head : source.val[start]? = some byte) (nonempty : start < last) :
    numberSpanOctets source start last = byte :: numberSpanOctets source (start + 1) last := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp head
  unfold numberSpanOctets
  have length : last - start = (last - (start + 1)) + 1 := by omega
  nth_rw 1 [length, List.drop_eq_getElem_cons inside]
  rw [same]
  rfl

private theorem chars_span_signed {source : Slice U8} {start last : Nat} {byte : U8}
    (head : source.val[start]? = some byte) (nonempty : start < last) :
    numberSpanChars source start last = Char.ofNat byte.val :: numberSpanChars source (start + 1) last := by
  unfold numberSpanChars
  rw [octets_span_head head nonempty, List.map_cons]

private theorem span_concat (source : Slice U8) (first middle last : Nat)
    (left : first ≤ middle) (right : middle ≤ last) :
    numberSpanChars source first last = numberSpanChars source first middle ++ numberSpanChars source middle last := by
  have total : last - first = (middle - first) + (last - middle) := by omega
  have middleEq : first + (middle - first) = middle := by omega
  simp only [numberSpanChars, numberSpanOctets]
  conv_lhs => rw [total, List.take_add, List.drop_drop, middleEq, List.map_append]

private theorem SignificandDigits.after_point {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (afterPoint : point.val ≤ cursor.val) (pointNotLast : point ≠ last) :
    digits = numberSpanOctets source (max (point.val + 1) cursor.val) (last.val + 1) := by
  induction run with
  | @exhausted cursor past =>
    have empty : last.val + 1 - max (point.val + 1) cursor.val = 0 := by omega
    simp only [numberSpanOctets, empty, List.take_zero]
  | @digit cursor slot following octet tail inside located read advance run ih =>
    have slotEq : slot.val = max (point.val + 1) cursor.val := by
      by_cases same : cursor = point
      · subst cursor
        simp [located]
      · have different : cursor.val ≠ point.val := fun eq => same (UScalar.eq_of_val_eq eq)
        simp only [same, ↓reduceIte, Nat.add_zero] at located
        rw [located, max_eq_right (by omega)]
    have bound : slot.val ≤ last.val := by
      have different : point.val ≠ last.val := fun eq => pointNotLast (UScalar.eq_of_val_eq eq)
      omega
    have next : max (point.val + 1) following.val = slot.val + 1 := by
      rw [max_eq_right (by omega), advance]
    rw [← slotEq, octets_span_head read (by omega)]
    rw [ih (by omega), next]

private theorem exponent_digits_are_decimal (source : Slice U8) (start : Nat) :
    ∀ byte ∈ exponentDigits source start, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
  intro byte member
  simpa only [decimalOctet, decide_eq_true_eq] using List.mem_takeWhile_imp member

/-- The exponent bytes of a successful scan marked canonical parse to the
exact signed exponent, including omitted exponent and either allowed sign. -/
theorem ExponentResult.canonical_text {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) (canonical : exp.spelling = .Canonical) :
    CanonicalExponentText (numberSpanChars source start.val exp.end.val) (exactExponentValue source start) := by
  cases markerRead : source.val[start.val]? with
  | none =>
    simp only [ExponentResult, markerRead] at scanned
    cases scanned
    simpa only [numberSpanChars, numberSpanOctets, Nat.sub_self, List.take_zero, List.map_nil,
      exactExponentValue, markerRead]
      using CanonicalExponentText.omitted
  | some marker =>
    by_cases markerFound : marker = 101#u8 ∨ marker = 69#u8
    · simp only [ExponentResult, markerRead, markerFound, ↓reduceIte] at scanned
      obtain ⟨nonempty, ending, _, _, spelling⟩ := scanned
      have spellingTests : marker = 101#u8 ∧ source.val[start.val + 1]? ≠ some 43#u8 ∧
          (exponentDigits source (exponentDigitStart source (start.val + 1))).head? ≠ some 48#u8 := by
        rw [canonical] at spelling
        split at spelling
        · assumption
        · contradiction
      have exponentHead := spellingTests.1 ▸ markerRead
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
      have text := chars_span_signed exponentHead (by omega : start.val < exp.end.val)
      rw [text]
      have eChar : Char.ofNat (101#u8).val = 'e' := rfl
      rw [eChar]
      have digitText : numberSpanChars source runStart exp.end.val = digits.map (fun byte => Char.ofNat byte.val) := by
        unfold numberSpanChars numberSpanOctets
        rw [ending, Nat.add_sub_cancel_left, decimal_span]
      have cast := exact_exponent_fold digits 0 (fun b mem => (decimal b mem).1)
      change digits.foldl exactExponent (0 : Int) = _ at cast
      have fold := octet_decimal_fold digits 0
      simp only [exactExponentValue, markerRead, markerFound, ↓reduceIte]
      change CanonicalExponentText _ (if source.val[start.val + 1]? = some 45#u8
        then -(digits.foldl exactExponent 0) else digits.foldl exactExponent 0)
      simp only [cast, ← fold]
      cases digitRun : digits with
      | nil => exact (nonempty digitRun).elim
      | cons first rest =>
        have firstNonzero : first ≠ 48#u8 := fun zero => spellingTests.2.2 (by
          change digits.head? = some 48#u8
          simp [digitRun, zero])
        have firstBound : '0' ≤ Char.ofNat first.val ∧ Char.ofNat first.val ≤ '9' :=
          byte_char_decimal (decimal first (digitRun ▸ List.mem_cons_self ..))
        have tailDecimal : ∀ c ∈ rest.map (fun byte => Char.ofNat byte.val), '0' ≤ c ∧ c ≤ '9' := by
          intro c member
          obtain ⟨byte, found, rfl⟩ := List.mem_map.mp member
          exact byte_char_decimal (decimal byte (digitRun ▸ List.mem_cons_of_mem _ found))
        by_cases negative : source.val[start.val + 1]? = some 45#u8
        · have afterSign : runStart = start.val + 1 + 1 := by
            simp [runStart, exponentDigitStart, negative]
          rw [ite_eq_left negative, chars_span_signed negative (by omega), ← afterSign, digitText]
          have minusChar : Char.ofNat (45#u8).val = '-' := rfl
          rw [minusChar]
          simpa only [digitRun, List.map_cons] using
            CanonicalExponentText.negative (byte_char_nonzero firstNonzero) firstBound tailDecimal
        · have noSign : runStart = start.val + 1 := by
            simp [runStart, exponentDigitStart, spellingTests.2.1, negative]
          rw [ite_eq_right negative, ← noSign, digitText]
          simpa only [digitRun, List.map_cons] using
            CanonicalExponentText.positive (byte_char_nonzero firstNonzero) firstBound tailDecimal
    · simp only [ExponentResult, markerRead, markerFound, ↓reduceIte] at scanned
      cases scanned
      simpa only [numberSpanChars, numberSpanOctets, Nat.sub_self, List.take_zero, List.map_nil, exactExponentValue,
        markerRead, markerFound, ↓reduceIte] using CanonicalExponentText.omitted

/-- In a canonical mantissa, the first coefficient digit precedes the
decimal point and any remaining coefficient digits make up the fraction. -/
theorem MantissaScanResult.canonical_text {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {digits : List U8} (scanned : MantissaScanResult source integer (.Ok mantissa))
    (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (firstPosition : mantissa.first = integer) (pointPosition : mantissa.point.val = integer.val + 1)
    (lastPosition : mantissa.last.val + 1 = mantissa.end.val) :
    ∃ first fraction, digits = first :: fraction ∧
      numberSpanChars source integer.val mantissa.end.val = Char.ofNat first.val ::
        (if fraction.isEmpty then [] else '.' :: fraction.map (fun byte => Char.ofNat byte.val)) := by
  have beforeEnd : integer.val < mantissa.end.val := by
    have progress := scanned.progress
    omega
  obtain ⟨parsedFraction, _, fractionRead, point, ending, bounded, _⟩ := scanned
  rw [← point] at ending fractionRead
  have pointNotLast : mantissa.point ≠ mantissa.last := by
    intro same
    have equal := congrArg UScalar.val same
    cases parsedFraction <;> simp at ending <;> omega
  have firstDifferent : integer ≠ mantissa.point := by
    intro same
    have equal := congrArg UScalar.val same
    omega
  cases run with
  | exhausted past =>
    rw [firstPosition] at past
    omega
  | @digit _ slot following first fraction _ located read advance tail =>
    rw [firstPosition] at located
    simp only [firstDifferent, ↓reduceIte, Nat.add_zero] at located
    have next : following.val = mantissa.point.val := by omega
    have tailBytes := tail.after_point next.ge pointNotLast
    rw [next, max_eq_left (Nat.le_succ _), lastPosition] at tailBytes
    rw [located] at read
    rw [chars_span_signed read beforeEnd, ← pointPosition]
    refine ⟨first, fraction, rfl, ?_⟩
    have inner : numberSpanChars source (mantissa.point.val + 1) mantissa.end.val =
        fraction.map (fun byte => Char.ofNat byte.val) := by
      unfold numberSpanChars
      rw [tailBytes]
    cases parsedFraction with
    | nil =>
      have endpoint : mantissa.end.val = mantissa.point.val := by simpa using ending
      have empty : fraction = [] := by
        rw [tailBytes, endpoint]
        simp [numberSpanOctets]
      simp [numberSpanChars, numberSpanOctets, endpoint, empty]
    | cons byte bytes =>
      have pointRead : source.val[mantissa.point.val]? = some 46#u8 := by
        unfold fractionDigits at fractionRead
        split at fractionRead
        · assumption
        · cases Option.some.inj fractionRead
      have out : mantissa.point.val < mantissa.end.val := by simp at ending; omega
      have live : fraction ≠ [] := by
        have pointInside : mantissa.point.val + 1 < mantissa.end.val := by simp at ending; omega
        have nextInside : mantissa.point.val + 1 < source.val.length := by
          change mantissa.end.val ≤ source.val.length at bounded
          omega
        rw [tailBytes, octets_span_head (List.getElem?_eq_getElem nextInside) pointInside]
        simp
      rw [chars_span_signed pointRead out, inner]
      simp [List.isEmpty_eq_false_iff.mpr live]

private theorem canonical_finish_span {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {number : lex.Number}
    (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (exponentScan : ExponentResult source mantissa.end (.Ok exp))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX)
    (finish : lex.finish_nonzero source integer mantissa exp sign = ok (.Ok number))
    (canonical : number.spelling = .Canonical) :
    number.sign = sign ∧ number.magnitude = .Nonzero ∧ number.end = exp.end ∧
    ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
      canonicalNumber ((if numberNegative sign then ['-'] else []) ++ numberSpanChars source integer.val number.end.val) =
        some (.nonzero (numberNegative sign) (decimalDigits digits)
          (number.exponent.val - (digits.length - 1 : Nat))) := by
  obtain ⟨digits, run, normalized, integerBound, lastBound, shiftLow, shiftHigh, _, _⟩ :=
    mantissaScan.normalized_significand nonzero
  obtain ⟨exponentLow, exponentHigh⟩ := exponentScan.arithmetic_bound
  have finished := finish_nonzero_spec (exp := exp) (sign := sign) run integerBound lastBound
    exponentLow exponentHigh
  rw [finish, WP.spec_ok] at finished
  let shift := numberAdjustment mantissa.point.val mantissa.first.val
  let adjusted := exp.value.val + shift
  change (if binary64RangeOctets digits adjusted then _ else _) at finished
  cases range : binary64RangeOctets digits adjusted with
  | false => simp only [range, Bool.false_eq_true, ↓reduceIte] at finished; contradiction
  | true =>
    simp only [range, ↓reduceIte] at finished
    obtain ⟨found, same, exponentEq, ending, first, last, point, actualSign, magnitude, spelling⟩ := finished
    cases core.result.Result.Ok.inj same
    rw [canonical] at spelling
    have exponentCanonical : exp.spelling = .Canonical := by
      cases state : exp.spelling
      · rfl
      · simp only [state] at spelling
        contradiction
    rw [exponentCanonical] at spelling
    change Spelling.Canonical = (if mantissa.first = integer ∧
      mantissa.point.val = integer.val + 1 ∧ mantissa.last.val + 1 = mantissa.end.val ∧
      exp.value.val = adjusted then .Canonical else .Alternate) at spelling
    by_cases places : mantissa.first = integer ∧ mantissa.point.val = integer.val + 1 ∧
        mantissa.last.val + 1 = mantissa.end.val ∧ exp.value.val = adjusted
    ·
      have ⟨firstPos, pointPos, lastPos, _⟩ := places
      obtain ⟨head, fraction, digitsEq, mantle⟩ := mantissaScan.canonical_text run firstPos pointPos lastPos
      have shiftZero : shift = 0 := by
        change numberAdjustment mantissa.point.val mantissa.first.val = 0
        rw [firstPos, pointPos]
        unfold numberAdjustment
        dsimp only
        split <;> omega
      have bounds : -324 ≤ adjusted ∧ adjusted ≤ 308 := by
        by_cases outside : adjusted < -324 ∨ 308 < adjusted
        · simp only [binary64RangeOctets, outside, ↓reduceIte] at range
          contradiction
        · omega
      have exactAdjusted := exponentScan.exact_adjustment shift shiftLow shiftHigh
      change adjusted = exactExponentValue source mantissa.end + shift ∨
        (308 < adjusted ∧ 308 < exactExponentValue source mantissa.end + shift) ∨
        (adjusted < -324 ∧ exactExponentValue source mantissa.end + shift < -324) at exactAdjusted
      have exactEq : adjusted = exactExponentValue source mantissa.end := by omega
      have exponent := exponentScan.canonical_text exponentCanonical
      rw [← exactEq] at exponent
      have belongs : ∀ byte ∈ head :: fraction, 48 ≤ byte.val ∧ byte.val ≤ 57 := by
        rw [← digitsEq]
        exact normalized.decimal
      have leading : head ≠ 48#u8 := by
        obtain ⟨byte, read, positive⟩ := normalized.first
        rw [digitsEq] at read
        have eq := Option.some.inj read
        intro zero
        rw [← eq, zero] at positive
        contradiction
      have mapDecimal : ∀ c ∈ fraction.map (fun byte => Char.ofNat byte.val), '0' ≤ c ∧ c ≤ '9' := by
        intro c member
        obtain ⟨byte, found, rfl⟩ := List.mem_map.mp member
        exact byte_char_decimal (belongs _ (List.mem_cons_of_mem _ found))
      have lastNonzero : (fraction.map (fun byte => Char.ofNat byte.val)).getLast? ≠ some '0' := by
        intro zero
        rw [List.getLast?_map] at zero
        cases ending : fraction.getLast? with
        | none => simp [ending] at zero
        | some byte =>
          have lastDigit : digits.getLast? = some byte := by
            simp [digitsEq, List.getLast?_cons, ending]
          have positive := normalized.last _ lastDigit
          have same : Char.ofNat byte.val = '0' := by simpa only [ending, Option.map_some, Option.some.injEq] using zero
          have equality := congrArg Char.toNat same
          rw [byte_char_value, show '0'.toNat = 48 from rfl] at equality
          omega
      have coefficient : (Char.ofNat head.val :: fraction.map (fun byte => Char.ofNat byte.val)).foldl
          (fun n c => 10 * n + (c.toNat - 48)) 0 = decimalDigits digits := by
        rw [digitsEq]
        exact octet_decimal_fold (head :: fraction) 0
      have count : (fraction.map (fun byte => Char.ofNat byte.val)).length = digits.length - 1 := by
        simp [digitsEq]
      have interoperability := binary64RangeOctets_interoperable normalized (numberNegative sign) adjusted
      rw [range] at interoperability
      have decoded := canonicalNumber_scientific (numberNegative sign) (Char.ofNat head.val)
        (fraction.map (fun byte => Char.ofNat byte.val)) (numberSpanChars source mantissa.end.val exp.end.val)
        adjusted (byte_char_decimal (belongs _ (by simp))) (byte_char_nonzero leading)
        mapDecimal lastNonzero exponent bounds.1 bounds.2 (by
          rw [coefficient, count]
          exact interoperability.symm)
      refine ⟨actualSign, magnitude, ending, digits, by simpa only [point, last, first] using run, ?_⟩
      have mantleBound : integer.val ≤ mantissa.end.val := by have := mantissaScan.progress; omega
      have exponentBound := (exponentScan.end_bound mantissaScan.progress.2.2).1
      rw [ending, span_concat source _ mantissa.end.val _ mantleBound exponentBound, mantle, exponentEq]
      simpa only [List.cons_append, List.isEmpty_map, coefficient, count] using decoded
    · rw [ite_eq_right places] at spelling
      contradiction

private theorem zero_octet_of_mantissa {source : Slice U8} {integer : Usize}
    {mantissa : lex.Mantissa} (scanned : MantissaScanResult source integer (.Ok mantissa))
    (zero : mantissa.first = core.num.Usize.MAX) (one : mantissa.end.val = integer.val + 1) :
    source.val[integer.val]? = some 48#u8 := by
  obtain ⟨fraction, nonempty, _, point, ending, bounded, offset, _⟩ := scanned
  have live : 0 < (integerDigits source integer.val).length := List.length_pos_iff.mpr nonempty
  have empty : fraction = [] := by
    cases fraction with
    | nil => rfl
    | cons => simp at ending; omega
  have count : (integerDigits source integer.val).length = 1 := by
    simp only [empty, List.isEmpty_nil, ↓reduceIte, Nat.add_zero] at ending
    omega
  cases whole : integerDigits source integer.val with
  | nil => simp [whole] at count
  | cons digit rest =>
    have emptyRest : rest = [] := by
      rw [whole, List.length_cons] at count
      exact List.length_eq_zero_iff.mp (by omega)
    subst rest
    have fromSource := integer_run_read source integer.val 0 (by omega)
    rw [Nat.add_zero, whole] at fromSource
    have digitZero : digit = 48#u8 := by
      by_contra nonzero
      simp [whole, empty, nonzeroPositions, nonzero] at offset
      rw [zero] at offset
      have limit : (core.num.Usize.MAX : Usize).val = Usize.max := by simp [core.num.Usize.MAX]
      rw [limit] at offset
      have sourceBound := source.length_ineq
      change source.length ≤ Usize.max at sourceBound
      omega
    simpa only [digitZero, List.getElem?_cons_zero] using fromSource

/-- A translated canonical number scan agrees with the independent number
grammar on its exact consumed span and preserves the normalized decimal. -/
theorem scan_canonical_number_span {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) (canonical : number.spelling = .Canonical) :
    match number.magnitude with
    | .Zero => canonicalNumber (numberSpanChars source start.val number.end.val) = some .zero
    | .Nonzero => ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
        canonicalNumber (numberSpanChars source start.val number.end.val) =
          some (.nonzero (numberNegative number.sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat))) := by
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
        rename_i expected actual read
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
        · rename_i zero
          obtain ⟨next, nextRead, accepted⟩ := (bind_returns _ _ _).mp accepted
          have nextEq := UScalar.add_equiv start 1#usize
          rw [nextRead] at nextEq
          have nextVal : next.val = start.val + 1 := nextEq.2.1
          split at accepted
          · rename_i immediately
            cases core.result.Result.Ok.inj (ok_injective accepted)
            have expEnd : exp.end.val = start.val + 1 := by rw [immediately, nextVal]
            have intStart : integer.val = start.val := by omega
            have shortest : mantissa.end.val = integer.val + 1 := by omega
            have octet := zero_octet_of_mantissa mantissaScan zero shortest
            rw [intStart] at octet
            change canonicalNumber (numberSpanChars source start.val exp.end.val) = some .zero
            rw [chars_span_signed octet (by omega), expEnd]
            have single : Char.ofNat (48#u8).val = '0' := rfl
            rw [single]
            simp only [numberSpanChars, numberSpanOctets, Nat.sub_self, List.take_zero, List.map_nil]
            exact canonicalNumber_zero
          · cases core.result.Result.Ok.inj (ok_injective accepted)
            contradiction
        · rename_i nonzero
          obtain ⟨actualSign, magnitude, numberEnd, digits, run, parsed⟩ :=
            canonical_finish_span mantissaScan exponentScan nonzero accepted canonical
          have afterStart : start.val < number.end.val := by rw [numberEnd]; omega
          have whole : numberSpanChars source start.val number.end.val =
              (if numberNegative sign then ['-'] else []) ++ numberSpanChars source integer.val number.end.val := by
            cases state : numberNegative sign with
            | false =>
              simp only [Bool.false_eq_true, ite_false, List.nil_append]
              have intStart : integer.val = start.val := by simp [state] at integerEq; exact integerEq
              rw [intStart]
            | true =>
              simp only [↓reduceIte, List.singleton_append]
              have signed := chars_span_signed (negativeRead state) afterStart
              have intAfter : integer.val = start.val + 1 := by simp [state] at integerEq; exact integerEq
              have minus : Char.ofNat (45#u8).val = '-' := rfl
              rw [minus, ← intAfter] at signed
              exact signed
          rw [magnitude]
          exact ⟨digits, run, by simpa only [whole, actualSign] using parsed⟩
  · rw [lexerByteOutOfBounds source start (Nat.le_of_not_gt inside)] at accepted
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

end JsonProtoSpec
