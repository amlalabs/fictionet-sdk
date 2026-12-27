module

public import JsonProofs.Lemmas.NumberMantissaReadiness
public import JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.NumberMantissaReadiness
import all JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.NumberNormalization
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.CanonicalDecimal
import all JsonProofs.Lemmas.EncoderUtf8

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Byte spelling of the ASCII characters in a canonical number lexeme. -/
def charOctets (text : List Char) : List U8 :=
  text.map (fun c => Runtime.octet c.toNat)

private theorem written_exponent_digits (digit : Char) (digits : List Char)
    (nonzero : digit ≠ '0') (firstBounds : '0' ≤ digit ∧ digit ≤ '9')
    (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
    (charOctets (digit :: digits)).head? ≠ some 48#u8 ∧
    (∀ byte ∈ charOctets (digit :: digits), decimalOctet byte = true) ∧
    (charOctets (digit :: digits)).foldl exactExponent 0 =
      ((digit :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat) := by
  have bounds : ∀ c ∈ digit :: digits, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    intro c member
    have isDigit : '0' ≤ c ∧ c ≤ '9' := by
      rcases List.mem_cons.mp member with rfl | member
      · exact firstBounds
      · exact decimal c member
    change '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat at isDigit
    exact isDigit
  have values : ∀ c ∈ digit :: digits, (Runtime.octet c.toNat).val = c.toNat := by
    intro c member
    exact Runtime.octet_value ((bounds c member).2.trans_lt (by decide))
  have digitBytes : ∀ byte ∈ charOctets (digit :: digits), 48 ≤ byte.val ∧ byte.val ≤ 57 := by
    intro byte member
    obtain ⟨c, contained, rfl⟩ := List.mem_map.mp member
    rw [values c contained]
    exact bounds c contained
  refine ⟨?_, fun byte member => by simpa [decimalOctet] using digitBytes byte member, ?_⟩
  · intro zero
    apply nonzero
    have zeroByte : Runtime.octet digit.toNat = 48#u8 := Option.some.inj zero
    apply Char.toNat_inj.mp
    rw [← values digit (by simp), zeroByte]
    rfl
  · have folded := exact_exponent_fold (charOctets (digit :: digits)) 0
      (fun byte contained => (digitBytes byte contained).1)
    rw [show ((0 : Nat) : Int) = 0 from rfl] at folded
    rw [folded]
    congr 1
    unfold charOctets
    rw [List.foldl_map]
    have foldChars (chars : List Char) (initial : Nat)
        (bounded : ∀ c ∈ chars, (Runtime.octet c.toNat).val = c.toNat) :
        chars.foldl (fun n c => 10 * n + ((Runtime.octet c.toNat).val - 48)) initial =
          chars.foldl (fun n c => 10 * n + (c.toNat - 48)) initial := by
      induction chars generalizing initial with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.foldl_cons, bounded c (by simp)]
        exact ih _ (fun c member => bounded c (List.mem_cons_of_mem _ member))
    exact foldChars (digit :: digits) 0 values

private theorem scientific_exponent_ready (source : Slice U8) (start : Usize)
    (wellFormed : CanonicalExponentText text adjusted) (tail : List U8)
    (within : start.val ≤ source.length)
    (wire : source.val.drop start.val = charOctets text ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noLower : tail.head? ≠ some 101#u8) (noUpper : tail.head? ≠ some 69#u8)
    (lower : -324 ≤ adjusted) (upper : adjusted ≤ 308) :
    WP.spec (lex.scan_exponent source start) (fun result =>
      ∃ exponent, result = .Ok exponent ∧ WrittenExponentReady start text.length adjusted exponent) := by
  cases wellFormed with
  | omitted =>
    have head : source.val[start.val]? = tail.head? := by
      rw [← List.head?_drop, wire]
      rfl
    rw [scan_omitted_exponent_ready source start within (by rwa [head]) (by rwa [head]), WP.spec_ok]
    exact ⟨_, rfl, { end_eq := by simp, value_eq := rfl, canonical := rfl }⟩
  | @positive digit digits nonzero firstBounds decimal =>
    obtain ⟨leading, octets, exactValue⟩ := written_exponent_digits digit digits nonzero firstBounds decimal
    have ready := scan_written_exponent_ready source start false (charOctets (digit :: digits)) tail
      within wire (by simp [charOctets]) leading octets stopped _ (by simpa using exactValue.symm) lower upper
    apply WP.spec_mono ready
    rintro result ⟨exp, read, we⟩
    have ending := we.end_eq
    simp [charOctets] at ending
    exact ⟨exp, read, { end_eq := by simp; omega, value_eq := we.value_eq, canonical := we.canonical }⟩
  | @negative digit digits nonzero firstBounds decimal =>
    obtain ⟨leading, octets, exactValue⟩ := written_exponent_digits digit digits nonzero firstBounds decimal
    have ready := scan_written_exponent_ready source start true (charOctets (digit :: digits)) tail
      within wire (by simp [charOctets]) leading octets stopped _ (by simp [exactValue]) lower upper
    apply WP.spec_mono ready
    rintro result ⟨exp, read, we⟩
    have ending := we.end_eq
    simp [charOctets] at ending
    exact ⟨exp, read, { end_eq := by simp; omega, value_eq := we.value_eq, canonical := we.canonical }⟩

private theorem canonical_mantissa_run (scanned : MantissaScanResult source integer (.Ok mantissa))
    (first : U8) (fraction tail : List U8)
    (wire : source.val.drop integer.val =
      first :: ((if fraction.isEmpty then [] else 46#u8 :: fraction) ++ tail))
    (firstPosition : mantissa.first = integer) (pointPosition : mantissa.point.val = integer.val + 1)
    (lastPosition : mantissa.last.val + 1 = mantissa.end.val)
    (endPosition : mantissa.end.val = integer.val + 1 + (if fraction.isEmpty then 0 else fraction.length + 1)) :
    SignificandDigits source mantissa.point mantissa.last mantissa.first (first :: fraction) := by
  have inside : integer.val < source.length := by have := scanned.progress; omega
  have present : mantissa.first ≠ core.num.Usize.MAX := by
    rw [firstPosition]
    have bound := source.length_ineq
    intro same
    rw [same] at inside
    simp only [core.num.Usize.MAX] at inside
    scalar_tac
  obtain ⟨digits, run⟩ := scanned.significant_digits present
  obtain ⟨actualFirst, actualFraction, rfl, text⟩ := scanned.canonical_text run firstPosition pointPosition lastPosition
  have sourceText : numberSpanChars source integer.val mantissa.end.val =
      Char.ofNat first.val :: (if fraction.isEmpty then [] else '.' :: fraction.map (fun byte => Char.ofNat byte.val)) := by
    rw [numberSpanChars, numberSpanOctets, endPosition, wire]
    simp only [show ∀ n x, n + 1 + x - n = 1 + x by omega, Nat.add_comm 1, List.take_succ_cons,
      List.map_cons]
    cases fraction with
    | nil => rfl
    | cons byte bytes =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [show (46#u8 :: byte :: bytes ++ tail) = (46#u8 :: byte :: bytes) ++ tail from rfl]
      rw [List.take_left' (by simp)]
      rfl
  obtain ⟨head, rest⟩ := List.cons.inj (text.symm.trans sourceText)
  have sameByte : actualFirst = first := UScalar.eq_of_val_eq (by
    simpa only [byte_char_value] using congrArg Char.toNat head)
  have sameFraction : actualFraction = fraction := by
    cases actualFraction <;> cases fraction
    all_goals simp at rest
    · rfl
    · have mapInj : Function.Injective (fun byte : U8 => Char.ofNat byte.val) := fun _ _ same =>
        UScalar.eq_of_val_eq (by simpa only [byte_char_value] using congrArg Char.toNat same)
      obtain ⟨firstEq, tailEq⟩ := rest
      rw [mapInj firstEq, List.map_injective_iff.mpr mapInj tailEq]
  rwa [sameByte, sameFraction] at run

private structure SignSourceOk (source : Slice U8) (start : Usize) (negative : Bool)
    (digit : U8) (rest : List U8) (byte : U8) (integer : Usize) : Prop where
  leading : lex.byte source start = ok (.Ok byte)
  has_sign : byte = 45#u8 ↔ negative = true
  advance : start + core.convert.num.FromUsizeBool.from negative = ok integer
  integer_val : integer.val = start.val + (if negative then 1 else 0)
  unsigned : source.val.drop integer.val = digit :: rest

private theorem scan_sign_source (source : Slice U8) (start : Usize) (negative : Bool)
    (digit : U8) (rest : List U8) (digitBounds : 48 ≤ digit.val ∧ digit.val ≤ 57)
    (wire : source.val.drop start.val = (if negative then [45#u8] else []) ++ digit :: rest) :
    ∃ byte integer, SignSourceOk source start negative digit rest byte integer := by
  have stop : digit ≠ 45#u8 := by
    intro same
    rw [same] at digitBounds
    have impossible : ¬ 48 ≤ (45#u8).val := by decide
    exact impossible digitBounds.1
  cases negative
  · obtain ⟨inside, first⟩ := List.getElem?_eq_some_iff.mp (source_drop_head wire)
    have add := Usize.add_spec (x := start) (y := 0#usize) (by scalar_tac)
    obtain ⟨integer, advance, exactVal⟩ := Runtime.ok_value add
    have same : integer = start := UScalar.eq_of_val_eq (by simpa using exactVal)
    subst integer
    exact ⟨digit, start, {
      leading := by rw [lexerByteInBounds source start inside, first]
      has_sign := by simp [stop]
      advance := advance
      integer_val := by simp
      unsigned := wire
    }⟩
  · have signed : source.val.drop start.val = 45#u8 :: digit :: rest := wire
    obtain ⟨inside, first⟩ := List.getElem?_eq_some_iff.mp (source_drop_head signed)
    have bound := source.length_ineq
    obtain ⟨integer, advance, exactVal⟩ :=
      Runtime.ok_value (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    exact ⟨45#u8, integer, {
      leading := by rw [lexerByteInBounds source start inside, first]
      has_sign := by simp
      advance := advance
      integer_val := exactVal
      unsigned := by
        simpa only [exactVal, show (1#usize).val = 1 from rfl, ← List.drop_drop, List.drop_succ_cons,
          List.drop_zero] using congrArg (List.drop 1) signed
    }⟩

private theorem scan_number_signed (start integer : Usize) (byte : U8) (negative : Bool)
    (first : lex.byte source start = ok (.Ok byte)) (signRead : byte = 45#u8 ↔ negative = true)
    (advance : start + core.convert.num.FromUsizeBool.from negative = ok integer) :
    lex.scan_number source start = (do
      let result ← lex.scan_mantissa source integer
      match result with
      | .Err error => ok (.Err error)
      | .Ok mantissa =>
        let result ← lex.scan_exponent source mantissa.end
        match result with
        | .Err error => ok (.Err error)
        | .Ok exp =>
          if mantissa.first = core.num.Usize.MAX then
            let ending ← start + 1#usize
            ok (.Ok (lex.Number.mk exp.end integer integer mantissa.point 0#i16
              (if negative then .Negative else .Positive) .Zero
              (if exp.end = ending then .Canonical else .Alternate)))
          else lex.finish_nonzero source integer mantissa exp (if negative then .Negative else .Positive)) :=
  scan_number_at_byte source start integer byte negative first signRead advance

structure ScientificNumberReady (source : Slice U8) (start : Usize) (negative : Bool)
    (first : U8) (fraction : List U8) (text : List Char) (adjusted : Int)
    (number : lex.Number) : Prop where
  canonical : number.spelling = .Canonical
  nonzero : number.magnitude = .Nonzero
  sign_eq : numberNegative number.sign = negative
  exponent_eq : number.exponent.val = adjusted
  run : SignificandDigits source number.point number.last number.first (first :: fraction)
  end_eq : number.end.val = start.val + (if negative then 1 else 0) + 1 +
    (if fraction.isEmpty then 0 else fraction.length + 1) + text.length

/-- A normalized nonzero canonical lexeme followed by a number delimiter
is accepted by the translated scanner with the same coefficient, exponent,
sign and end position, within the independent binary64 magnitude envelope. -/
theorem scan_scientific_number_ready (source : Slice U8) (start : Usize)
    (negative : Bool) (first : U8) (fraction tail : List U8)
    (wellFormed : CanonicalExponentText text adjusted)
    (normalized : NormalizedOctets (first :: fraction))
    (range : (Decimal.nonzero negative (decimalDigits (first :: fraction))
      (adjusted - fraction.length)).interoperable = true)
    (wire : source.val.drop start.val = (if negative then [45#u8] else []) ++
      first :: ((if fraction.isEmpty then [] else 46#u8 :: fraction) ++ (charOctets text ++ tail)))
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8)
    (noLower : tail.head? ≠ some 101#u8) (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_number source start) (fun result =>
      ∃ number, result = .Ok number ∧
        ScientificNumberReady source start negative first fraction text adjusted number) := by
  have rangeOctets : binary64RangeOctets (first :: fraction) adjusted = true := by
    rw [binary64RangeOctets_interoperable normalized negative adjusted]
    simpa using range
  have bounds := rangeOctets_bounds rangeOctets
  have firstBounds := normalized.decimal first (by simp)
  obtain ⟨byte, integer, ss⟩ :=
    scan_sign_source source start negative first _ firstBounds wire
  have decimal (byte : U8) (member : byte ∈ fraction) : decimalOctet byte = true := by
    simpa [decimalOctet] using normalized.decimal byte (List.mem_cons_of_mem _ member)
  have firstNonzero : first ≠ 48#u8 := by
    obtain ⟨_, head, positive⟩ := normalized.first
    have equal := Option.some.inj head
    rw [← equal] at positive
    intro zero
    rw [zero] at positive
    contradiction
  have lastNonzero : fraction.getLast? ≠ some 48#u8 := by
    intro zero
    have last : (first :: fraction).getLast? = some 48#u8 := by simp [List.getLast?_cons, zero]
    exact (by decide : ¬ 48 < (48#u8).val) (normalized.last _ last)
  have exponentStops : ∀ byte, (charOctets text ++ tail).head? = some byte → decimalOctet byte = false := by
    intro byte head
    cases wellFormed
    · exact stopped byte head
    all_goals
      have marked : 101#u8 = byte := Option.some.inj head
      rw [← marked]
      decide
  have exponentNotPoint : (charOctets text ++ tail).head? ≠ some 46#u8 := by
    cases wellFormed
    · exact noPoint
    all_goals
      change some 101#u8 ≠ some 46#u8
      decide
  rw [scan_number_signed start integer byte negative ss.leading ss.has_sign ss.advance]
  apply WP.spec_bind (scan_canonical_mantissa_ready source integer first fraction (charOctets text ++ tail)
    ss.unsigned (by simpa [decimalOctet] using firstBounds) firstNonzero decimal lastNonzero exponentStops exponentNotPoint)
  rintro result ⟨mantissa, rfl, mr⟩
  simp only
  have endVal := mr.end_eq
  have mantissaLength : mantissa.end.val = integer.val +
      (first :: (if fraction.isEmpty then [] else 46#u8 :: fraction)).length := by
    cases fraction with
    | nil => simpa using endVal
    | cons byte bytes =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at endVal ⊢
      omega
  have sourceExponent : source.val.drop mantissa.end.val = charOctets text ++ tail := by
    rw [mantissaLength, ← List.drop_drop, ss.unsigned]
    exact List.drop_left
  have within := mr.scanned.progress.2.2
  apply WP.spec_bind (scientific_exponent_ready source mantissa.end wellFormed tail within sourceExponent
    stopped noLower noUpper bounds.1 bounds.2)
  rintro result ⟨exponent, rfl, er⟩
  have sourceBound := source.length_ineq
  change source.length ≤ Usize.max at sourceBound
  have progress := mr.scanned.progress.1
  have integerBound : integer.val < Usize.max := by omega
  have nonzero : mantissa.first ≠ core.num.Usize.MAX := by
    rw [mr.first_eq]
    intro same
    rw [same] at integerBound
    simp [core.num.Usize.MAX] at integerBound
  have run := canonical_mantissa_run mr.scanned first fraction _ ss.unsigned mr.first_eq mr.point_eq mr.last_eq mr.end_eq
  have adjustedValue : exponent.value.val + numberAdjustment mantissa.point.val mantissa.first.val = adjusted := by
    rw [er.value_eq, mr.first_eq, mr.point_eq, numberAdjustment]
    simp
  simp only [nonzero, ↓reduceIte]
  have finished := finish_nonzero_spec (sign := if negative then .Negative else .Positive)
    run integerBound (by have := mr.last_eq; omega)
    (by rw [er.value_eq]; norm_num; omega) (by rw [er.value_eq]; norm_num; omega)
  dsimp only at finished
  rw [adjustedValue, rangeOctets] at finished
  apply WP.spec_mono finished
  rintro result ⟨number, decoded, okNum⟩
  have selected : number.spelling = .Canonical := by
    have spelling := okNum.spellingEq
    rw [adjustedValue] at spelling
    simpa only [er.canonical, mr.first_eq, mr.point_eq, mr.last_eq, er.value_eq, true_and, ↓reduceIte] using spelling
  exact ⟨number, decoded, {
    canonical := selected
    nonzero := okNum.magnitudeEq
    sign_eq := by rw [okNum.signEq]; cases negative <;> rfl
    exponent_eq := okNum.exponentEq.trans adjustedValue
    run := by rwa [okNum.pointEq, okNum.lastEq, okNum.firstEq]
    end_eq := by rw [okNum.endEq, er.end_eq, mr.end_eq, ss.integer_val]
  }⟩

end JsonProtoSpec
