module

public import JsonProofs.Lemmas.GeneralNumberNormalization
public import JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

private def generalExponentSign (tail : List Char) : Bool × List Char :=
  match tail with
  | '+' :: rest => (false, rest)
  | _ => sign tail

private theorem general_exponent_sign (tail : List Char) :
    ∃ pre : List Char,
      tail = pre ++ (generalExponentSign tail).2 ∧ ExponentSignText pre (generalExponentSign tail).1 := by
  cases tail with
  | nil => exact ⟨[], rfl, .omitted⟩
  | cons head rest =>
    by_cases plus : head = '+'
    · subst head
      exact ⟨['+'], rfl, .plus⟩
    by_cases minus : head = '-'
    · subst head
      exact ⟨['-'], rfl, .minus⟩
    simpa [generalExponentSign, plus, sign, minus] using
      (show ∃ pre : List Char, head :: rest = pre ++ head :: rest ∧ ExponentSignText pre false from
        ⟨[], rfl, .omitted⟩)

private theorem general_exponent_read (marker : Char) (tail : List Char) :
    generalExponent (marker :: tail) =
      if (decide (marker ≠ 'e') && decide (marker ≠ 'E')) then none else
      let (negative, digits) := generalExponentSign tail
      if digits.isEmpty || !(digits.all decimalDigit) then none
      else some (if negative then -(digitsValue digits : Int) else (digitsValue digits : Int)) := by
  by_cases allowed : (decide (marker ≠ 'e') && decide (marker ≠ 'E')) = true
  · rw [ite_eq_left allowed]
    simp only [generalExponent, allowed]
    rfl
  · rw [ite_eq_right allowed]
    simp only [generalExponent, allowed, Bool.false_eq_true, ↓reduceIte]
    change (show Option Int from
      let signed := generalExponentSign tail
      let magnitude : Int := digitsValue signed.2
      let value := if signed.1 then -magnitude else magnitude
      if signed.2.isEmpty || !(signed.2.all decimalDigit) then
        do
          failure
          pure value
      else pure value) = _
    cases generalExponentSign tail
    dsimp only
    split <;> rfl

private theorem general_exponent_syntax (parsed : generalExponent text = some exp) :
    GeneralExponentText text exp := by
  cases text with
  | nil =>
    simp [generalExponent] at parsed
    subst exp
    exact .omitted
  | cons marker tail =>
    have allowed : marker = 'e' ∨ marker = 'E' := by
      by_contra other
      push Not at other
      simp [general_exponent_read, other.1, other.2] at parsed
    obtain ⟨pre, suffix, signSyntax⟩ := general_exponent_sign tail
    cases signed : generalExponentSign tail with
    | mk negative digits =>
      rw [general_exponent_read, signed] at parsed
      simp only [signed] at suffix signSyntax
      have markerCheck : (decide (marker ≠ 'e') && decide (marker ≠ 'E')) = false := by
        rcases allowed with rfl | rfl <;> decide
      simp only [markerCheck, Bool.false_eq_true, ↓reduceIte] at parsed
      split at parsed
      · contradiction
      · rename_i valid
        have good : digits.isEmpty = false ∧ digits.all decimalDigit = true := by
          cases a : digits.isEmpty <;> cases b : digits.all decimalDigit <;> simp_all
        rw [suffix, ← Option.some.inj parsed]
        exact .present allowed signSyntax (List.isEmpty_eq_false_iff.mp good.1) (fun c mem => by
          simpa [decimalDigit] using List.all_eq_true.mp good.2 c mem)

structure GeneralNumberSyntax (lexeme : List Char) where
  negative : Bool
  whole : List Char
  fractionText : List Char
  exponentText : List Char
  exactExponent : Int
  shape : lexeme = (if negative then ['-'] else []) ++ whole ++
    (if fractionText.isEmpty then [] else '.' :: fractionText) ++ exponentText
  whole_ne : whole ≠ []
  whole_decimal : ∀ char ∈ whole, '0' ≤ char ∧ char ≤ '9'
  no_leading : ¬ (whole.head? = some '0' ∧ 1 < whole.length)
  fraction_decimal : ∀ char ∈ fractionText, '0' ≤ char ∧ char ≤ '9'
  exponent_syntax : GeneralExponentText exponentText exactExponent

theorem general_number_syntax (parsed : generalNumber lexeme = some value) :
    Nonempty (GeneralNumberSyntax lexeme) := by
  have parts : numberParts lexeme ≠ none := by
    intro noParts
    simp [generalNumber, noParts] at parsed
  cases signed : sign lexeme with
  | mk negative unsigned =>
    let whole := unsigned.takeWhile decimalDigit
    let rest := unsigned.drop whole.length
    have accepted : (whole.isEmpty || (decide (whole.head? = some '0') && decide (whole.length > 1))) = false := by
      cases check : whole.isEmpty || (decide (whole.head? = some '0') && decide (whole.length > 1))
      · rfl
      · exfalso
        apply parts
        unfold numberParts
        rw [signed]
        dsimp only
        rw [ite_eq_left check]
        rfl
    have valid : ¬ (whole.isEmpty || (decide (whole.head? = some '0') && decide (whole.length > 1))) = true := by
      rw [accepted]
      decide
    have wholeLive : whole ≠ [] := by
      intro empty
      simp [empty] at accepted
    have noLeading : ¬ (whole.head? = some '0' ∧ 1 < whole.length) := by
      rintro ⟨zero, many⟩
      simp [zero, many] at accepted
    have decimal (digits : List Char) (char : Char) (mem : char ∈ digits.takeWhile decimalDigit) :
        '0' ≤ char ∧ char ≤ '9' := by
      simpa [decimalDigit] using List.mem_takeWhile_imp mem
    have readFraction : ∃ digits suffix, fraction rest = some (digits, suffix) := by
      cases found : fraction rest with
      | none =>
        exfalso
        apply parts
        unfold numberParts
        rw [signed]
        dsimp only
        rw [ite_eq_right valid, found]
        rfl
      | some pair => exact ⟨pair.1, pair.2, rfl⟩
    obtain ⟨digits, suffix, fracRead⟩ := readFraction
    have exponent : ∃ exp, generalExponent suffix = some exp := by
      cases found : generalExponent suffix with
      | none =>
        exfalso
        apply parts
        unfold numberParts
        rw [signed]
        dsimp only
        rw [ite_eq_right valid, fracRead]
        change (do let exponent ← generalExponent suffix; _) = none
        rw [found]
        rfl
      | some exponent => exact ⟨exponent, rfl⟩
    obtain ⟨exp, expRead⟩ := exponent
    obtain ⟨fractionWire, fractionDigits⟩ := fraction_source fracRead
    have splitUnsigned : whole ++ rest = unsigned := by
      have joined : whole ++ unsigned.dropWhile decimalDigit = unsigned := List.takeWhile_append_dropWhile
      have dropped := congrArg (List.drop whole.length) joined
      rw [List.drop_left] at dropped
      rw [show rest = unsigned.dropWhile decimalDigit from dropped.symm, joined]
    exact ⟨{
      negative := negative
      whole := whole
      fractionText := digits
      exponentText := suffix
      exactExponent := exp
      shape := by rw [sign_source signed, ← splitUnsigned, fractionWire]; simp [List.append_assoc]
      whole_ne := wholeLive
      whole_decimal := decimal unsigned
      no_leading := noLeading
      fraction_decimal := fractionDigits
      exponent_syntax := general_exponent_syntax expRead
    }⟩

private theorem octet_digit {char : Char} (bounds : '0' ≤ char ∧ char ≤ '9') :
    decimalOctet (Runtime.octet char.toNat) = true := by
  simpa [decimalOctet] using decimal_octet_bounds bounds

private theorem octets_digits (digits : List Char) (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
    ∀ byte ∈ charOctets digits, decimalOctet byte = true := by
  intro byte member
  obtain ⟨char, found, rfl⟩ := List.mem_map.mp member
  exact octet_digit (decimal char found)

private theorem drop_prefix {source : Slice U8} {start : Nat} {pre tail : List U8}
    (wire : source.val.drop start = pre ++ tail) :
    source.val.drop (start + pre.length) = tail := by
  rw [← List.drop_drop, wire, List.drop_left]

private theorem nondigit_head {tail : List U8} (stops : ∀ byte, tail.head? = some byte → decimalOctet byte = false) :
    tail.takeWhile decimalOctet = [] := by
  cases tail with
  | nil => rfl
  | cons byte rest => simp only [List.takeWhile_cons, stops byte rfl, Bool.false_eq_true, ↓reduceIte]

private theorem marked_suffix_stops (expText : List Char) (expSyntax : GeneralExponentText expText exp)
    (tail : List U8) (stops : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8) :
    (charOctets expText ++ tail).head? ≠ some 46#u8 ∧
      ∀ byte, (charOctets expText ++ tail).head? = some byte → decimalOctet byte = false := by
  cases expSyntax with
  | omitted => exact ⟨noPoint, stops⟩
  | present allowed _ _ _ =>
    rcases allowed with rfl | rfl
    all_goals
      refine ⟨by change some _ ≠ some _; decide, ?_⟩
      intro byte head
      cases head
      decide

private structure GeneralMantissaReady (source : Slice U8) (start : Usize)
    (whole fraction suffix : List U8) (mantissa : lex.Mantissa) : Prop where
  scanned : MantissaScanResult source start (.Ok mantissa)
  end_eq : mantissa.end.val = start.val + (whole ++ (if fraction.isEmpty then [] else 46#u8 :: fraction)).length
  drop_eq : source.val.drop mantissa.end.val = suffix

private theorem general_mantissa_ready (source : Slice U8) (start : Usize)
    (whole fraction suffix : List U8) (wholeLive : whole ≠ [])
    (wholeDecimal : ∀ byte ∈ whole, decimalOctet byte = true)
    (noLeading : ¬ (whole.head? = some 48#u8 ∧ 1 < whole.length))
    (fractionDecimal : ∀ byte ∈ fraction, decimalOctet byte = true)
    (suffixStops : ∀ byte, suffix.head? = some byte → decimalOctet byte = false)
    (noPoint : suffix.head? ≠ some 46#u8)
    (wire : source.val.drop start.val = whole ++
      (if fraction.isEmpty then [] else 46#u8 :: fraction) ++ suffix) :
    WP.spec (lex.scan_mantissa source start) (fun result =>
      ∃ mantissa, result = .Ok mantissa ∧ GeneralMantissaReady source start whole fraction suffix mantissa) := by
  let fractionWire := if fraction.isEmpty then [] else 46#u8 :: fraction
  have wholeDrop : source.val.drop start.val = whole ++ (fractionWire ++ suffix) := by
    simpa only [List.append_assoc] using wire
  have stops : (fractionWire ++ suffix).takeWhile decimalOctet = [] := by
    cases fraction with
    | nil => exact nondigit_head suffixStops
    | cons byte rest =>
      change (46#u8 :: (byte :: rest ++ suffix)).takeWhile decimalOctet = []
      rfl
  have intRun : exponentDigits source start.val = whole := by
    rw [exponentDigits, wholeDrop, List.takeWhile_append_of_pos wholeDecimal, stops, List.append_nil]
  have integer : integerDigits source start.val = whole := by
    by_cases zero : source.val[start.val]? = some 48#u8
    · have h : whole.head? = some 48#u8 := by
        rw [← List.head?_drop, wholeDrop, List.head?_append, List.head?_eq_some_head wholeLive] at zero
        rw [List.head?_eq_some_head wholeLive]
        exact zero
      cases whole with
      | nil => contradiction
      | cons first rest =>
        have firstZero : first = 48#u8 := Option.some.inj h
        have empty : rest = [] := by
          cases rest with
          | nil => rfl
          | cons byte rest => exact (noLeading ⟨h, by simp⟩).elim
        simp [integerDigits, zero, firstZero, empty]
    · simp [integerDigits, zero, intRun]
  let point := start.val + whole.length
  have afterWhole : source.val.drop point = fractionWire ++ suffix := drop_prefix wholeDrop
  have readFraction : fractionDigits source point = some fraction := by
    cases fraction with
    | nil =>
      have head : source.val[point]? = suffix.head? := by
        rw [← List.head?_drop, afterWhole]
        rfl
      simp [fractionDigits, head, noPoint]
    | cons byte rest =>
      have hasPoint : source.val[point]? = some 46#u8 := source_drop_head afterWhole
      change source.val.drop point = 46#u8 :: ((byte :: rest) ++ suffix) at afterWhole
      have afterPoint : source.val.drop (point + 1) = (byte :: rest) ++ suffix := by
        simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using congrArg (List.drop 1) afterWhole
      have readDigits : exponentDigits source (point + 1) = byte :: rest := by
        rw [exponentDigits, afterPoint, List.takeWhile_append_of_pos fractionDecimal,
          nondigit_head suffixStops, List.append_nil]
      simp [fractionDigits, hasPoint, readDigits]
  apply WP.spec_mono (scan_mantissa_spec source start)
  intro result read
  cases result with
  | Err error =>
    have invalid := read.2
    rw [integer, readFraction] at invalid
    simp only [reduceCtorEq, or_false] at invalid
    exact (wholeLive invalid).elim
  | Ok mantissa =>
    have fractionEq := read.fractionRead
    have ending := read.endEq
    rw [integer, readFraction] at fractionEq
    have fracSame : scannedFraction source start = fraction := (Option.some.inj fractionEq).symm
    rw [integer, fracSame] at ending
    have endEq : mantissa.end.val = start.val + (whole ++ fractionWire).length := by
      rw [List.length_append, ← Nat.add_assoc]
      cases fraction <;> simpa [fractionWire, Nat.add_comm] using ending
    exact ⟨mantissa, rfl, { scanned := read, end_eq := endEq, drop_eq := by rw [endEq]; exact drop_prefix wire }⟩

private inductive ExpSignBytes : List U8 → Prop where
  | omitted : ExpSignBytes []
  | plus : ExpSignBytes [43#u8]
  | minus : ExpSignBytes [45#u8]

private inductive GeneralExpOctets (expText : List Char) : Prop where
  | omitted (empty : charOctets expText = [])
  | present (marker : U8) (signBytes digits : List U8)
      (allowed : marker = 101#u8 ∨ marker = 69#u8)
      (signOk : ExpSignBytes signBytes)
      (live : digits ≠ [])
      (decimal : ∀ byte ∈ digits, decimalOctet byte = true)
      (textEq : charOctets expText = marker :: (signBytes ++ digits))

private theorem general_exponent_octets (syntaxRead : GeneralExponentText expText exp) :
    GeneralExpOctets expText := by
  cases syntaxRead with
  | omitted => exact .omitted rfl
  | @present marker chars negative digits allowed signSyntax live decimal =>
    refine .present (Runtime.octet marker.toNat) (charOctets chars) (charOctets digits)
      ?_ ?_ (fun empty => live (List.map_eq_nil_iff.mp empty)) (octets_digits _ decimal) (by simp [charOctets])
    · rcases allowed with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · cases signSyntax
      · exact .omitted
      · exact .plus
      · exact .minus

private theorem general_exponent_ready (source : Slice U8) (start : Usize)
    (expSyntax : GeneralExponentText expText exactExp) (tail : List U8)
    (within : start.val ≤ source.length) (wire : source.val.drop start.val = charOctets expText ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noLower : tail.head? ≠ some 101#u8) (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_exponent source start) (fun result =>
      ∃ exponent, result = .Ok exponent ∧ ExponentResult source start (.Ok exponent) ∧
        exponent.end.val = start.val + expText.length) := by
  have lengthOctets : (charOctets expText).length = expText.length := List.length_map _
  cases general_exponent_octets expSyntax with
  | omitted empty =>
    rw [empty] at wire lengthOctets
    have head : source.val[start.val]? = tail.head? := by
      rw [← List.head?_drop, wire]
      rfl
    have read := scan_omitted_exponent_ready source start within (by rwa [head]) (by rwa [head])
    have checked := scan_exponent_spec source start within
    rw [read, WP.spec_ok] at checked ⊢
    exact ⟨_, rfl, checked, by simp [← lengthOctets]⟩
  | present marker signBytes digits allowed signOk live decimal textEq =>
    rw [textEq] at wire lengthOctets
    have markerRead : source.val[start.val]? = some marker := source_drop_head wire
    let after := start.val + 1
    have afterMarker : source.val.drop after = signBytes ++ (digits ++ tail) := by
      simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero, List.cons_append, List.append_assoc] using
        congrArg (List.drop 1) wire
    have signLength : exponentDigitStart source after = after + signBytes.length := by
      unfold exponentDigitStart
      cases signOk with
      | omitted =>
        cases digits with
        | nil => contradiction
        | cons first rest =>
          have firstRead : source.val[after]? = some first := source_drop_head afterMarker
          have bounds := decimal first (List.mem_cons_self ..)
          have notPlus : first ≠ 43#u8 := by
            rintro rfl
            contradiction
          have notMinus : first ≠ 45#u8 := by
            rintro rfl
            contradiction
          simp [firstRead, notPlus, notMinus]
      | plus =>
        simp only [List.singleton_append] at afterMarker
        rw [source_drop_head afterMarker]
        rfl
      | minus =>
        simp only [List.singleton_append] at afterMarker
        rw [source_drop_head afterMarker]
        rfl
    have digitRun : exponentDigits source (exponentDigitStart source after) = digits := by
      rw [exponentDigits, signLength, drop_prefix afterMarker]
      exact take_decimal_run digits tail decimal stopped
    apply WP.spec_mono (scan_exponent_spec source start within)
    intro result checked
    have outcome := checked
    change ExponentResult source start result at outcome
    simp only [ExponentResult, markerRead, allowed, ↓reduceIte] at outcome
    change ExponentDigitsResult source after marker result at outcome
    cases result with
    | Err error => exact (live (digitRun ▸ outcome.2)).elim
    | Ok exponent =>
      have ending := outcome.endEq
      rw [digitRun, signLength] at ending
      exact ⟨exponent, rfl, checked, by simp only [List.length_cons, List.length_append] at lengthOctets; dsimp [after] at ending; omega⟩

private theorem significand_digits_unique {source : Slice U8} {point last cursor : Usize} {left right : List U8}
    (first : SignificandDigits source point last cursor left) (second : SignificandDigits source point last cursor right) :
    left = right := by
  induction first generalizing right with
  | exhausted gone =>
    cases second with
    | exhausted => rfl
    | digit inside => omega
  | @digit cursor slot following octet digits inside located read advance _ ih =>
    cases second with
    | exhausted gone => omega
    | @digit _ next after byte rest _ nextLocated readNext nextAdvance other =>
      have slotEq : slot = next := UScalar.eq_of_val_eq (located.trans nextLocated.symm)
      subst next
      have afterEq : following = after := UScalar.eq_of_val_eq (advance.trans nextAdvance.symm)
      subst after
      rw [read] at readNext
      rw [Option.some.inj readNext, ih other]

private theorem decimal_octets_roundtrip (lexeme : List Char) (ascii : ∀ c ∈ lexeme, c.toNat < 256) :
    (charOctets lexeme).map (fun byte => Char.ofNat byte.val) = lexeme := by
  rw [charOctets, List.map_map]
  induction lexeme with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [Runtime.octet_value (ascii c (by simp)), Char.ofNat_toNat, ih (fun d member => ascii d (List.mem_cons_of_mem _ member))]

private theorem general_number_char_properties {lexeme : List Char} (parsed : generalNumber lexeme = some value) :
    ∀ c ∈ lexeme, c.toNat < 128 ∧ numberChar c = true := by
  obtain ⟨syn⟩ := general_number_syntax parsed
  have digitChar {c : Char} (digit : '0' ≤ c ∧ c ≤ '9') :
      c.toNat < 128 ∧ numberChar c = true := by
    refine ⟨(decimal_ascii digit).trans_lt (by decide), ?_⟩
    simp [numberChar, decimalDigit, digit.1, digit.2]
  intro c member
  rw [syn.shape] at member
  simp only [List.mem_append] at member
  rcases member with ((inSign | inWhole) | inFraction) | inExponent
  · cases syn.negative <;> simp_all [numberChar]
  · exact digitChar (syn.whole_decimal c inWhole)
  · cases hFrac : syn.fractionText with
    | nil => rw [hFrac] at inFraction; contradiction
    | cons d ds =>
      rw [hFrac] at inFraction
      rcases List.mem_cons.mp inFraction with rfl | mem
      · decide
      · exact digitChar (syn.fraction_decimal c (by rw [hFrac]; exact mem))
  · have hexp := syn.exponent_syntax
    generalize syn.exponentText = expText at hexp inExponent
    generalize syn.exactExponent = expVal at hexp
    cases hexp with
    | omitted => contradiction
    | present allowed signSyntax _ decimal =>
      rcases List.mem_cons.mp inExponent with rfl | rest
      · rcases allowed with rfl | rfl <;> decide
      rcases List.mem_append.mp rest with sign | digit
      · cases signSyntax <;> simp_all [numberChar]
      · exact digitChar (decimal c digit)

/-- Every character in an accepted general number lexeme is ASCII. -/
theorem general_lexeme_ascii {lexeme : List Char} (read : generalNumber lexeme = some value) :
    ∀ c ∈ lexeme, c.toNat < 128 :=
  fun c member => (general_number_char_properties read c member).1

private theorem number_span_read {source : Slice U8} {start ending : Nat} {lexeme : List Char} {tail : List U8}
    (parsed : generalNumber lexeme = some value)
    (wire : source.val.drop start = charOctets lexeme ++ tail)
    (endEq : ending = start + lexeme.length) :
    numberSpanChars source start ending = lexeme := by
  rw [numberSpanChars, numberSpanOctets, endEq, Nat.add_sub_cancel_left, wire,
    ← show (charOctets lexeme).length = lexeme.length from List.length_map _, List.take_left]
  exact decimal_octets_roundtrip lexeme (fun c member => (general_lexeme_ascii parsed c member).trans (by decide))

private theorem general_finish_ready {source : Slice U8} {start integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} (negative : Bool) (lexeme : List Char) {value : Decimal}
    (parsed : generalNumber lexeme = some value) (startRoom : start.val < Usize.max)
    (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (expScan : ExponentResult source mantissa.end (.Ok exp))
    (signText : (if negative then ['-'] else []) ++ numberSpanChars source integer.val exp.end.val = lexeme) :
    WP.spec (if mantissa.first = core.num.Usize.MAX then do
      let ending ← start + 1#usize
      ok (core.result.Result.Ok (lex.Number.mk exp.end integer integer mantissa.point 0#i16
        (if negative then .Negative else .Positive) .Zero
        (if exp.end = ending then .Canonical else .Alternate)))
      else lex.finish_nonzero source integer mantissa exp (if negative then .Negative else .Positive))
      (fun result => ∃ number, result = .Ok number ∧ number.end = exp.end) := by
  by_cases zero : mantissa.first = core.num.Usize.MAX
  · rw [ite_eq_left zero]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    intro endPos _
    rw [WP.spec_ok]
    exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right zero]
    let sign := if negative then lex.Sign.Negative else .Positive
    have signEq : numberNegative sign = negative := by cases negative <;> rfl
    obtain ⟨ns⟩ := mantissaScan.normalized_significand zero
    have agrees := general_nonzero_lexeme sign mantissaScan expScan zero ns.run ns.normalized
    rw [signEq, signText, parsed] at agrees
    let adjusted := exactExponentValue source mantissa.end + numberAdjustment mantissa.point.val mantissa.first.val
    let exactDecimal := Decimal.nonzero negative (decimalDigits ns.digits) (adjusted - (ns.digits.length - 1 : Nat))
    have valid : exactDecimal.interoperable = true := by
      change some value = (if exactDecimal.interoperable then some exactDecimal else none) at agrees
      split at agrees
      · assumption
      · contradiction
    obtain ⟨actualDigits, actualWire, finish⟩ := finish_nonzero_interoperable (sign := sign) mantissaScan expScan zero
    rw [significand_digits_unique actualWire ns.run] at finish
    rw [signEq] at finish
    change WP.spec _ (fun result => if exactDecimal.interoperable then _ else _) at finish
    simp only [valid, ↓reduceIte] at finish
    apply WP.spec_mono finish
    rintro result ⟨number, success, okNum⟩
    exact ⟨number, success, okNum.endEq⟩

structure GeneralNumberReady (source : Slice U8) (start : Usize) (lexeme : List Char)
    (value : Decimal) (number : lex.Number) : Prop where
  end_eq : number.end.val = start.val + lexeme.length
  meaning :
    match number.magnitude with
    | .Zero => value = .zero
    | .Nonzero => ∃ digits,
        SignificandDigits source number.point number.last number.first digits ∧
        value = .nonzero (numberNegative number.sign) (decimalDigits digits)
          (number.exponent.val - (digits.length - 1 : Nat))

/-- Any complete lexeme accepted by the independent general number grammar
is consumed in full by the translated scanner at a number boundary. The
returned number has the same exact decimal value. -/
theorem scan_general_number_ready (source : Slice U8) (start : Usize) (lexeme : List Char)
    (tail : List U8) (read : generalNumber lexeme = some value)
    (wire : source.val.drop start.val = charOctets lexeme ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_number source start) (fun result =>
      ∃ number, result = .Ok number ∧ GeneralNumberReady source start lexeme value number) := by
  have ascii := general_lexeme_ascii read
  obtain ⟨syn⟩ := general_number_syntax read
  let fractionText := if syn.fractionText.isEmpty then [] else '.' :: syn.fractionText
  let unsignedText := syn.whole ++ fractionText ++ syn.exponentText
  let signedText := if syn.negative then ['-'] else []
  have shape' : lexeme = signedText ++ unsignedText := by
    simpa only [signedText, unsignedText, fractionText, List.append_assoc] using syn.shape
  have signOctets : charOctets signedText = if syn.negative then [45#u8] else [] := by
    cases hNeg : syn.negative <;> simp [signedText, hNeg, charOctets]; rfl
  have fractionOctets : charOctets fractionText =
      if (charOctets syn.fractionText).isEmpty then [] else 46#u8 :: charOctets syn.fractionText := by
    cases hFrac : syn.fractionText <;> simp [fractionText, hFrac, charOctets]; rfl
  have noLeadingOctets : ¬ ((charOctets syn.whole).head? = some 48#u8 ∧ 1 < (charOctets syn.whole).length) := by
    rintro ⟨head, length⟩
    apply syn.no_leading
    refine ⟨?_, by simpa [charOctets] using length⟩
    cases hWhole : syn.whole with
    | nil => exact (syn.whole_ne hWhole).elim
    | cons first rest =>
      rw [hWhole] at head
      have same : Runtime.octet first.toNat = 48#u8 := Option.some.inj head
      have here := digit_of_octet (syn.whole_decimal first (by rw [hWhole]; simp))
      rw [same] at here
      exact congrArg some here.symm
  cases hWhole : syn.whole with
  | nil => exact (syn.whole_ne hWhole).elim
  | cons first wholeRest =>
    let firstByte := Runtime.octet first.toNat
    have asBytes : charOctets unsignedText ++ tail =
        firstByte :: (charOctets wholeRest ++ (charOctets fractionText ++ (charOctets syn.exponentText ++ tail))) := by
      simp only [unsignedText, hWhole, charOctets, List.map_append, List.map_cons, List.cons_append, firstByte, List.append_assoc]
    have signedWire : source.val.drop start.val = (if syn.negative then [45#u8] else []) ++
        firstByte :: (charOctets wholeRest ++ (charOctets fractionText ++ (charOctets syn.exponentText ++ tail))) := by
      rw [wire]
      conv_lhs => rw [shape']
      rw [show charOctets (signedText ++ unsignedText) =
        charOctets signedText ++ charOctets unsignedText from List.map_append, List.append_assoc, signOctets, asBytes]
    obtain ⟨byte, integer, ss⟩ :=
      scan_sign_source source start syn.negative firstByte _
        (decimal_octet_bounds (syn.whole_decimal first (by rw [hWhole]; simp))) signedWire
    have unsignedFull : source.val.drop integer.val = charOctets unsignedText ++ tail := ss.unsigned.trans asBytes.symm
    have mantissaWire : source.val.drop integer.val = charOctets (first :: wholeRest) ++
        (if (charOctets syn.fractionText).isEmpty then [] else 46#u8 :: charOctets syn.fractionText) ++
          (charOctets syn.exponentText ++ tail) := by
      rw [unsignedFull]
      dsimp only [unsignedText]
      rw [hWhole, show charOctets ((first :: wholeRest) ++ fractionText ++ syn.exponentText) =
        charOctets (first :: wholeRest) ++ charOctets fractionText ++ charOctets syn.exponentText by simp [charOctets],
        List.append_assoc _ (charOctets syn.exponentText), fractionOctets]
    obtain ⟨expNotPoint, expStops⟩ := marked_suffix_stops syn.exponentText syn.exponent_syntax tail stopped noPoint
    have readiness : WP.spec (lex.scan_number source start) (fun result =>
        ∃ number, result = .Ok number ∧ number.end.val = start.val + lexeme.length) := by
      rw [scan_number_signed start integer byte syn.negative ss.leading ss.has_sign ss.advance]
      apply WP.spec_bind (general_mantissa_ready source integer _ _ _ (by simp [charOctets])
        (octets_digits _ (by rw [← hWhole]; exact syn.whole_decimal))
        (by rw [← hWhole]; exact noLeadingOctets)
        (octets_digits _ syn.fraction_decimal) expStops expNotPoint mantissaWire)
      rintro result ⟨mantissa, rfl, mr⟩
      simp only
      apply WP.spec_bind (general_exponent_ready source mantissa.end syn.exponent_syntax tail
        mr.scanned.progress.2.2 mr.drop_eq stopped noLower noUpper)
      rintro result ⟨exp, rfl, expScan, expEnd⟩
      simp only
      have unsignedLen : exp.end.val = integer.val + unsignedText.length := by
        rw [expEnd, mr.end_eq, ← fractionOctets]
        simp only [unsignedText, hWhole, List.length_append, charOctets, List.length_map]
        omega
      have fullLen : exp.end.val = start.val + lexeme.length := by
        rw [unsignedLen, ss.integer_val]
        conv_rhs => rw [shape']
        have signLength : signedText.length = if syn.negative then 1 else 0 := by
          cases hNeg : syn.negative <;> simp [signedText, hNeg]
        simp only [List.length_append, signLength, Nat.add_assoc]
      have chars : numberSpanChars source integer.val exp.end.val = unsignedText := by
        rw [numberSpanChars, numberSpanOctets, unsignedLen, Nat.add_sub_cancel_left,
          unsignedFull, ← show (charOctets unsignedText).length = unsignedText.length from List.length_map _, List.take_left]
        apply decimal_octets_roundtrip
        intro c mem
        refine (ascii c ?_).trans (by decide)
        rw [shape']
        exact List.mem_append_right _ mem
      have beforeLimit : start.val < Usize.max := by
        have progress := mr.scanned.progress
        have intVal := ss.integer_val
        have bound := source.length_ineq
        change source.length ≤ Usize.max at bound
        omega
      apply WP.spec_mono (general_finish_ready syn.negative lexeme read beforeLimit mr.scanned expScan
        (by rw [chars]; exact shape'.symm))
      rintro final ⟨number, found, ending⟩
      exact ⟨number, found, ending ▸ fullLen⟩
    cases returned : lex.scan_number source start with
    | div => simp [returned] at readiness
    | vis _ _ => simp [returned] at readiness
    | ret result =>
      rw [returned, WP.spec_ok] at readiness
      obtain ⟨number, found, ending⟩ := readiness
      cases found
      rw [WP.spec_ok]
      refine ⟨number, rfl, { end_eq := ending, meaning := ?_ }⟩
      have span := number_span_read read wire ending
      have sound := scan_general_number_span returned
      rw [span] at sound
      cases kind : number.magnitude with
      | Zero => rw [kind] at sound; exact Option.some.inj (read.symm.trans sound)
      | Nonzero =>
        rw [kind] at sound
        obtain ⟨digits, digitsRead, exactValue⟩ := sound
        exact ⟨digits, digitsRead, Option.some.inj (read.symm.trans exactValue)⟩

end JsonProtoSpec
