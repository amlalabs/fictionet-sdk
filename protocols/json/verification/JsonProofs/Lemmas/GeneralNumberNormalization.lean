module

public import JsonProofs.Lemmas.GeneralNumberSpan
import all JsonProofs.Lemmas.GeneralNumberSpan
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.NumberBridge
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

private def compactPosition (point offset : Nat) : Nat :=
  if point < offset then offset - 1 else offset

private theorem SignificandDigits.compact {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) (base : Nat)
    (first : base ≤ cursor.val) (pointBound : base ≤ point.val) (pointNotLast : point ≠ last)
    (whole : List U8)
    (reads : ∀ pos byte, base ≤ pos → pos ≤ last.val → pos ≠ point.val →
      source.val[pos]? = some byte → whole[compactPosition point.val pos - base]? = some byte) :
    digits = (whole.drop (compactPosition point.val cursor.val - base)).take
      (compactPosition point.val last.val + 1 - compactPosition point.val cursor.val) := by
  have lastDifferent : point.val ≠ last.val := fun eq => pointNotLast (UScalar.eq_of_val_eq eq)
  induction run with
  | @exhausted cursor past =>
    have empty : compactPosition point.val last.val + 1 - compactPosition point.val cursor.val = 0 := by
      unfold compactPosition
      split <;> split <;> omega
    rw [empty, List.take_zero]
  | @digit cursor slot following octet tail inside located read advance run ih =>
    have cursorLeSlot : cursor.val ≤ slot.val := by rw [located]; omega
    have slotNotPoint : slot.val ≠ point.val := by
      by_cases atPoint : cursor = point
      · simp [atPoint] at located
        omega
      · have different : cursor.val ≠ point.val := fun eq => atPoint (UScalar.eq_of_val_eq eq)
        simp [atPoint] at located
        omega
    have slotLeLast : slot.val ≤ last.val := by
      by_cases atPoint : cursor = point
      · simp [atPoint] at located inside
        omega
      · simp [atPoint] at located
        omega
    have slotCompact : compactPosition point.val slot.val = compactPosition point.val cursor.val := by
      by_cases atPoint : cursor = point
      · simp [atPoint] at located ⊢
        unfold compactPosition
        split <;> split <;> omega
      · simp [atPoint] at located
        rw [located]
    have nextCompact : compactPosition point.val following.val = compactPosition point.val slot.val + 1 := by
      unfold compactPosition
      split <;> split <;> omega
    have slotIndex := reads slot.val octet (by omega) slotLeLast slotNotPoint read
    obtain ⟨slotInside, slotValue⟩ := List.getElem?_eq_some_iff.mp slotIndex
    have compactBase : base ≤ compactPosition point.val slot.val := by
      unfold compactPosition
      split <;> omega
    have compactEnd : compactPosition point.val slot.val ≤ compactPosition point.val last.val := by
      unfold compactPosition
      split <;> split <;> omega
    rw [← slotCompact]
    have length : compactPosition point.val last.val + 1 - compactPosition point.val slot.val =
        (compactPosition point.val last.val + 1 - compactPosition point.val following.val) + 1 := by omega
    have advanceLogical : compactPosition point.val following.val - base =
        compactPosition point.val slot.val - base + 1 := by omega
    rw [length, List.drop_eq_getElem_cons slotInside, slotValue]
    simp only [List.take_succ_cons, List.cons.injEq, true_and]
    rw [ih (by omega), advanceLogical]

private theorem compact_wire_read {source : Slice U8} {integer point last : Nat} {fraction : List U8}
    (marked : point = integer + (integerDigits source integer).length)
    (ending : last = point + if fraction.isEmpty then 0 else fraction.length + 1)
    (fractionRead : fractionDigits source point = some fraction)
    {pos : Nat} {byte : U8} (first : integer ≤ pos) (beforeEnd : pos < last) (notPoint : pos ≠ point)
    (read : source.val[pos]? = some byte) :
    (integerDigits source integer ++ fraction)[compactPosition point pos - integer]? = some byte := by
  by_cases before : pos < point
  · have inWhole : pos - integer < (integerDigits source integer).length := by omega
    have same := integer_run_read source integer (pos - integer) inWhole
    rw [show integer + (pos - integer) = pos by omega, read] at same
    rw [compactPosition, ite_eq_right (by omega), List.getElem?_append_left inWhole]
    exact same.symm

  · have present : fraction ≠ [] := by
      intro empty
      simp [empty] at ending
      omega
    have within : pos - (point + 1) < fraction.length := by
      simp [List.isEmpty_eq_false_iff.mpr present] at ending
      omega
    have same : source.val[point + 1 + (pos - (point + 1))]? = fraction[pos - (point + 1)]? := by
      rw [fraction_run_source source point fraction fractionRead present] at within ⊢
      exact decimal_run_read source (point + 1) _ within
    rw [show point + 1 + (pos - (point + 1)) = pos by omega, read] at same
    have right : (integerDigits source integer).length ≤ pos - 1 - integer := by omega
    rw [compactPosition, ite_eq_left (by omega), List.getElem?_append_right right,
      show pos - 1 - integer - (integerDigits source integer).length = pos - (point + 1) by omega]
    exact same.symm

private theorem nonzero_positions_append (base : Nat) (whole fraction : List U8) :
    nonzeroPositions base (whole ++ fraction) =
      nonzeroPositions base whole ++ nonzeroPositions (base + whole.length) fraction := by
  induction whole generalizing base with
  | nil => simp [nonzeroPositions]
  | cons byte rest ih =>
    have next : base + 1 + rest.length = base + (byte :: rest).length := by simp; omega
    by_cases zero : byte = 48#u8 <;>
      simp [nonzeroPositions, zero, ih, next]

private theorem nonzero_positions_advance (base : Nat) (digits : List U8) :
    nonzeroPositions (base + 1) digits = (nonzeroPositions base digits).map (· + 1) := by
  induction digits generalizing base with
  | nil => simp [nonzeroPositions]
  | cons byte rest ih =>
    by_cases zero : byte = 48#u8 <;> simp [nonzeroPositions, zero, ih]

private theorem compact_nonzero_positions (base point : Nat) (whole fraction : List U8)
    (marked : point = base + whole.length) :
    (nonzeroPositions base whole ++ nonzeroPositions (point + 1) fraction).map
      (compactPosition point) = nonzeroPositions base (whole ++ fraction) := by
  rw [nonzero_positions_append, ← marked, List.map_append, nonzero_positions_advance point]
  congr 1
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro position member
    have before := (nonzeroPositions_mem member).2
    simp [compactPosition, show ¬ point < position by omega]
  · rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro position member
    have after := (nonzeroPositions_mem member).1
    simp [compactPosition, show point < position + 1 by omega]

private theorem trim_offsets (base : Nat) (whole : List U8)
    (live : nonzeroPositions base whole ≠ []) :
    let leading := whole.takeWhile (· == 48#u8)
    let significant := whole.dropWhile (· == 48#u8)
    let coefficient := (significant.reverse.dropWhile (· == 48#u8)).reverse
    let trailing := (significant.reverse.takeWhile (· == 48#u8)).reverse
    significant = coefficient ++ trailing ∧ coefficient ≠ [] ∧
    (nonzeroPositions base whole).head? = some (base + leading.length) ∧
    (nonzeroPositions base whole).getLast? = some (base + leading.length + coefficient.length - 1) := by
  dsimp only
  let leading := whole.takeWhile (· == 48#u8)
  let significant := whole.dropWhile (· == 48#u8)
  let coefficient := (significant.reverse.dropWhile (· == 48#u8)).reverse
  let trailing := (significant.reverse.takeWhile (· == 48#u8)).reverse
  have splitLeading : leading ++ significant = whole := List.takeWhile_append_dropWhile
  have splitTrailing : coefficient ++ trailing = significant := by
    have partition := congrArg List.reverse
      (List.takeWhile_append_dropWhile (p := (· == 48#u8)) (l := significant.reverse))
    simpa only [List.reverse_append, List.reverse_reverse] using partition
  have leadingZero : ∀ digit ∈ leading, digit = 48#u8 := by
    intro digit member
    have tested : (digit == 48#u8) = true := List.mem_takeWhile_imp (p := (· == 48#u8)) member
    exact beq_iff_eq.mp tested
  have trailingZero : ∀ digit ∈ trailing, digit = 48#u8 := by
    intro digit member
    have tested : (digit == 48#u8) = true :=
      List.mem_takeWhile_imp (p := (· == 48#u8)) (List.mem_reverse.mp member)
    exact beq_iff_eq.mp tested
  have middlePositions : nonzeroPositions base whole = nonzeroPositions (base + leading.length) coefficient := by
    conv_lhs => rw [← splitLeading, ← splitTrailing, nonzero_positions_append, nonzero_positions_append]
    rw [(nonzero_positions_empty_iff _ _).mpr leadingZero,
      (nonzero_positions_empty_iff _ _).mpr trailingZero, List.nil_append, List.append_nil]
  have coefficientLive : coefficient ≠ [] := by
    intro empty
    exact live (by simp [middlePositions, empty, nonzeroPositions])
  have headNonzero : coefficient.head? ≠ some 48#u8 := by
    intro zero
    have head : significant.head? = some 48#u8 := by
      rw [← splitTrailing, List.head?_append, zero]
      rfl
    have violates := List.head?_dropWhile_not (· == 48#u8) whole
    dsimp only [significant] at head
    simp [head] at violates
  have lastNonzero : coefficient.getLast? ≠ some 48#u8 := by
    have violates := List.head?_dropWhile_not (· == 48#u8) significant.reverse
    intro zero
    simp only [coefficient, List.getLast?_reverse] at zero
    simp [zero] at violates
  change significant = coefficient ++ trailing ∧ coefficient ≠ [] ∧
    (nonzeroPositions base whole).head? = some (base + leading.length) ∧
    (nonzeroPositions base whole).getLast? = some (base + leading.length + coefficient.length - 1)
  refine ⟨splitTrailing.symm, coefficientLive, ?_, ?_⟩
  · rw [middlePositions]
    cases shape : coefficient with
    | nil => exact (coefficientLive shape).elim
    | cons byte rest =>
      have other : byte ≠ 48#u8 := by simpa [shape] using headNonzero
      simp [nonzeroPositions, other]
  · rw [middlePositions]
    have lastDigit : coefficient.getLast coefficientLive ≠ 48#u8 := by
      simpa [List.getLast?_eq_some_getLast coefficientLive] using lastNonzero
    conv_lhs => rw [← List.dropLast_concat_getLast coefficientLive, nonzero_positions_append]
    simp [nonzeroPositions, lastDigit, Nat.add_sub_assoc (List.length_pos_iff.mpr coefficientLive)]

/-- The scanner's significant source interval consists of precisely the
integer and fractional digits left after dropping leading and trailing zeroes. -/
theorem mantissa_nonzero_digits {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {fraction digits : List U8} (run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (fractionRead : fractionDigits source mantissa.point.val = some fraction)
    (marked : mantissa.point.val = integer.val + (integerDigits source integer.val).length)
    (ending : mantissa.end.val = mantissa.point.val + if fraction.isEmpty then 0 else fraction.length + 1)
    (offsets : MantissaOffsets mantissa
      ((nonzeroPositions integer.val (integerDigits source integer.val) ++
        nonzeroPositions (mantissa.point.val + 1) fraction).head?.getD Usize.max)
      ((nonzeroPositions integer.val (integerDigits source integer.val) ++
        nonzeroPositions (mantissa.point.val + 1) fraction).getLast?.getD integer.val))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX) :
    let significant := ((integerDigits source integer.val) ++ fraction).dropWhile (· == 48#u8)
    significant ≠ [] ∧ digits = (significant.reverse.dropWhile (· == 48#u8)).reverse ∧
    numberAdjustment mantissa.point.val mantissa.first.val =
      -(fraction.length : Int) + (significant.length - digits.length : Nat) + (digits.length - 1 : Nat) := by
  let whole := integerDigits source integer.val
  let packed := whole ++ fraction
  let lead := packed.takeWhile (· == 48#u8)
  let significant := packed.dropWhile (· == 48#u8)
  let coeff := (significant.reverse.dropWhile (· == 48#u8)).reverse
  let trail := (significant.reverse.takeWhile (· == 48#u8)).reverse
  let positions := nonzeroPositions integer.val whole ++ nonzeroPositions (mantissa.point.val + 1) fraction
  change mantissa.point.val = integer.val + whole.length at marked
  have physicallyPresent : positions ≠ [] := by
    intro empty
    apply nonzero
    apply UScalar.eq_of_val_eq
    have first := offsets.1
    change mantissa.first.val = positions.head?.getD Usize.max at first
    simpa [empty, core.num.Usize.MAX] using first
  have firstWire : positions.head? = some mantissa.first.val := by
    have first := offsets.1
    change mantissa.first.val = positions.head?.getD Usize.max at first
    rw [List.head?_eq_some_head physicallyPresent] at first ⊢
    exact congrArg some first.symm
  have lastWire : positions.getLast? = some mantissa.last.val := by
    have last := offsets.2
    change mantissa.last.val = positions.getLast?.getD integer.val at last
    rw [List.getLast?_eq_some_getLast physicallyPresent] at last ⊢
    exact congrArg some last.symm
  have wireBounds : ∀ pos ∈ positions, integer.val ≤ pos ∧ pos < mantissa.end.val ∧ pos ≠ mantissa.point.val := by
    intro pos member
    rcases List.mem_append.mp member with before | after
    · have bounds := nonzeroPositions_mem before
      omega
    · have bounds := nonzeroPositions_mem after
      have present : fraction.isEmpty = false := by
        cases fraction with
        | nil => simp [nonzeroPositions] at after
        | cons => rfl
      simp only [present, Bool.false_eq_true, ↓reduceIte] at ending
      omega
  have firstWithin := wireBounds _ (List.mem_of_head? firstWire)
  have lastWithin := wireBounds _ (List.mem_of_getLast? lastWire)
  have lastNotPoint : mantissa.point ≠ mantissa.last := fun same =>
    lastWithin.2.2 (congrArg UScalar.val same).symm
  have compacted := compact_nonzero_positions integer.val mantissa.point.val whole fraction marked
  change positions.map (compactPosition mantissa.point.val) = nonzeroPositions integer.val packed at compacted
  have compactPresent : nonzeroPositions integer.val packed ≠ [] := by
    intro empty
    rw [← compacted] at empty
    exact physicallyPresent (List.map_eq_nil_iff.mp empty)
  obtain ⟨splitTrailing, coefficientLive, head, last⟩ := trim_offsets _ _ compactPresent
  change significant = coeff ++ trail at splitTrailing
  change coeff ≠ [] at coefficientLive
  have splitLeading : lead ++ significant = packed := List.takeWhile_append_dropWhile
  have headLogical : compactPosition mantissa.point.val mantissa.first.val = integer.val + lead.length := by
    rw [← compacted, List.head?_map, firstWire] at head
    exact Option.some.inj head
  have lastLogical : compactPosition mantissa.point.val mantissa.last.val = integer.val + lead.length + coeff.length - 1 := by
    rw [← compacted, List.getLast?_map, lastWire] at last
    exact Option.some.inj last
  have insideSpelled := run.compact integer.val firstWithin.1 (by omega) lastNotPoint packed
    (fun pos byte lo hi notPoint read => compact_wire_read marked ending fractionRead lo (by omega) notPoint read)
  have coefficientSize := List.length_pos_iff.mpr coefficientLive
  have digitsEq : digits = coeff := by
    change digits = (packed.drop (compactPosition mantissa.point.val mantissa.first.val - integer.val)).take _ at insideSpelled
    rw [headLogical, lastLogical, Nat.add_sub_cancel_left,
      show integer.val + lead.length + coeff.length - 1 + 1 - (integer.val + lead.length) = coeff.length by omega] at insideSpelled
    rw [insideSpelled, ← splitLeading, List.drop_left, splitTrailing, List.take_left]
  have shifted : numberAdjustment mantissa.point.val mantissa.first.val =
      (mantissa.point.val : Int) - compactPosition mantissa.point.val mantissa.first.val - 1 := by
    unfold numberAdjustment compactPosition
    dsimp only
    split <;> split <;> omega
  have packedSize : packed.length = lead.length + significant.length := by
    rw [← splitLeading, List.length_append]
  have concatSize : packed.length = whole.length + fraction.length := List.length_append
  have trailSize : significant.length = coeff.length + trail.length := by
    rw [splitTrailing, List.length_append]
  have present : significant ≠ [] := by
    rw [splitTrailing]
    simp [coefficientLive]
  change significant ≠ [] ∧ digits = coeff ∧
    numberAdjustment mantissa.point.val mantissa.first.val =
      -(fraction.length : Int) + (significant.length - digits.length : Nat) + (digits.length - 1 : Nat)
  refine ⟨present, digitsEq, ?_⟩
  rw [shifted, headLogical, digitsEq]
  omega

private theorem map_drop_ascii_zeroes (bytes : List U8) :
    (bytes.map (fun byte => Char.ofNat byte.val)).dropWhile (· == '0') =
      (bytes.dropWhile (· == 48#u8)).map (fun byte => Char.ofNat byte.val) := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    by_cases zero : byte = 48#u8
    · subst byte
      simp only [List.map_cons, List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, ih,
        show Char.ofNat (48#u8).val = '0' from rfl]
    · have asciiZero := byte_char_nonzero zero
      simp [asciiZero, zero]

/-- The independent general parser and the translated nonzero finish
use the same normalized decimal and range decision. -/
theorem general_nonzero_lexeme {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} (sign : lex.Sign) {digits : List U8}
    (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (exponentScan : ExponentResult source mantissa.end (.Ok exp))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX)
    (wire : SignificandDigits source mantissa.point mantissa.last mantissa.first digits)
    (normalized : NormalizedOctets digits) :
    let adjusted := exactExponentValue source mantissa.end + numberAdjustment mantissa.point.val mantissa.first.val
    let expected := Decimal.nonzero (numberNegative sign) (decimalDigits digits)
      (adjusted - (digits.length - 1 : Nat))
    generalNumber ((if numberNegative sign then ['-'] else []) ++ numberSpanChars source integer.val exp.end.val) =
      if expected.interoperable then some expected else none := by
  let shift := numberAdjustment mantissa.point.val mantissa.first.val
  let adjusted := exactExponentValue source mantissa.end + shift
  let expected := Decimal.nonzero (numberNegative sign) (decimalDigits digits) (adjusted - (digits.length - 1 : Nat))
  have progress := mantissaScan.progress
  obtain ⟨fraction, wholeNonempty, fractionRead, point, ending, within, offsets⟩ := mantissaScan
  rw [← point] at fractionRead ending offsets
  obtain ⟨significantLive, coefficientEq, shiftEq⟩ :=
    mantissa_nonzero_digits wire fractionRead point ending offsets nonzero
  let wholeChars := (integerDigits source integer.val).map (fun byte => Char.ofNat byte.val)
  let fractionChars := fraction.map (fun byte => Char.ofNat byte.val)
  let significantOctets := (integerDigits source integer.val ++ fraction).dropWhile (· == 48#u8)
  have significantChars : (wholeChars ++ fractionChars).dropWhile (· == '0') =
      significantOctets.map (fun byte => Char.ofNat byte.val) := by
    simp only [wholeChars, fractionChars, ← List.map_append, map_drop_ascii_zeroes, significantOctets]
  have coefficientChars : (((wholeChars ++ fractionChars).dropWhile (· == '0')).reverse.dropWhile (· == '0')).reverse =
      digits.map (fun byte => Char.ofNat byte.val) := by
    have coeff : digits = (significantOctets.reverse.dropWhile (· == 48#u8)).reverse := coefficientEq
    rw [significantChars, ← List.map_reverse, map_drop_ascii_zeroes, ← List.map_reverse, ← coeff]
  have nonemptySignificant : ((wholeChars ++ fractionChars).dropWhile (· == '0')).isEmpty = false := by
    rw [significantChars, List.isEmpty_map]
    exact List.isEmpty_eq_false_iff.mpr significantLive
  have integerCharsPresent : wholeChars ≠ [] := by
    intro empty
    exact wholeNonempty (List.map_eq_nil_iff.mp empty)
  have parsed := generalNumber_components (numberNegative sign) wholeChars fractionChars
    (numberSpanChars source mantissa.end.val exp.end.val) (exactExponentValue source mantissa.end)
    integerCharsPresent (map_decimal (integer_decimal source integer.val)) mapped_integer_leading
    (map_decimal (fraction_decimal fractionRead)) exponentScan.general_text
  have lexeme : numberSpanChars source integer.val exp.end.val =
      wholeChars ++ (if fractionChars.isEmpty then [] else '.' :: fractionChars) ++
        numberSpanChars source mantissa.end.val exp.end.val := by
    have endBound := (exponentScan.end_bound within).1
    rw [span_concat source _ mantissa.end.val _ (by omega) endBound,
      general_mantissa_span point fractionRead ending]
    simp only [wholeChars, fractionChars, List.isEmpty_map]
  rw [lexeme]
  have arithmetic : exactExponentValue source mantissa.end - (fraction.length : Int) +
      (significantOctets.length - digits.length : Nat) = adjusted - (digits.length - 1 : Nat) := by
    change shift = -(fraction.length : Int) + (significantOctets.length - digits.length : Nat) +
      (digits.length - 1 : Nat) at shiftEq
    unfold adjusted
    omega
  dsimp only at parsed
  rw [nonemptySignificant, coefficientChars, significantChars] at parsed
  simp only [Bool.false_eq_true, ↓reduceIte,
    List.length_map, octet_decimal_fold, fractionChars, arithmetic] at parsed
  rw [show adjusted - ((digits.length - 1 : Nat) : Int) + ((digits.length - 1 : Nat) : Int) = adjusted by omega] at parsed
  have range : (if adjusted < -324 ∨ 308 < adjusted then none
      else if expected.interoperable then some expected else none) =
      if expected.interoperable then some expected else none := by
    by_cases outside : adjusted < -324 ∨ 308 < adjusted
    · have agrees := binary64RangeOctets_interoperable normalized (numberNegative sign) adjusted
      have refused : expected.interoperable = false := by
        rw [← agrees]
        simp [binary64RangeOctets, outside]
      simp [outside, refused]
    · simp [outside]
  change _ = (if adjusted < -324 ∨ 308 < adjusted then none
    else if expected.interoperable then some expected else none) at parsed
  rw [range] at parsed
  simpa only [List.append_assoc, expected, adjusted, shift] using parsed

/-- The nonzero finish result has the independent general parser's exact
decimal meaning on the consumed mantissa and exponent after the sign. -/
theorem general_nonzero_components {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign} {number : lex.Number}
    (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (exponentScan : ExponentResult source mantissa.end (.Ok exp)) (nonzero : mantissa.first ≠ core.num.Usize.MAX)
    (accepted : lex.finish_nonzero source integer mantissa exp sign = ok (.Ok number)) :
    number.sign = sign ∧ number.magnitude = .Nonzero ∧ number.end = exp.end ∧
      ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
        generalNumber ((if numberNegative sign then ['-'] else []) ++ numberSpanChars source integer.val number.end.val) =
          some (.nonzero (numberNegative sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat))) := by
  obtain ⟨digits, wire, checked⟩ := finish_nonzero_interoperable (sign := sign) mantissaScan exponentScan nonzero
  rw [accepted, WP.spec_ok] at checked
  let shift := numberAdjustment mantissa.point.val mantissa.first.val
  let adjusted := exactExponentValue source mantissa.end + shift
  let expected := Decimal.nonzero (numberNegative sign) (decimalDigits digits) (adjusted - (digits.length - 1 : Nat))
  change (if expected.interoperable then _ else _) at checked
  by_cases interoperable : expected.interoperable = true
  · simp only [interoperable, ↓reduceIte] at checked
    obtain ⟨actual, resultEq, exponentEq, endEq, firstEq, lastEq, pointEq, signEq, magnitude, _, _, _, _, normalized⟩ := checked
    cases core.result.Result.Ok.inj resultEq
    refine ⟨signEq, magnitude, endEq, digits, by simpa only [pointEq, lastEq, firstEq] using wire, ?_⟩
    rw [endEq, exponentEq]
    have agreement := general_nonzero_lexeme sign mantissaScan exponentScan nonzero wire normalized
    change _ = (if expected.interoperable then some expected else none) at agreement
    simpa only [interoperable, ↓reduceIte] using agreement
  · simp only [interoperable, Bool.false_eq_true, ↓reduceIte] at checked
    contradiction

/-- A successful translated number scan agrees with the independent general
number grammar on its exact consumed span and preserves the normalized decimal. -/
theorem scan_general_number_span {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    match number.magnitude with
    | .Zero => generalNumber (numberSpanChars source start.val number.end.val) = some .zero
    | .Nonzero => ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
        generalNumber (numberSpanChars source start.val number.end.val) =
          some (.nonzero (numberNegative number.sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat))) := by
  cases magnitude : number.magnitude with
  | Zero => exact scan_general_zero_span accepted magnitude
  | Nonzero =>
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
          · obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
            split at accepted <;>
              cases core.result.Result.Ok.inj (ok_injective accepted) <;> contradiction
          · rename_i nonzero
            obtain ⟨actualSign, _, numberEnd, digits, run, parsed⟩ :=
              general_nonzero_components mantissaScan exponentScan nonzero accepted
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
            exact ⟨digits, run, by simpa only [whole, actualSign] using parsed⟩
    · rw [lexerByteOutOfBounds source start (Nat.le_of_not_gt inside)] at accepted
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted

end JsonProtoSpec
