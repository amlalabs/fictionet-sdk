module

public import FictionetProtoJson.Groups.lex_Sign
public import FictionetProtoJson.Groups.lex_Mantissa
public import FictionetProtoJson.Groups.lex_Exp
public import FictionetProtoJson.Groups.Error
public import FictionetProtoJson.Groups.lex_is_digit
public import FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS
public import FictionetProtoJson.Groups.lex_BINARY64_MAX_DIGITS
public import JsonProofs.Record.Common
public import JsonProofs.Record.Encode.Writer
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Convert the translated number sign to the decimal interface's sign. -/
def numberNegative : lex.Sign → Bool
  | .Positive => false
  | .Negative => true

def decimalOctet (byte : U8) : Bool := decide (48 ≤ byte.val ∧ byte.val ≤ 57)

/-- The consecutive decimal bytes at a source position. -/
def exponentDigits (source : Slice U8) (start : Nat) : List U8 :=
  (source.val.drop start).takeWhile decimalOctet

/-- Retain the first accumulator that reaches the magnitude cutoff. The
scanner still consumes the remaining digits after it reaches that cutoff. -/
def cappedExponent (cap value : Int) (byte : U8) : Int :=
  if value < cap then 10 * value + ((byte.val : Int) - 48) else value

/-- An unbounded decimal magnitude step. -/
def exactExponent (value : Int) (byte : U8) : Int := 10 * value + ((byte.val : Int) - 48)

/-- Both capped and exact exponent magnitudes crossed outside the binary64 envelope. -/
structure ExponentCutoffOutside (clipped original shift : Int) : Prop where
  posClipped : 308 < clipped + shift
  posOriginal : 308 < original + shift
  negClipped : -clipped + shift < -324
  negOriginal : -original + shift < -324

/-- Outcome of `lex.exponent_digits_loop` over the consecutive decimal run. -/
structure ExponentLoopOk (source : Slice U8) (start : Usize) (cap value : I128)
    (result : Usize × I128) : Prop where
  endEq : result.1.val = start.val + (exponentDigits source start.val).length
  within : result.1.val ≤ source.length
  valueEq : result.2.val = (exponentDigits source start.val).foldl (cappedExponent cap.val) value.val
  lower : 0 ≤ result.2.val
  upper : result.2.val ≤ 10 * cap.val + 9

private theorem exponent_fold_cutoff (digits : List U8) (cap clipped original : Int)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val) (nonnegative : 0 ≤ original)
    (agree : clipped = original ∨ (cap ≤ clipped ∧ cap ≤ original)) :
    digits.foldl (cappedExponent cap) clipped = digits.foldl exactExponent original ∨
      (cap ≤ digits.foldl (cappedExponent cap) clipped ∧ cap ≤ digits.foldl exactExponent original) := by
  induction digits generalizing clipped original with
  | nil => exact agree
  | cons digit tail ih =>
    have low : (48 : Int) ≤ digit.val := by exact_mod_cast decimal digit (by simp)
    have increases : original ≤ exactExponent original digit := by unfold exactExponent; omega
    simp only [List.foldl_cons]
    apply ih _ _ (fun byte member => decimal byte (List.mem_cons_of_mem _ member)) (by omega)
    rcases agree with same | ⟨clippedAbove, exactAbove⟩
    · subst clipped
      by_cases below : original < cap
      · exact Or.inl (by simp [cappedExponent, exactExponent, below])
      · have reached : cap ≤ original := by omega
        exact Or.inr ⟨by simpa [cappedExponent, below] using reached, by omega⟩
    · exact Or.inr ⟨by simpa [cappedExponent, not_lt_of_ge clippedAbove] using clippedAbove, by omega⟩

/-- Clipping a run of decimal digits preserves either its exact magnitude
or the fact that it and the exact decimal magnitude both crossed the cutoff.
For the runtime cutoff, neither sign can return to the accepted envelope
after a decimal-point adjustment no larger than the input. -/
theorem exponent_cutoff_agrees (digits : List U8) (sourceBytes : Nat) (shift : Int)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val)
    (shiftLow : -(sourceBytes : Int) ≤ shift) (shiftHigh : shift ≤ sourceBytes) :
    let cap := (sourceBytes : Int) + 400
    let clipped := digits.foldl (cappedExponent cap) 0
    let original := digits.foldl exactExponent 0
    (clipped + shift = original + shift ∧ -clipped + shift = -original + shift) ∨
      ExponentCutoffOutside clipped original shift := by
  dsimp only
  rcases exponent_fold_cutoff digits ((sourceBytes : Int) + 400) 0 0 decimal (by omega)
      (Or.inl rfl) with same | ⟨clipped, original⟩
  · exact Or.inl (by simp [same])
  · exact Or.inr
      { posClipped := by omega
        posOriginal := by omega
        negClipped := by omega
        negOriginal := by omega }

/-- Source offsets of the nonzero digits of a consecutive decimal run. -/
def nonzeroPositions (start : Nat) : List U8 → List Nat
  | [] => []
  | digit :: tail =>
    if digit = 48#u8 then nonzeroPositions (start + 1) tail
    else start :: nonzeroPositions (start + 1) tail

theorem nonzeroPositions_mem {start : Nat} {digits : List U8} {position : Nat}
    (member : position ∈ nonzeroPositions start digits) :
    start ≤ position ∧ position < start + digits.length := by
  induction digits generalizing start with
  | nil => simp [nonzeroPositions] at member
  | cons digit tail ih =>
    by_cases zero : digit = 48#u8
    · have inside := ih (start := start + 1) (by simpa [nonzeroPositions, zero] using member)
      simp only [List.length_cons]
      omega
    · simp only [nonzeroPositions, zero, ↓reduceIte, List.mem_cons] at member
      rcases member with rfl | later
      · simp
      · have inside := ih later
        simp only [List.length_cons]
        omega

/-- The mantissa stores the earliest and latest nonzero source offsets. The
machine maximum denotes the absence of a first nonzero digit. -/
def MantissaOffsets (state : lex.Mantissa) (first last : Nat) : Prop :=
  state.first.val = first ∧ state.last.val = last

/-- The integer part has no leading zero. A zero first byte forms the entire
integer part, leaving any later digit for the enclosing grammar to refuse. -/
def integerDigits (source : Slice U8) (start : Nat) : List U8 :=
  if source.val[start]? = some 48#u8 then [48#u8] else exponentDigits source start

theorem decimal_run_head (source : Slice U8) (start : Nat) (digit : U8)
    (read : source.val[start]? = some digit) :
    exponentDigits source start =
      if decimalOctet digit then digit :: exponentDigits source (start + 1) else [] := by
  have inside : start < source.length := List.getElem?_eq_some_iff.mp read |>.1
  have suffix : source.val.drop start = digit :: source.val.drop (start + 1) := by
    rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp read).2]
  simp only [exponentDigits, suffix, List.takeWhile_cons]

/-- The optional fraction starts at the decimal point and consumes at least
one decimal digit. A missing fraction leaves the point at the integer end. -/
def fractionDigits (source : Slice U8) (point : Nat) : Option (List U8) :=
  if source.val[point]? = some 46#u8 then
    match exponentDigits source (point + 1) with
    | [] => none
    | digits => some digits
  else some []

/-- The scanned fraction digits, defaulting to `[]` when no valid fraction exists. -/
def scannedFraction (source : Slice U8) (start : Usize) : List U8 :=
  (fractionDigits source (start.val + (integerDigits source start.val).length)).getD []

/-- Outcome of a successful translated mantissa scan. -/
structure MantissaScanOk (source : Slice U8) (start : Usize) (state : lex.Mantissa) : Prop where
  integerNonempty : integerDigits source start.val ≠ []
  fractionRead : fractionDigits source (start.val + (integerDigits source start.val).length) =
    some (scannedFraction source start)
  pointEq : state.point.val = start.val + (integerDigits source start.val).length
  endEq : state.end.val = start.val + (integerDigits source start.val).length +
    (if (scannedFraction source start).isEmpty then 0 else (scannedFraction source start).length + 1)
  within : state.end.val ≤ source.length
  offsets :
    let positions := nonzeroPositions start.val (integerDigits source start.val) ++
      nonzeroPositions (start.val + (integerDigits source start.val).length + 1) (scannedFraction source start)
    MantissaOffsets state (positions.head?.getD Usize.max) (positions.getLast?.getD start.val)

abbrev MantissaScanOk.fraction {source : Slice U8} {start : Usize} {state : lex.Mantissa}
    (_ : MantissaScanOk source start state) : List U8 :=
  scannedFraction source start

def MantissaScanResult (source : Slice U8) (start : Usize) :
    core.result.Result lex.Mantissa fictionet_proto_json.Error → Prop :=
  let integer := integerDigits source start.val
  let point := start.val + integer.length
  let fraction := fractionDigits source point
  fun result =>
    match result with
    | .Err error => error = .Syntax ∧ (integer = [] ∨ fraction = none)
    | .Ok state => MantissaScanOk source start state

abbrev MantissaScanResult.fraction {source : Slice U8} {start : Usize} {state : lex.Mantissa}
    (_ : MantissaScanResult source start (.Ok state)) : List U8 :=
  scannedFraction source start

/-- A successful mantissa consumes at least the integer digit and stays
within the source, whether a decimal point was present or absent. -/
theorem MantissaScanResult.progress {source : Slice U8} {start : Usize} {state : lex.Mantissa}
    (result : MantissaScanResult source start (.Ok state)) :
    start.val < state.point.val ∧ state.point.val ≤ state.end.val ∧ state.end.val ≤ source.length := by
  have positive := List.length_pos_iff.mpr result.integerNonempty
  have point := result.pointEq
  have ending := result.endEq
  exact ⟨by omega, by omega, result.within⟩

/-- The RFC permits either exponent sign and makes a positive sign optional. -/
def exponentDigitStart (source : Slice U8) (start : Nat) : Nat :=
  if source.val[start]? = some 43#u8 ∨ source.val[start]? = some 45#u8 then start + 1 else start

/-- Outcome of a successful signed exponent digit scan. -/
structure ExponentDigitsOk (source : Slice U8) (start : Nat) (marker : U8) (exponent : lex.Exp) : Prop where
  nonempty : exponentDigits source (exponentDigitStart source start) ≠ []
  endEq : exponent.end.val = exponentDigitStart source start +
    (exponentDigits source (exponentDigitStart source start)).length
  within : exponent.end.val ≤ source.length
  valueEq :
    let magnitude := (exponentDigits source (exponentDigitStart source start)).foldl
      (cappedExponent ((source.length : Int) + 400)) 0
    exponent.value.val = if source.val[start]? = some 45#u8 then -magnitude else magnitude
  spellingEq :
    exponent.spelling =
      if marker = 101#u8 ∧ source.val[start]? ≠ some 43#u8 ∧
          (exponentDigits source (exponentDigitStart source start)).head? ≠ some 48#u8
      then .Canonical else .Alternate

/-- The optional sign is followed by at least one digit. The capped fold
records its magnitude and the decimal run determines the source boundary. -/
def ExponentDigitsResult (source : Slice U8) (start : Nat) (marker : U8) :
    core.result.Result lex.Exp fictionet_proto_json.Error → Prop :=
  let digits := exponentDigits source (exponentDigitStart source start)
  fun result =>
    match result with
    | .Err error => error = .Syntax ∧ digits = []
    | .Ok exponent => ExponentDigitsOk source start marker exponent

/-- An absent exponent leaves the source position unchanged and contributes
zero. If present, its marker is either uppercase or lowercase E. -/
def ExponentResult (source : Slice U8) (start : Usize)
    (result : core.result.Result lex.Exp fictionet_proto_json.Error) : Prop :=
  match source.val[start.val]? with
  | some marker =>
    if marker = 101#u8 ∨ marker = 69#u8 then ExponentDigitsResult source (start.val + 1) marker result
    else result = .Ok (lex.Exp.mk start 0#i128 .Canonical)
  | none => result = .Ok (lex.Exp.mk start 0#i128 .Canonical)

/-- A successful exponent scan never moves backward and stays within the source. -/
theorem ExponentResult.end_bound {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) (bounded : start.val ≤ source.length) :
    start.val ≤ exp.end.val ∧ exp.end.val ≤ source.length := by
  unfold ExponentResult at scanned
  split at scanned
  · split at scanned
    · have ending := scanned.endEq
      have lower : start.val + 1 ≤ exponentDigitStart source (start.val + 1) := by
        unfold exponentDigitStart
        split <;> omega
      exact ⟨by omega, scanned.within⟩
    · cases core.result.Result.Ok.inj scanned
      exact ⟨Nat.le_refl _, bounded⟩
  · cases core.result.Result.Ok.inj scanned
    exact ⟨Nat.le_refl _, bounded⟩

/-- The significant source bytes are read in order between their first and
last positions, skipping the decimal point when it lies between them. -/
inductive SignificandDigits (source : Slice U8) (point last : Usize) : Usize → List U8 → Prop where
  | exhausted (past : last.val < cursor.val) : SignificandDigits source point last cursor []
  | digit {cursor slot following : Usize} {octet : U8} {digits : List U8}
      (inside : cursor.val ≤ last.val)
      (located : slot.val = cursor.val + if cursor = point then 1 else 0)
      (read : source.val[slot.val]? = some octet)
      (advance : following.val = slot.val + 1)
      (tail : SignificandDigits source point last following digits) :
      SignificandDigits source point last cursor (octet :: digits)

/-- Compare normalized significant digit sequences as octets. With
nonzero last digits, their order also agrees after padding with zeroes. -/
def compareSignificantOctets : List U8 → List U8 → I8
  | [], [] => 0#i8
  | [], _ :: _ => (-1)#i8
  | _ :: _, [] => 1#i8
  | left :: leftTail, right :: rightTail =>
    if left.val < right.val then (-1)#i8
    else if right.val < left.val then 1#i8
    else compareSignificantOctets leftTail rightTail

/-- An in-bounds interval whose final position differs from the decimal
point has a finite significant-byte sequence. -/
theorem SignificandDigits.of_span (source : Slice U8) (point last cursor : Usize)
    (bounded : last.val < source.length) (pointNotLast : point ≠ last) :
    ∃ digits, SignificandDigits source point last cursor digits := by
  induction rank : last.val + 1 - cursor.val using Nat.strong_induction_on generalizing cursor with
  | h remaining ih =>
    by_cases past : last.val < cursor.val
    · exact ⟨[], .exhausted past⟩
    · have within : cursor.val ≤ last.val := Nat.le_of_not_gt past
      have maximum : source.length ≤ Usize.max := source.length_ineq
      have slotSpec : WP.spec
          (if cursor = point then cursor + 1#usize else ok cursor)
          (fun slot => slot.val = cursor.val + (if cursor = point then 1 else 0) ∧
            slot.val ≤ last.val) := by
        by_cases atPoint : cursor = point
        · rw [ite_eq_left atPoint, ite_eq_left atPoint]
          have equalEnd : cursor ≠ last := atPoint ▸ pointNotLast
          have short : cursor.val < last.val := Nat.lt_of_le_of_ne within
            (fun same => equalEnd (UScalar.eq_of_val_eq same))
          apply WP.spec_mono (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          intro slot advanced
          exact ⟨advanced, by scalar_tac⟩
        · simp [atPoint, within]
      obtain ⟨slot, _, located, slotBound⟩ := Runtime.ok_value slotSpec
      have inSource : slot.val < source.length := Nat.lt_of_le_of_lt slotBound bounded
      have read : source.val[slot.val]? = some source.val[slot.val] :=
        List.getElem?_eq_getElem inSource
      obtain ⟨following, _, advance⟩ := Runtime.ok_value
        (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have afterSlot : following.val = slot.val + 1 := advance
      have lower : cursor.val ≤ slot.val := by rw [located]; exact Nat.le_add_right _ _
      have smaller : last.val + 1 - following.val < remaining := by omega
      obtain ⟨tail, next⟩ := ih _ smaller following rfl
      exact ⟨_, .digit within located read afterSlot next⟩

/-- The translated mantissa yields an in-bounds significant-byte sequence
whenever it found a nonzero digit. -/
theorem MantissaScanResult.significant_digits {source : Slice U8} {start : Usize}
    {state : lex.Mantissa} (scanned : MantissaScanResult source start (.Ok state))
    (nonzero : state.first ≠ core.num.Usize.MAX) :
    ∃ digits, SignificandDigits source state.point state.last state.first digits := by
  let fraction := scanned.fraction
  have point := scanned.pointEq
  have ending := scanned.endEq
  have bounded := scanned.within
  have offsets := scanned.offsets
  let integer := integerDigits source start.val
  let left := nonzeroPositions start.val integer
  let right := nonzeroPositions (state.point.val + 1) fraction
  change MantissaOffsets state
    ((left ++ nonzeroPositions (start.val + integer.length + 1) fraction).head?.getD Usize.max)
    ((left ++ nonzeroPositions (start.val + integer.length + 1) fraction).getLast?.getD start.val) at offsets
  change state.point.val = start.val + integer.length at point
  rw [← point] at offsets
  change MantissaOffsets state ((left ++ right).head?.getD Usize.max)
    ((left ++ right).getLast?.getD start.val) at offsets
  obtain ⟨first, last⟩ := offsets
  have present : left ++ right ≠ [] := by
    intro empty
    apply nonzero
    apply UScalar.eq_of_val_eq
    simpa [empty, core.num.Usize.MAX] using first
  rw [List.getLast?_eq_some_getLast present] at last
  change state.last.val = (left ++ right).getLast present at last
  have lastMember : state.last.val ∈ left ++ right :=
    last ▸ List.getLast_mem present
  have endOffset : state.end.val = state.point.val +
      (if fraction.isEmpty then 0 else fraction.length + 1) := by simpa only [point] using ending
  have ⟨inSource, pointNotLast⟩ : state.last.val < source.length ∧ state.point ≠ state.last := by
    rcases List.mem_append.mp lastMember with inInteger | inFraction
    · have position := (nonzeroPositions_mem inInteger).2
      change state.last.val < start.val + integer.length at position
      refine ⟨by omega, ?_⟩
      intro equal
      rw [equal] at point
      omega
    · have position := nonzeroPositions_mem inFraction
      change state.point.val + 1 ≤ state.last.val ∧
        state.last.val < (state.point.val + 1) + fraction.length at position
      have notEmpty : fraction.isEmpty = false := by
        cases h : fraction with
        | nil =>
          rw [h] at position
          simp at position
          omega
        | cons _ _ => rfl
      simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at endOffset
      refine ⟨by omega, ?_⟩
      intro equal
      rw [equal] at position
      omega
  exact SignificandDigits.of_span source state.point state.last state.first inSource pointNotLast

/-- Every modeled significant digit advances past a source byte. Skipping
the decimal point also advances the source cursor without reading a pair. -/
theorem SignificandDigits.length_le_interval {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) :
    digits.length ≤ last.val + 1 - cursor.val := by
  induction run with
  | exhausted => simp
  | digit inside located _ advance _ ih =>
    simp only [List.length_cons]
    split at located <;> omega

theorem SignificandDigits.length_le_source {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) :
    digits.length ≤ source.length - cursor.val := by
  induction run with
  | exhausted => simp
  | digit _ located read advance _ ih =>
    have within := (List.getElem?_eq_some_iff.mp read).1
    change _ < source.length at within
    simp only [List.length_cons]
    split at located <;> omega

/-- The binary64 endpoint comparison applied to an already-normalized
decimal. Interior exponents require no digit comparison. -/
def binary64RangeOctets (significant : List U8) (adjusted : Int) : Bool :=
  if adjusted < -324 ∨ 308 < adjusted then false
  else if adjusted = -324 then
    decide (0 ≤ (compareSignificantOctets significant lex.BINARY64_MIN_DIGITS.val).val)
  else if adjusted = 308 then
    decide ((compareSignificantOctets significant lex.BINARY64_MAX_DIGITS.val).val ≤ 0)
  else true

theorem rangeOctets_bounds {digits : List U8} {adjusted : Int}
    (accepted : binary64RangeOctets digits adjusted = true) :
    -324 ≤ adjusted ∧ adjusted ≤ 308 := by
  unfold binary64RangeOctets at accepted
  by_cases outside : adjusted < -324 ∨ 308 < adjusted
  · simp [outside] at accepted
  · omega

/-- The number of places between the first significant digit and the units
place. The decimal point occupies a byte without occupying a digit place. -/
def numberAdjustment (point first : Nat) : Int :=
  let offset := (point : Int) - first
  offset - if 0 < offset then 1 else 0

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

theorem usize_to_int_bound (value : Usize) : value.val < 2 ^ 64 := by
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
    · have value := scanned.valueEq
      rw [value]
      have bound := capped_exponent_bound (exponentDigits source (exponentDigitStart source (start.val + 1)))
        ((source.length : Int) + 400) 0 (exponentDigits_decimal _ _) (by omega) (by omega)
      dsimp only at bound
      split <;> omega
    · cases scanned
      simp
  · cases scanned
    simp

/-- Agreement between the capped and exact adjusted exponents relative to the
binary64 exponent envelope. -/
inductive ClippedAdjustment (capped exactValue : Int) : Prop where
  | equal (eq : capped = exactValue)
  | aboveMax (cappedAbove : 308 < capped) (exactAbove : 308 < exactValue)
  | belowMin (cappedBelow : capped < -324) (exactBelow : exactValue < -324)

/-- The exponent cutoff cannot change the adjusted exponent while either
the capped or exact exponent remains in the binary64 envelope. -/
theorem ExponentResult.exact_adjustment {source : Slice U8} {start : Usize} {exp : lex.Exp}
    (scanned : ExponentResult source start (.Ok exp)) (shift : Int)
    (low : -(source.length : Int) ≤ shift) (high : shift ≤ source.length) :
    ClippedAdjustment (exp.value.val + shift) (exactExponentValue source start + shift) := by
  cases read : source.val[start.val]? with
  | some marker =>
    by_cases markerFound : marker = 101#u8 ∨ marker = 69#u8
    · simp only [ExponentResult, read, markerFound, ↓reduceIte] at scanned
      have value := scanned.valueEq
      simp only [exactExponentValue, read, markerFound, ↓reduceIte]
      rw [value]
      have decimal := exponentDigits_decimal source (exponentDigitStart source (start.val + 1))
      have agrees := exponent_cutoff_agrees _ source.length shift (fun digit member => (decimal digit member).1) low high
      dsimp only at agrees ⊢
      split
      · rcases agrees with same | outside
        · exact .equal same.2
        · exact .belowMin outside.negClipped outside.negOriginal
      · rcases agrees with same | outside
        · exact .equal same.1
        · exact .aboveMax outside.posClipped outside.posOriginal
    · simp only [ExponentResult, read, markerFound, ↓reduceIte] at scanned
      cases scanned
      simp only [exactExponentValue, read]
      rw [ite_eq_right markerFound]
      exact .equal rfl
  | none =>
    simp only [ExponentResult, read] at scanned
    cases scanned
    simp only [exactExponentValue, read]
    exact .equal rfl

/-- Outcome of a successful `lex.finish_nonzero` call. -/
structure NonzeroNumberOk (integer : Usize) (mantissa : lex.Mantissa)
    (exp : lex.Exp) (sign : lex.Sign) (number : lex.Number) : Prop where
  exponentEq : number.exponent.val = exp.value.val + numberAdjustment mantissa.point.val mantissa.first.val
  endEq : number.end = exp.end
  firstEq : number.first = mantissa.first
  lastEq : number.last = mantissa.last
  pointEq : number.point = mantissa.point
  signEq : number.sign = sign
  magnitudeEq : number.magnitude = .Nonzero
  spellingEq :
    number.spelling = match exp.spelling with
      | .Alternate => .Alternate
      | .Canonical => if mantissa.first = integer ∧ mantissa.point.val = integer.val + 1 ∧
          mantissa.last.val + 1 = mantissa.end.val ∧
          exp.value.val = exp.value.val + numberAdjustment mantissa.point.val mantissa.first.val
        then .Canonical else .Alternate

/-- One visit charges the translated loop's end check. An in-bounds visit
also performs a source read, even when the byte terminates the digit run. -/
inductive DigitLoopWork {State : Type} (source : Slice U8) (cursor : State → Usize)
    (advance : State → U8 → Result State) : State → State → Nat → Nat → Prop where
  | exhausted (outside : source.length ≤ (cursor state).val) :
      DigitLoopWork source cursor advance state state 1 0
  | stop (inside : (cursor state).val < source.length)
      (read : Slice.index_usize source (cursor state) = ok octet)
      (nondigit : lex.is_digit octet = ok false) :
      DigitLoopWork source cursor advance state state 1 1
  | digit (inside : (cursor state).val < source.length)
      (read : Slice.index_usize source (cursor state) = ok octet)
      (decimal : lex.is_digit octet = ok true) (stepped : advance state octet = ok next)
      (position : (cursor next).val = (cursor state).val + 1)
      (tail : DigitLoopWork source cursor advance next final visits reads) :
      DigitLoopWork source cursor advance state final (visits + 1) (reads + 1)

/-- Summary counts extracted from a `DigitLoopWork` trace. -/
structure DigitLoopCounts {State : Type} (source : Slice U8) (cursor : State → Usize)
    (start final : State) (visits reads : Nat) : Prop where
  forward : (cursor start).val ≤ (cursor final).val
  bounded : (cursor final).val ≤ source.length
  visitsEq : visits = (cursor final).val - (cursor start).val + 1
  readsEq : reads = (cursor final).val - (cursor start).val +
    (if (cursor final).val < source.length then 1 else 0)
  readsBound : reads ≤ source.length - (cursor start).val

theorem DigitLoopWork.counts {State : Type} {source : Slice U8} {cursor : State → Usize}
    {advance : State → U8 → Result State} {start final : State} {visits reads : Nat}
    (work : DigitLoopWork source cursor advance start final visits reads)
    (inside : (cursor start).val ≤ source.length) :
    DigitLoopCounts source cursor start final visits reads := by
  induction work with
  | exhausted outside =>
    have atEnd : (cursor _).val = source.length := Nat.le_antisymm inside outside
    exact {
      forward := by omega
      bounded := by omega
      visitsEq := by simp [atEnd]
      readsEq := by simp [atEnd]
      readsBound := by omega
    }
  | stop within _ _ =>
    exact {
      forward := Nat.le_refl _
      bounded := within.le
      visitsEq := by simp
      readsEq := by rw [ite_eq_left within]; simp
      readsBound := by omega
    }
  | digit within _ _ _ position _ ih =>
    have tail := ih (by omega)
    have forward := tail.forward
    have bounded := tail.bounded
    have visitCount := tail.visitsEq
    have readCount := tail.readsEq
    have readBound := tail.readsBound
    refine {
      forward := by omega
      bounded := bounded
      visitsEq := by omega
      readsEq := ?_
      readsBound := by omega
    }
    split <;> rename_i branch <;> simp only [branch, ↓reduceIte] at readCount <;> omega

theorem digit_loop_witness {State : Type} (source : Slice U8) (cursor : State → Usize)
    (advance : State → U8 → Result State) (valid : State → Prop)
    (digitSpec : ∀ octet, lex.is_digit octet = ok (decimalOctet octet))
    (advanceSpec : ∀ state octet, valid state → (cursor state).val < source.length →
      decimalOctet octet = true →
      WP.spec (advance state octet) (fun next => valid next ∧ (cursor next).val = (cursor state).val + 1))
    (start : State) (validStart : valid start) :
    ∃ final visits reads, DigitLoopWork source cursor advance start final visits reads := by
  induction remaining : source.length - (cursor start).val using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    subst remaining
    by_cases inside : (cursor start).val < source.length
    · obtain ⟨octet, read, _⟩ := Runtime.ok_value (Slice.index_usize_spec source (cursor start) inside)
      cases decimal : decimalOctet octet with
      | false =>
        exact ⟨start, 1, 1, .stop inside read (by rw [digitSpec]; exact congrArg ok decimal)⟩
      | true =>
        obtain ⟨next, update, validNext, nextPosition⟩ :=
          Runtime.ok_value (advanceSpec start octet validStart inside decimal)
        obtain ⟨final, visits, reads, tail⟩ := ih _ (by omega) next validNext rfl
        exact ⟨final, visits + 1, reads + 1,
          .digit inside read (by rw [digitSpec]; exact congrArg ok decimal) update nextPosition tail⟩
    · exact ⟨start, 1, 0, .exhausted (Nat.le_of_not_gt inside)⟩

/-- On each nonterminal visit the comparison reads one significant source
digit and one limit digit. It recurs exactly when those digits agree. -/
inductive SignificandCompareWork : List U8 → List U8 → Nat → Nat → Prop where
  | sourceEnd : SignificandCompareWork [] limit 1 0
  | limitEnd : SignificandCompareWork (digit :: digits) [] 1 0
  | different (unequal : digit ≠ boundary) :
      SignificandCompareWork (digit :: digits) (boundary :: boundaries) 1 1
  | same (tail : SignificandCompareWork digits boundaries visits pairs) :
      SignificandCompareWork (digit :: digits) (digit :: boundaries) (visits + 1) (pairs + 1)

theorem significand_compare_work (digits boundaries : List U8) :
    ∃ visits pairs, SignificandCompareWork digits boundaries visits pairs := by
  induction digits generalizing boundaries with
  | nil => exact ⟨1, 0, .sourceEnd⟩
  | cons digit digits ih =>
    cases boundaries with
    | nil => exact ⟨1, 0, .limitEnd⟩
    | cons boundary boundaries =>
      by_cases equal : digit = boundary
      · subst boundary
        obtain ⟨visits, pairs, tail⟩ := ih boundaries
        exact ⟨visits + 1, pairs + 1, .same tail⟩
      · exact ⟨1, 1, .different equal⟩

theorem SignificandCompareWork.bounds {digits boundaries : List U8} {visits pairs : Nat}
    (work : SignificandCompareWork digits boundaries visits pairs) :
    pairs ≤ digits.length ∧ pairs ≤ boundaries.length ∧ visits ≤ pairs + 1 := by
  induction work <;> simp_all

end JsonProtoSpec
