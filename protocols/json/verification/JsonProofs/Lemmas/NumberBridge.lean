module

public import JsonProofs.Lemmas.NumberMagnitude
public import JsonProofs.Lemmas.NumberNormalization
import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

private theorem decimal_run_read (source : Slice U8) (start index : Nat)
    (inside : index < (exponentDigits source start).length) :
    source.val[start + index]? = (exponentDigits source start)[index]? := by
  rw [← List.getElem?_drop]
  rw [List.getElem?_eq_getElem inside]
  exact List.prefix_iff_getElem?.mp (List.takeWhile_prefix decimalOctet) _ inside

/-- A byte inside the recognized integer run is the corresponding wire byte. -/
theorem integer_run_read (source : Slice U8) (start index : Nat)
    (inside : index < (integerDigits source start).length) :
    source.val[start + index]? = (integerDigits source start)[index]? := by
  by_cases zero : source.val[start]? = some 48#u8
  · simp [integerDigits, zero] at inside
    have : index = 0 := by omega
    simp [this, integerDigits, zero]
  · simp only [integerDigits, zero, ↓reduceIte] at inside ⊢
    exact decimal_run_read source start index inside

private theorem fraction_run_source (source : Slice U8) (point : Nat) (digits : List U8)
    (found : fractionDigits source point = some digits) (nonempty : digits ≠ []) :
    digits = exponentDigits source (point + 1) := by
  unfold fractionDigits at found
  split at found
  · cases run : exponentDigits source (point + 1) with
    | nil => simp [run] at found
    | cons byte tail =>
      rw [run] at found
      exact (Option.some.inj (show some (byte :: tail) = some digits from found)).symm
  · exact (nonempty (Option.some.inj found).symm).elim

private theorem nonzero_position_digit {base position : Nat} {digits : List U8}
    (member : position ∈ nonzeroPositions base digits) :
    ∃ digit, digits[position - base]? = some digit ∧ digit ≠ 48#u8 := by
  induction digits generalizing base with
  | nil => simp [nonzeroPositions] at member
  | cons digit tail ih =>
    by_cases zero : digit = 48#u8
    · simp only [nonzeroPositions, zero, ↓reduceIte] at member
      obtain ⟨byte, read, nonzero⟩ := ih member
      have lower := (nonzeroPositions_mem member).1
      have index : position - base = position - (base + 1) + 1 := by omega
      exact ⟨byte, by simpa only [index, List.getElem?_cons_succ] using read, nonzero⟩
    · simp only [nonzeroPositions, zero, ↓reduceIte, List.mem_cons] at member
      rcases member with rfl | later
      · exact ⟨digit, by simp, zero⟩
      · obtain ⟨byte, read, nonzero⟩ := ih later
        have lower := (nonzeroPositions_mem later).1
        have index : position - base = position - (base + 1) + 1 := by omega
        exact ⟨byte, by simpa only [index, List.getElem?_cons_succ] using read, nonzero⟩

private theorem nonzero_positions_ordered (base : Nat) (digits : List U8) :
    (nonzeroPositions base digits).Pairwise (· ≤ ·) := by
  induction digits generalizing base with
  | nil => simp [nonzeroPositions]
  | cons digit tail ih =>
    by_cases zero : digit = 48#u8
    · simpa only [nonzeroPositions, zero, ↓reduceIte] using ih (base + 1)
    · simp only [nonzeroPositions, zero, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun _ member => Nat.le_trans (Nat.le_succ _) (nonzeroPositions_mem member).1, ih _⟩

private theorem head_le_last {positions : List Nat} (ordered : positions.Pairwise (· ≤ ·))
    {first last : Nat} (head : positions.head? = some first) (endRead : positions.getLast? = some last) :
    first ≤ last := by
  cases positions with
  | nil => simp at head
  | cons position tail =>
    have eq : position = first := Option.some.inj head
    subst position
    cases tail with
    | nil => exact (Option.some.inj endRead).le
    | cons next rest =>
      apply (List.pairwise_cons.mp ordered).1
      apply List.mem_of_getLast?
      simpa using endRead

private theorem SignificandDigits.all_read {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits) (pointNotLast : point ≠ last)
    (predicate : U8 → Prop)
    (every : ∀ index byte, cursor.val ≤ index → index ≤ last.val → index ≠ point.val →
      source.val[index]? = some byte → predicate byte) : ∀ byte ∈ digits, predicate byte := by
  induction run with
  | exhausted => simp
  | @digit cursor slot following octet tail inside located read advance run ih =>
    have lower : cursor.val ≤ slot.val := by rw [located]; exact Nat.le_add_right _ _
    have upper : slot.val ≤ last.val := by
      rw [located]
      split
      · rename_i eq
        have different : cursor.val ≠ last.val := fun h => pointNotLast (eq ▸ UScalar.eq_of_val_eq h)
        omega
      · omega
    have skips : slot.val ≠ point.val := by
      rw [located]
      split
      · rename_i eq
        rw [eq]
        omega
      · rename_i unequal
        exact fun h => unequal (UScalar.eq_of_val_eq (by omega))
    intro byte member
    rcases List.mem_cons.mp member with rfl | member
    · exact every _ _ lower upper skips read
    · exact ih (fun i b lo hi ne found => every i b (by omega) hi ne found) byte member

private theorem SignificandDigits.last_read {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (pointNotLast : point ≠ last) {byte : U8} (ending : digits.getLast? = some byte) :
    source.val[last.val]? = some byte := by
  induction run with
  | exhausted => simp at ending
  | @digit cursor slot following octet tail inside located read advance run ih =>
    cases next : tail.getLast? with
    | some lastByte =>
      exact ih (by simpa [List.getLast?_cons, next] using ending)
    | none =>
      have empty : tail = [] := List.getLast?_eq_none_iff.mp next
      subst tail
      cases run with
      | exhausted past =>
        have upper : slot.val ≤ last.val := by
          rw [located]
          split
          · rename_i atPoint
            have different : cursor.val ≠ last.val := fun h => pointNotLast (atPoint ▸ UScalar.eq_of_val_eq h)
            omega
          · omega
        have location : slot.val = last.val := by omega
        have same : octet = byte := Option.some.inj ending
        simpa only [location, same] using read

/-- Normalized significant digits and range-check bounds for a nonzero mantissa. -/
structure NormalizedSignificand (source : Slice U8) (integer : Usize) (mantissa : lex.Mantissa) where
  digits : List U8
  run : SignificandDigits source mantissa.point mantissa.last mantissa.first digits
  normalized : NormalizedOctets digits
  integerBound : integer.val < Usize.max
  lastBound : mantissa.last.val < Usize.max
  shiftLow : -(source.length : Int) ≤ numberAdjustment mantissa.point.val mantissa.first.val
  shiftHigh : numberAdjustment mantissa.point.val mantissa.first.val ≤ source.length
  firstNotPoint : mantissa.first ≠ mantissa.point
  lastNotPoint : mantissa.last ≠ mantissa.point

/-- A successful nonzero mantissa scan supplies normalized significant
digits and discharges the bounds needed by the translated range check. -/
theorem MantissaScanResult.normalized_significand {source : Slice U8} {integer : Usize}
    {mantissa : lex.Mantissa} (scanned : MantissaScanResult source integer (.Ok mantissa))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX) :
    Nonempty (NormalizedSignificand source integer mantissa) := by
  obtain ⟨digits, run⟩ := scanned.significant_digits nonzero
  let fraction := scanned.fraction
  have integerNonempty := scanned.integerNonempty
  have fractionRead := scanned.fractionRead
  have point := scanned.pointEq
  have ending := scanned.endEq
  have bounded := scanned.within
  have offsets := scanned.offsets
  let whole := integerDigits source integer.val
  let left := nonzeroPositions integer.val whole
  let right := nonzeroPositions (mantissa.point.val + 1) fraction
  change mantissa.point.val = integer.val + whole.length at point
  change mantissa.end.val = integer.val + whole.length +
    (if fraction.isEmpty then 0 else fraction.length + 1) at ending
  rw [← point] at ending
  change MantissaOffsets mantissa
    ((left ++ nonzeroPositions (integer.val + whole.length + 1) fraction).head?.getD Usize.max)
    ((left ++ nonzeroPositions (integer.val + whole.length + 1) fraction).getLast?.getD integer.val) at offsets
  rw [← point] at offsets
  change MantissaOffsets mantissa ((left ++ right).head?.getD Usize.max)
    ((left ++ right).getLast?.getD integer.val) at offsets
  obtain ⟨firstOffset, lastOffset⟩ := offsets
  have present : left ++ right ≠ [] := by
    intro empty
    apply nonzero
    apply UScalar.eq_of_val_eq
    simpa [empty, core.num.Usize.MAX] using firstOffset
  have firstRead : (left ++ right).head? = some mantissa.first.val := by
    rw [List.head?_eq_some_head present]
    simpa [List.head?_eq_some_head present] using firstOffset.symm
  have lastRead : (left ++ right).getLast? = some mantissa.last.val := by
    rw [List.getLast?_eq_some_getLast present]
    simpa [List.getLast?_eq_some_getLast present] using lastOffset.symm
  have firstMember := List.mem_of_head? firstRead
  have lastMember := List.mem_of_getLast? lastRead
  have sorted : (left ++ right).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨nonzero_positions_ordered _ _, nonzero_positions_ordered _ _, ?_⟩
    intro a aMem b bMem
    have aBound := (nonzeroPositions_mem aMem).2
    have bBound := (nonzeroPositions_mem bMem).1
    omega
  have firstLeLast := head_le_last sorted firstRead lastRead
  have offsetBounds : ∀ i ∈ left ++ right,
      integer.val ≤ i ∧ i < mantissa.end.val ∧ i ≠ mantissa.point.val := by
    intro i member
    rcases List.mem_append.mp member with low | high
    · have within := nonzeroPositions_mem low
      omega
    · have within := nonzeroPositions_mem high
      have nonempty : fraction.isEmpty = false := by
        cases hf : fraction with
        | nil => simp [right, hf, nonzeroPositions] at high
        | cons => rfl
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at ending
      omega
  have firstBounds := offsetBounds _ firstMember
  have lastBounds := offsetBounds _ lastMember
  have sourceNonzero : ∀ i ∈ left ++ right, ∃ digit, source.val[i]? = some digit ∧ digit ≠ 48#u8 := by
    intro i member
    rcases List.mem_append.mp member with inInteger | inFraction
    · obtain ⟨byte, read, nonzeroByte⟩ := nonzero_position_digit inInteger
      have ⟨lower, _⟩ := nonzeroPositions_mem inInteger
      have index : integer.val + (i - integer.val) = i := by omega
      have sourceRead := integer_run_read source integer.val (i - integer.val)
        (List.getElem?_eq_some_iff.mp read).1
      rw [index, read] at sourceRead
      exact ⟨byte, sourceRead, nonzeroByte⟩
    · obtain ⟨byte, read, nonzeroByte⟩ := nonzero_position_digit inFraction
      have ⟨lower, _⟩ := nonzeroPositions_mem inFraction
      have index : mantissa.point.val + 1 + (i - (mantissa.point.val + 1)) = i := by omega
      have notEmpty : fraction ≠ [] := by
        intro empty
        simp [right, empty, nonzeroPositions] at inFraction
      have frac := fraction_run_source source mantissa.point.val fraction (by rwa [point]) notEmpty
      rw [frac] at read
      have sourceRead := decimal_run_read source (mantissa.point.val + 1) (i - (mantissa.point.val + 1))
        (List.getElem?_eq_some_iff.mp read).1
      rw [index, read] at sourceRead
      exact ⟨byte, sourceRead, nonzeroByte⟩
  have decimalEvery : ∀ index byte, mantissa.first.val ≤ index → index ≤ mantissa.last.val →
      index ≠ mantissa.point.val → source.val[index]? = some byte → 48 ≤ byte.val ∧ byte.val ≤ 57 := by
    intro index byte lower upper notPoint read
    by_cases before : index < mantissa.point.val
    · have atIndex : integer.val + (index - integer.val) = index := by omega
      have within : index - integer.val < whole.length := by omega
      have digitRead := integer_run_read source integer.val (index - integer.val) within
      rw [atIndex, read] at digitRead
      have member : byte ∈ whole := List.mem_of_getElem? digitRead.symm
      unfold whole integerDigits at member
      split at member
      · simp only [List.mem_singleton] at member
        subst byte
        decide
      · simpa only [decimalOctet, decide_eq_true_eq] using List.mem_takeWhile_imp member
    · have atIndex : mantissa.point.val + 1 + (index - (mantissa.point.val + 1)) = index := by omega
      have notEmpty : fraction ≠ [] := by
        intro empty
        simp [empty] at ending
        omega
      have within : index - (mantissa.point.val + 1) < fraction.length := by
        have notEmptyBool : fraction.isEmpty = false := by
          cases hf : fraction with
          | nil => exact (notEmpty hf).elim
          | cons => rfl
        simp only [notEmptyBool, Bool.false_eq_true, ↓reduceIte] at ending
        omega
      have frac := fraction_run_source source mantissa.point.val fraction (by rwa [point]) notEmpty
      rw [frac] at within
      have digitRead := decimal_run_read source (mantissa.point.val + 1)
        (index - (mantissa.point.val + 1)) within
      rw [atIndex, read] at digitRead
      have member := List.mem_of_getElem? digitRead.symm
      simpa only [decimalOctet, decide_eq_true_eq] using List.mem_takeWhile_imp member
  have pointNotLast : mantissa.point ≠ mantissa.last := by
    intro same
    exact lastBounds.2.2 (congrArg UScalar.val same).symm
  have decimal := run.all_read pointNotLast _ decimalEvery
  have zeroVal : (48#u8).val = 48 := rfl
  have first : ∃ byte, digits.head? = some byte ∧ 48 < byte.val := by
    obtain ⟨byte, read, nonzeroByte⟩ := sourceNonzero _ firstMember
    have lower := (decimalEvery _ _ (Nat.le_refl _) firstLeLast firstBounds.2.2 read).1
    have different : byte.val ≠ 48 := fun eq => nonzeroByte (UScalar.eq_of_val_eq (eq.trans zeroVal.symm))
    have positive : 48 < byte.val := by omega
    refine ⟨byte, ?_, positive⟩
    cases run with
    | exhausted past => omega
    | digit inside located seen advance tail =>
      have away : mantissa.first ≠ mantissa.point := fun eq => firstBounds.2.2 (congrArg UScalar.val eq)
      simp only [away, ↓reduceIte, Nat.add_zero] at located
      rw [located, read] at seen
      exact seen.symm
  have last : ∀ byte, digits.getLast? = some byte → 48 < byte.val := by
    intro byte lastDigit
    have read := run.last_read pointNotLast lastDigit
    have lower := (decimalEvery _ _ firstLeLast (Nat.le_refl _) lastBounds.2.2 read).1
    obtain ⟨expected, known, nonzeroByte⟩ := sourceNonzero _ lastMember
    rw [read] at known
    have same := Option.some.inj known
    subst expected
    have different : byte.val ≠ 48 := fun eq => nonzeroByte (UScalar.eq_of_val_eq (eq.trans zeroVal.symm))
    omega
  have sourceBound := source.length_ineq
  change source.length ≤ Usize.max at sourceBound
  have pointBound : mantissa.point.val ≤ source.length := by
    cases hf : fraction <;> simp [hf] at ending <;> omega
  have firstNotPoint : mantissa.first ≠ mantissa.point :=
    fun same => firstBounds.2.2 (congrArg UScalar.val same)
  exact ⟨{
    digits := digits
    run := run
    normalized := ⟨decimal, first, last⟩
    integerBound := by omega
    lastBound := by omega
    shiftLow := by unfold numberAdjustment; dsimp only; split <;> omega
    shiftHigh := by unfold numberAdjustment; dsimp only; split <;> omega
    firstNotPoint := firstNotPoint
    lastNotPoint := Ne.symm pointNotLast
  }⟩

/-- Outcome of an accepted `lex.finish_nonzero` call with exact interoperable exponent. -/
structure InteroperableNonzeroOk (source : Slice U8) (mantissa : lex.Mantissa)
    (exp : lex.Exp) (sign : lex.Sign) (digits : List U8) (number : lex.Number) : Prop where
  exponentEq : number.exponent.val = exactExponentValue source mantissa.end +
    numberAdjustment mantissa.point.val mantissa.first.val
  endEq : number.end = exp.end
  firstEq : number.first = mantissa.first
  lastEq : number.last = mantissa.last
  pointEq : number.point = mantissa.point
  signEq : number.sign = sign
  magnitudeEq : number.magnitude = .Nonzero
  firstNotPoint : number.first ≠ number.point
  lastNotPoint : number.last ≠ number.point
  lower : -324 ≤ number.exponent.val
  upper : number.exponent.val ≤ 308
  normalized : NormalizedOctets digits

/-- Once the mantissa and exponent scanners recognize a nonzero lexeme,
the translated finish step accepts precisely when its exact decimal is
interoperable. On success it stores the exact scientific exponent. -/
theorem finish_nonzero_interoperable {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exp : lex.Exp} {sign : lex.Sign}
    (mantissaScan : MantissaScanResult source integer (.Ok mantissa))
    (exponentScan : ExponentResult source mantissa.end (.Ok exp))
    (nonzero : mantissa.first ≠ core.num.Usize.MAX) :
    ∃ digits, SignificandDigits source mantissa.point mantissa.last mantissa.first digits ∧
      let adjusted := exactExponentValue source mantissa.end +
        numberAdjustment mantissa.point.val mantissa.first.val
      let exactDecimal := Decimal.nonzero (numberNegative sign) (decimalDigits digits) (adjusted - (digits.length - 1 : Nat))
      WP.spec (lex.finish_nonzero source integer mantissa exp sign) (fun result =>
        if exactDecimal.interoperable then
          ∃ number, result = .Ok number ∧ InteroperableNonzeroOk source mantissa exp sign digits number
        else result = .Err .NumberRange) := by
  obtain ⟨norm⟩ := mantissaScan.normalized_significand nonzero
  let digits := norm.digits
  have run := norm.run
  have normalized := norm.normalized
  obtain ⟨exponentLow, exponentHigh⟩ := exponentScan.arithmetic_bound
  let shift := numberAdjustment mantissa.point.val mantissa.first.val
  let capped := exp.value.val + shift
  let exactValue := exactExponentValue source mantissa.end + shift
  have value := exponentScan.exact_adjustment shift norm.shiftLow norm.shiftHigh
  refine ⟨digits, run, ?_⟩
  dsimp only
  rw [← binary64RangeOctets_interoperable normalized]
  apply WP.spec_mono (finish_nonzero_spec (exp := exp) (sign := sign) run norm.integerBound norm.lastBound
    exponentLow exponentHigh)
  intro result checked
  change (if binary64RangeOctets digits capped then _ else _) at checked
  change if binary64RangeOctets digits exactValue then _ else _
  cases value with
  | equal same =>
    simp only [capped, same] at checked
    change (if binary64RangeOctets digits exactValue = true then _ else _) at checked
    cases range : binary64RangeOctets digits exactValue with
    | false => simpa only [range, Bool.false_eq_true, ↓reduceIte] using checked
    | true =>
      simp only [range, ↓reduceIte] at checked ⊢
      obtain ⟨number, resultEq, ok⟩ := checked
      have bounds : -324 ≤ exactValue ∧ exactValue ≤ 308 := by
        by_cases outside : exactValue < -324 ∨ 308 < exactValue
        · simp only [binary64RangeOctets, outside, ↓reduceIte] at range
          contradiction
        · omega
      refine ⟨number, resultEq, ?_⟩
      exact {
        exponentEq := ok.exponentEq.trans same
        endEq := ok.endEq
        firstEq := ok.firstEq
        lastEq := ok.lastEq
        pointEq := ok.pointEq
        signEq := ok.signEq
        magnitudeEq := ok.magnitudeEq
        firstNotPoint := by simpa only [ok.firstEq, ok.pointEq] using norm.firstNotPoint
        lastNotPoint := by simpa only [ok.lastEq, ok.pointEq] using norm.lastNotPoint
        lower := by rw [ok.exponentEq.trans same]; exact bounds.1
        upper := by rw [ok.exponentEq.trans same]; exact bounds.2
        normalized := normalized
      }
  | aboveMax highCapped highExact =>
    have cappedRange : binary64RangeOctets digits capped = false := by
      unfold binary64RangeOctets; rw [ite_eq_left (Or.inr highCapped)]
    have exactRange : binary64RangeOctets digits exactValue = false := by
      unfold binary64RangeOctets; rw [ite_eq_left (Or.inr highExact)]
    simpa only [cappedRange, exactRange, Bool.false_eq_true, ↓reduceIte] using checked
  | belowMin lowCapped lowExact =>
    have cappedRange : binary64RangeOctets digits capped = false := by
      unfold binary64RangeOctets; rw [ite_eq_left (Or.inl lowCapped)]
    have exactRange : binary64RangeOctets digits exactValue = false := by
      unfold binary64RangeOctets; rw [ite_eq_left (Or.inl lowExact)]
    simpa only [cappedRange, exactRange, Bool.false_eq_true, ↓reduceIte] using checked

/-- Interoperable decimal summary for a nonzero `lex.Number` scanned from `source`. -/
structure NonzeroDecimalOk (source : Slice U8) (number : lex.Number) where
  digits : List U8
  run : SignificandDigits source number.point number.last number.first digits
  firstNotPoint : number.first ≠ number.point
  lastNotPoint : number.last ≠ number.point
  lower : -324 ≤ number.exponent.val
  upper : number.exponent.val ≤ 308
  normalized : NormalizedOctets digits
  interoperable :
    (Decimal.nonzero (numberNegative number.sign) (decimalDigits digits)
      (number.exponent.val - (digits.length - 1 : Nat))).interoperable = true

/-- A successful translated number scan yields either exact zero or an
interoperable decimal built from the significant source bytes. -/
theorem scan_number_decimal {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    match number.magnitude with
    | .Zero => number.exponent.val = 0 ∧ (Decimal.zero).interoperable = true
    | .Nonzero => Nonempty (NonzeroDecimalOk source number) := by
  cases scan_number_ok accepted with
  | zero _ _ _ _ _ _ _ numberEq =>
    rw [numberEq]
    exact ⟨rfl, Decimal.interoperable_zero⟩
  | @nonzero sign integer mantissa exp _ _ _ mantissaRead exponentRead nonzero finished =>
    have mantissaScan := scan_mantissa_spec source integer
    rw [mantissaRead, WP.spec_ok] at mantissaScan
    have exponentScan := scan_exponent_spec source mantissa.end mantissaScan.progress.2.2
    rw [exponentRead, WP.spec_ok] at exponentScan
    obtain ⟨digits, run, spec⟩ := finish_nonzero_interoperable mantissaScan exponentScan nonzero
    rw [finished, WP.spec_ok] at spec
    let expected := Decimal.nonzero (numberNegative sign)
      (decimalDigits digits) (exactExponentValue source mantissa.end +
        numberAdjustment mantissa.point.val mantissa.first.val - (digits.length - 1 : Nat))
    change (if expected.interoperable then _ else _) at spec
    by_cases inRange : expected.interoperable = true
    · simp only [inRange, ↓reduceIte] at spec
      obtain ⟨actual, result, ok⟩ := spec
      cases core.result.Result.Ok.inj result
      rw [ok.magnitudeEq]
      exact ⟨{
        digits := digits
        run := by simpa only [ok.firstEq, ok.lastEq, ok.pointEq] using run
        firstNotPoint := ok.firstNotPoint
        lastNotPoint := ok.lastNotPoint
        lower := ok.lower
        upper := ok.upper
        normalized := ok.normalized
        interoperable := by simpa only [expected, ok.signEq, ok.exponentEq] using inRange
      }⟩
    · simp only [inRange, Bool.false_eq_true, ↓reduceIte] at spec
      contradiction

end JsonProtoSpec
