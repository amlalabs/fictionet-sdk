module

public import JsonProofs.Lemmas.NumberBridge
public import JsonProofs.Lemmas.GeneralNumberNormalization
public import JsonProofs.Lemmas.GeneralNumberReadiness
public import JsonProofs.Lemmas.ParserReads
public import JsonProofs.Effect.Lex.NumberEmit

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Runtime

/-- The exact rational a profile decimal denotes: its signed coefficient
times ten to its scale (RFC 8259 §6). -/
def Decimal.rational : Decimal → ℚ
  | .zero => 0
  | .nonzero negative coefficient scale =>
    (if negative then -(coefficient : ℚ) else (coefficient : ℚ)) * (10 : ℚ) ^ scale

/-- The order of an exact value against a nonnegative integer. -/
def orderAgainst (value : ℚ) (integer : Nat) : Order :=
  if value < (integer : ℚ) then .Less else if (integer : ℚ) < value then .Greater else .Equal

theorem orderAgainst_less {value : ℚ} {integer : Nat} (below : value < (integer : ℚ)) :
    orderAgainst value integer = .Less := ite_eq_left below

theorem orderAgainst_greater {value : ℚ} {integer : Nat} (above : (integer : ℚ) < value) :
    orderAgainst value integer = .Greater := by
  unfold orderAgainst
  rw [ite_eq_right (not_lt_of_gt above), ite_eq_left above]

theorem orderAgainst_equal {value : ℚ} {integer : Nat} (same : value = (integer : ℚ)) :
    orderAgainst value integer = .Equal := by
  unfold orderAgainst
  rw [ite_eq_right (by rw [same]; exact lt_irrefl _), ite_eq_right (by rw [same]; exact lt_irrefl _)]

private theorem decimalDigits_append_digit (digits : List U8) (digit : U8) :
    decimalDigits (digits ++ [digit]) = 10 * decimalDigits digits + (digit.val - 48) := by
  simp [decimalDigits, List.foldl_append]

private theorem decimalDigits_append_zeros (digits : List U8) (count : Nat) :
    decimalDigits (digits ++ List.replicate count 48#u8) = decimalDigits digits * 10 ^ count := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ', ← List.append_assoc, decimalDigits_append_digit, ih, pow_succ]
    have zero : (48#u8 : U8).val - 48 = 0 := by decide
    rw [zero]
    ring

private structure SignificandCons (source : Slice U8) (point last cursor : Usize)
    (digits : List U8) where
  slot : Usize
  following : Usize
  octet : U8
  rest : List U8
  digits_eq : digits = octet :: rest
  located : slot.val = cursor.val + (if cursor = point then 1 else 0)
  read : source.val[slot.val]? = some octet
  advance : following.val = slot.val + 1
  tail : SignificandDigits source point last following rest

private theorem SignificandDigits.cons_inv {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (inside : cursor.val ≤ last.val) :
    Nonempty (SignificandCons source point last cursor digits) := by
  cases run with
  | exhausted past => omega
  | digit _ located read advance tail =>
    exact
      ⟨{ slot := _
         following := _
         octet := _
         rest := _
         digits_eq := rfl
         located := located
         read := read
         advance := advance
         tail := tail }⟩

/-- The significant digits of a span are determined by the source. -/
theorem SignificandDigits.unique {source : Slice U8} {point last cursor : Usize}
    {left right : List U8} (first : SignificandDigits source point last cursor left)
    (second : SignificandDigits source point last cursor right) : left = right := by
  induction first generalizing right with
  | exhausted past =>
    cases second with
    | exhausted _ => rfl
    | digit inside _ _ _ _ => omega
  | @digit cursor slot following octet digits inside located read advance _ ih =>
    obtain ⟨inv⟩ := second.cons_inv inside
    have sameSlot : inv.slot = slot := UScalar.eq_of_val_eq (inv.located.trans located.symm)
    have read' : source.val[slot.val]? = some inv.octet := sameSlot ▸ inv.read
    have sameOctet : inv.octet = octet := Option.some.inj (read'.symm.trans read)
    have advance' : inv.following.val = slot.val + 1 := sameSlot ▸ inv.advance
    have sameFollowing : inv.following = following := UScalar.eq_of_val_eq (advance'.trans advance.symm)
    have tail' : SignificandDigits source point last following inv.rest := sameFollowing ▸ inv.tail
    rw [inv.digits_eq, sameOctet, ih tail']

private theorem significand_range (digits : List U8)
    (decimal : ∀ digit ∈ digits, 48 ≤ digit.val ∧ digit.val ≤ 57) :
    0 ≤ significandMagnitude digits ∧ significandMagnitude digits < 10 := by
  induction digits with
  | nil => norm_num [significandMagnitude]
  | cons head tail ih =>
    have headBound : ((head.val - 48 : Nat) : ℚ) ≤ 9 := by
      exact_mod_cast (show head.val - 48 ≤ 9 from by have := (decimal head (by simp)).2; omega)
    have nonnegative : (0 : ℚ) ≤ ((head.val - 48 : Nat) : ℚ) := by positivity
    have bounds := ih (fun digit member => decimal digit (List.mem_cons_of_mem _ member))
    simp only [significandMagnitude]
    constructor <;> linarith [bounds.1, bounds.2]

/-- A normalized significand is at least one and less than ten. -/
theorem NormalizedOctets.magnitude_bounds {digits : List U8} (normalized : NormalizedOctets digits) :
    1 ≤ significandMagnitude digits ∧ significandMagnitude digits < 10 := by
  obtain ⟨head, isHead, nonzero⟩ := normalized.first
  cases digits with
  | nil => simp at isHead
  | cons first tail =>
    have same : first = head := by simpa using isHead
    subst same
    have tailRange := significand_range tail
      (fun digit member => normalized.decimal digit (List.mem_cons_of_mem _ member))
    have headHigh := (normalized.decimal first (by simp)).2
    have low : (1 : ℚ) ≤ ((first.val - 48 : Nat) : ℚ) := by
      exact_mod_cast (show 1 ≤ first.val - 48 by omega)
    have high : ((first.val - 48 : Nat) : ℚ) ≤ 9 := by
      exact_mod_cast (show first.val - 48 ≤ 9 by omega)
    simp only [significandMagnitude]
    constructor <;> linarith [tailRange.1, tailRange.2]

/-- Scientific notation orders by exponent first. -/
private theorem scientific_order {left right : ℚ} {low high : Int}
    (leftHigh : left < 10) (rightLow : 1 ≤ right) (order : low < high) :
    left * (10 : ℚ) ^ low < right * (10 : ℚ) ^ high := by
  have lowPositive : (0 : ℚ) < (10 : ℚ) ^ low := zpow_pos (by norm_num) _
  have highPositive : (0 : ℚ) < (10 : ℚ) ^ high := zpow_pos (by norm_num) _
  have step : (10 : ℚ) ^ (low + 1) ≤ (10 : ℚ) ^ high :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have next : (10 : ℚ) ^ (low + 1) = 10 * (10 : ℚ) ^ low := by
    rw [zpow_add_one₀ (by norm_num)]
    ring
  calc left * (10 : ℚ) ^ low < 10 * (10 : ℚ) ^ low := mul_lt_mul_of_pos_right leftHigh lowPositive
    _ = (10 : ℚ) ^ (low + 1) := next.symm
    _ ≤ (10 : ℚ) ^ high := step
    _ ≤ right * (10 : ℚ) ^ high := le_mul_of_one_le_left highPositive.le rightLow

private theorem integer_scientific {significant : List U8} (nonempty : significant ≠ [])
    (zeros : Nat) :
    ((decimalDigits (significant ++ List.replicate zeros 48#u8) : Nat) : ℚ) =
      significandMagnitude significant *
        (10 : ℚ) ^ ((significant.length - 1 + zeros : Nat) : Int) := by
  rw [decimalDigits_append_zeros, significandMagnitude_coefficient significant nonempty,
    zpow_natCast, pow_add]
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- The written digits of a positive integer, cut after the last nonzero
one, are a normalized significand. The integer is that significand times
ten to the power of its digit count less one. -/
private theorem written_scientific {padding written all : List U8} {stop value : Nat}
    (shape : all = padding ++ written)
    (decimal : ∀ digit ∈ written, 48 ≤ digit.val ∧ digit.val ≤ 57)
    (valueEq : decimalDigits written = value)
    (leading : ∃ digit, written.head? = some digit ∧ 48 < digit.val)
    (stopLe : stop ≤ all.length)
    (zeros : ∀ index, stop ≤ index → index < all.length → all[index]? = some 48#u8)
    (last : 0 < stop → ∃ digit, all[stop - 1]? = some digit ∧ digit ≠ 48#u8) :
    padding.length < stop ∧
    NormalizedOctets (written.take (stop - padding.length)) ∧
    (value : ℚ) = significandMagnitude (written.take (stop - padding.length)) *
      (10 : ℚ) ^ ((written.length - 1 : Nat) : Int) := by
  obtain ⟨head, isHead, headNonzero⟩ := leading
  have allLength : all.length = padding.length + written.length := by simp [shape]
  have writtenPositive : 0 < written.length := by
    cases written with
    | nil => simp at isHead
    | cons _ _ => simp
  have readWritten : ∀ index, all[padding.length + index]? = written[index]? := by
    intro index
    rw [shape, List.getElem?_append_right (by omega)]
    congr 1
    omega
  have afterPadding : padding.length < stop := by
    by_contra before
    have zero := zeros padding.length (by omega) (by omega)
    have first := readWritten 0
    rw [Nat.add_zero] at first
    rw [first, ← List.head?_eq_getElem?, isHead] at zero
    have same : head = 48#u8 := Option.some.inj zero
    rw [same] at headNonzero
    exact absurd headNonzero (by decide)
  set kept := stop - padding.length with keptDef
  have keptPositive : 0 < kept := by omega
  have keptLe : kept ≤ written.length := by omega
  have trailing : written.drop kept = List.replicate (written.length - kept) 48#u8 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro digit member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    rw [List.getElem?_drop] at found
    have inside : kept + index < written.length := by
      by_contra outside
      rw [List.getElem?_eq_none (by omega)] at found
      exact absurd found (by simp)
    have zero := zeros (padding.length + (kept + index)) (by omega) (by omega)
    rw [readWritten, found] at zero
    exact Option.some.inj zero
  have split : written = written.take kept ++ List.replicate (written.length - kept) 48#u8 := by
    rw [← trailing, List.take_append_drop]
  have normalized : NormalizedOctets (written.take kept) := by
    refine
      { decimal := fun digit member => decimal digit (List.mem_of_mem_take member)
        first := ⟨head, ?_, headNonzero⟩
        last := ?_ }
    · rw [List.head?_take, ite_eq_right (by omega), isHead]
    · intro digit ending
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left keptLe,
        List.getElem?_take, ite_eq_left (by omega)] at ending
      obtain ⟨final, finalRead, finalNonzero⟩ := last (by omega)
      have position : stop - 1 = padding.length + (kept - 1) := by omega
      rw [position, readWritten, ending] at finalRead
      have same : digit = final := Option.some.inj finalRead
      have member : digit ∈ written := List.mem_of_getElem? ending
      have low := (decimal digit member).1
      have different : digit.val ≠ 48 := fun equal =>
        finalNonzero (same ▸ UScalar.eq_of_val_eq equal)
      omega
  refine ⟨afterPadding, normalized, ?_⟩
  have nonempty : written.take kept ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    rw [List.length_take, Nat.min_eq_left keptLe] at length
    simp at length
    omega
  have scientific := integer_scientific nonempty (written.length - kept)
  rw [← split, valueEq, List.length_take, Nat.min_eq_left keptLe] at scientific
  rw [scientific]
  congr 2
  omega

theorem compare_integer_zero {number : lex.Number} (source : Slice U8) (integer : U64)
    (zero : number.magnitude = .Zero) :
    lex.compare_integer number source integer = ok (orderAgainst 0 integer.val) := by
  rw [compare_integer_zero_eq source integer zero]
  by_cases none : integer = 0#u64
  · rw [ite_eq_left none, orderAgainst_equal (by rw [none]; simp)]
  · have positive : (0 : ℚ) < (integer.val : ℚ) := by
      have nonzero : integer.val ≠ 0 := fun equal => none (UScalar.eq_of_val_eq equal)
      exact_mod_cast Nat.pos_of_ne_zero nonzero
    rw [ite_eq_right none, orderAgainst_less positive]

/-- The translated comparison orders a scanned nonzero number, read as its
normalized significand times ten to its exponent, against an integer. -/
theorem compare_integer_nonzero {number : lex.Number} {source : Slice U8} {digits : List U8}
    (nonzero : number.magnitude = .Nonzero)
    (run : SignificandDigits source number.point number.last number.first digits)
    (normalized : NormalizedOctets digits) (integer : U64) :
    lex.compare_integer number source integer = ok (orderAgainst
      ((if numberNegative number.sign then -1 else 1) * (significandMagnitude digits *
        (10 : ℚ) ^ number.exponent.val)) integer.val) := by
  have range := normalized.magnitude_bounds
  have scaled : (0 : ℚ) < significandMagnitude digits * (10 : ℚ) ^ number.exponent.val :=
    mul_pos (by linarith [range.1]) (zpow_pos (by norm_num) _)
  cases sign : number.sign with
  | Negative =>
    have below : (if numberNegative lex.Sign.Negative then (-1 : ℚ) else 1) *
        (significandMagnitude digits * (10 : ℚ) ^ number.exponent.val) < (integer.val : ℚ) := by
      have nonnegative : (0 : ℚ) ≤ (integer.val : ℚ) := Nat.cast_nonneg _
      simp only [numberNegative, ↓reduceIte]
      linarith
    rw [orderAgainst_less below, compare_integer_neg_eq source integer nonzero sign]
  | Positive =>
    simp only [numberNegative, Bool.false_eq_true, ↓reduceIte, one_mul]
    by_cases zero : integer = 0#u64
    · have above : ((integer.val : Nat) : ℚ) <
          significandMagnitude digits * (10 : ℚ) ^ number.exponent.val := by
        rw [zero]
        simpa using scaled
      rw [orderAgainst_greater above, compare_integer_pos_zero_eq source integer nonzero sign zero]
    · obtain ⟨eff⟩ := compare_integer_pos_spec nonzero sign zero run
      have outLength : eff.out.val.length = 20 := by
        have := eff.out.property
        scalar_tac
      obtain ⟨afterPadding, significant, valueEq⟩ :=
        written_scientific (padding := List.replicate eff.first.val 48#u8) (stop := eff.stop.val)
          eff.outVal eff.decimal eff.value eff.leading (by rw [outLength]; exact eff.stopLe)
          (fun index low high => eff.zeros index low (by rw [← outLength]; exact high)) eff.last
      simp only [List.length_replicate] at afterPadding significant valueEq
      have limitBounds := significant.magnitude_bounds
      obtain ⟨below, above⟩ := compareSignificantOctets_magnitude digits
        (eff.written.take (eff.stop.val - eff.first.val)) normalized.decimal significant.decimal
        normalized.last significant.last
      have integerValue : (integer.val : ℚ) =
          significandMagnitude (eff.written.take (eff.stop.val - eff.first.val)) *
            (10 : ℚ) ^ (eff.scale.val : Int) := by
        rw [valueEq]
        congr 2
        have := eff.total; have := eff.scaleVal; omega
      have tenPositive : (0 : ℚ) < (10 : ℚ) ^ (eff.scale.val : Int) := zpow_pos (by norm_num) _
      rw [eff.resultEq]
      set integerSignificand := significandMagnitude (eff.written.take (eff.stop.val - eff.first.val))
      by_cases less : number.exponent.val < (eff.scale.val : Int)
      · rw [ite_eq_left less, orderAgainst_less (by
          rw [integerValue]
          exact scientific_order range.2 limitBounds.1 less)]
      · rw [ite_eq_right less]
        by_cases greater : (eff.scale.val : Int) < number.exponent.val
        · rw [ite_eq_left greater, orderAgainst_greater (by
            rw [integerValue]
            exact scientific_order limitBounds.2 range.1 greater)]
        · rw [ite_eq_right greater]
          have same : number.exponent.val = (eff.scale.val : Int) := by omega
          rw [same]
          by_cases smaller : significandMagnitude digits < integerSignificand
          · rw [ite_eq_left (below.mpr smaller), orderAgainst_less (by
              rw [integerValue]
              exact mul_lt_mul_of_pos_right smaller tenPositive)]
          · rw [ite_eq_right (fun found => smaller (below.mp found))]
            by_cases larger : integerSignificand < significandMagnitude digits
            · rw [ite_eq_left (above.mpr larger), orderAgainst_greater (by
                rw [integerValue]
                exact mul_lt_mul_of_pos_right larger tenPositive)]
            · rw [ite_eq_right (fun found => larger (above.mp found)), orderAgainst_equal (by
                rw [integerValue, le_antisymm (not_lt.mp larger) (not_lt.mp smaller)])]

/-- The exact rational of a nonzero decimal built from a significand and a
scientific exponent. -/
private theorem nonzero_rational (negative : Bool) {digits : List U8} (nonempty : digits ≠ [])
    (exponent : Int) :
    (Decimal.nonzero negative (decimalDigits digits) (exponent - (digits.length - 1 : Nat))).rational =
      (if negative then -1 else 1) * (significandMagnitude digits * (10 : ℚ) ^ exponent) := by
  rw [significandMagnitude_scaled digits nonempty exponent]
  cases negative <;> simp [Decimal.rational]

/-- The translated comparison of a scanned number orders the exact value
that the scan reports against the integer. -/
private theorem compare_integer_meaning {source : Slice U8} {start : Usize} {number : lex.Number}
    {value : Decimal} (scanned : lex.scan_number source start = ok (.Ok number))
    (meaning : match number.magnitude with
      | .Zero => value = .zero
      | .Nonzero => ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
          value = .nonzero (numberNegative number.sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat)))
    (integer : U64) :
    lex.compare_integer number source integer = ok (orderAgainst value.rational integer.val) := by
  have decimal := scan_number_decimal scanned
  cases magnitude : number.magnitude with
  | Zero =>
    rw [magnitude] at meaning
    rw [meaning]
    exact compare_integer_zero source integer magnitude
  | Nonzero =>
    rw [magnitude] at meaning decimal
    obtain ⟨decimal⟩ := decimal
    obtain ⟨digits, run, valueEq⟩ := meaning
    have same : decimal.digits = digits := decimal.run.unique run
    have normalizedRun : SignificandDigits source number.point number.last number.first digits :=
      same ▸ decimal.run
    have normalized : NormalizedOctets digits := same ▸ decimal.normalized
    have nonempty : digits ≠ [] := by
      obtain ⟨_, first, _⟩ := normalized.first
      intro empty
      simp [empty] at first
    rw [valueEq, nonzero_rational _ nonempty]
    exact compare_integer_nonzero magnitude normalizedRun normalized integer

/-- `compare_number` on a scanned number: when the scan at `start` accepts a
number, the general number grammar reads its span as `value`, and the
comparison is the exact order of `value` against the integer. -/
theorem compare_number_scanned {source : Slice U8} {start : Usize} {number : lex.Number}
    {value : Decimal} (scanned : lex.scan_number source start = ok (.Ok number))
    (parsed : generalNumber (numberSpanChars source start.val number.end.val) = some value)
    (integer : U64) :
    compare_number source start integer = ok (.Ok (orderAgainst value.rational integer.val)) := by
  have span := scan_general_number_span scanned
  have meaning : match number.magnitude with
      | .Zero => value = .zero
      | .Nonzero => ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
          value = .nonzero (numberNegative number.sign) (decimalDigits digits)
            (number.exponent.val - (digits.length - 1 : Nat)) := by
    cases magnitude : number.magnitude with
    | Zero =>
      rw [magnitude] at span
      exact Option.some.inj (parsed.symm.trans span)
    | Nonzero =>
      rw [magnitude] at span
      obtain ⟨digits, run, read⟩ := span
      exact ⟨digits, run, Option.some.inj (parsed.symm.trans read)⟩
  exact compare_number_ok scanned integer (compare_integer_meaning scanned meaning integer)

/-- `compare_number source start integer` on a JSON number of the profile.
When the bytes from `start` are the lexeme of a number that the general
number grammar reads as `value`, followed by a byte that cannot continue
the number (or by the end of the source), the result is the exact order of
`value`'s rational against the integer. -/
theorem compare_number_spec (source : Slice U8) (start : Usize) (integer : U64)
    {lexeme : List Char} {value : Decimal} {tail : List U8}
    (read : generalNumber lexeme = some value)
    (wire : source.val.drop start.val = charOctets lexeme ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    compare_number source start integer = ok (.Ok (orderAgainst value.rational integer.val)) := by
  have ready := scan_general_number_ready source start lexeme tail read wire stopped noPoint noLower
    noUpper
  cases scanned : lex.scan_number source start with
  | div => simp [scanned] at ready
  | vis _ _ => simp [scanned] at ready
  | ret result =>
    rw [scanned, WP.spec_ok] at ready
    obtain ⟨number, found, gr⟩ := ready
    subst found
    exact compare_number_ok scanned integer (compare_integer_meaning scanned gr.meaning integer)

end JsonProtoSpec
