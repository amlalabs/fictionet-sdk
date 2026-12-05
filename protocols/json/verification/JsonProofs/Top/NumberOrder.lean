module

public import JsonProofs.Lemmas.NumberBridge
public import JsonProofs.Lemmas.GeneralNumberNormalization
public import JsonProofs.Lemmas.GeneralNumberReadiness
public import JsonProofs.Lemmas.ParserReads
public import FictionetProtoJson.Groups.lex_write_digits_loop
public import FictionetProtoJson.Groups.lex_significant_end_loop
public import FictionetProtoJson.Groups.Order
public import FictionetProtoJson.Groups.compare_number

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

/-- The translated digit writer stores the decimal digits of its argument
before the cursor, most significant first, and leaves the rest of the
array as it was. A positive argument has a nonzero leading digit. -/
theorem write_digits_loop_spec (rest : U64) (digits : Array U8 20#usize) (cursor : Usize)
    (room : rest.val < 10 ^ cursor.val) (bound : cursor.val ≤ 20) :
    WP.spec (lex.write_digits_loop rest digits cursor) (fun result =>
      ∃ written : List U8, result.1.val + written.length = cursor.val ∧
        result.2.val = digits.val.take result.1.val ++ written ++ digits.val.drop cursor.val ∧
        (∀ digit ∈ written, 48 ≤ digit.val ∧ digit.val ≤ 57) ∧
        decimalDigits written = rest.val ∧
        (0 < rest.val → ∃ digit, written.head? = some digit ∧ 48 < digit.val) ∧
        (rest.val = 0 → written = [])) := by
  induction rank : rest.val using Nat.strong_induction_on generalizing rest digits cursor with
  | h remaining ih =>
    rw [lex.write_digits_loop]
    by_cases positive : rest > 0#u64
    · rw [ite_eq_left positive]
      have restPositive : 0 < rest.val := by scalar_tac
      have cursorPositive : 0 < cursor.val := by
        rcases Nat.eq_zero_or_pos cursor.val with zero | pos
        · rw [zero] at room
          omega
        · exact pos
      apply WP.spec_bind (UScalar.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      intro slot slotSpec
      have slotVal : slot.val + 1 = cursor.val := by
        have := slotSpec.1
        scalar_tac
      apply WP.spec_bind (UScalar.rem_spec rest (y := 10#u64) (by decide))
      intro low lowSpec
      have lowVal : low.val = rest.val % 10 := lowSpec
      have lowSmall : rest.val % 10 < 10 := Nat.mod_lt _ (by decide)
      have narrow : (UScalar.cast .U8 low).val = rest.val % 10 := by
        rw [UScalar.cast_val_eq, lowVal]
        have width : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        exact Nat.mod_eq_of_lt (by omega)
      simp only [lift, bind_ok]
      apply WP.spec_bind (UScalar.add_spec (x := 48#u8) (y := UScalar.cast .U8 low) (by
        rw [narrow]
        scalar_tac))
      intro digit digitSpec
      have digitVal : digit.val = 48 + rest.val % 10 := by
        rw [digitSpec, narrow]
        rfl
      apply WP.spec_bind (Array.update_spec digits slot digit (by scalar_tac))
      intro updated updatedSpec
      obtain ⟨quotient, quotientRun, quotientVal⟩ := UScalar.div_spec rest (y := 10#u64) (by decide)
      have quotientNat : quotient.val = rest.val / 10 := quotientVal
      rw [quotientRun, bind_ok]
      have smaller : quotient.val < remaining := by omega
      have quotientRoom : quotient.val < 10 ^ slot.val := by
        rw [← slotVal, pow_succ] at room
        rw [quotientNat]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact room)
      apply WP.spec_mono (ih _ smaller quotient updated slot quotientRoom (by omega) rfl)
      rintro ⟨first, out⟩ ⟨written, length, shape, decimal, value, leading, finished⟩
      have firstLe : first.val ≤ slot.val := by
        change first.val + written.length = slot.val at length
        omega
      have slotInside : slot.val < digits.val.length := by
        have := digits.property
        scalar_tac
      have updatedVal : updated.val = digits.val.take slot.val ++ digit :: digits.val.drop cursor.val := by
        rw [updatedSpec, Array.set_val_eq]
        rw [List.set_eq_take_append_cons_drop, ite_eq_left slotInside, slotVal]
      have keptPrefix : updated.val.take first.val = digits.val.take first.val := by
        rw [updatedVal, List.take_append_of_le_length (by simp; omega), List.take_take,
          Nat.min_eq_left firstLe]
      have keptSuffix : updated.val.drop slot.val = digit :: digits.val.drop cursor.val := by
        rw [updatedVal, List.drop_append_of_le_length (by simp; omega)]
        have exact : (digits.val.take slot.val).drop slot.val = [] := by
          apply List.drop_eq_nil_of_le
          simp
        rw [exact, List.nil_append]
      refine ⟨written ++ [digit], ?_, ?_, ?_, ?_, ?_, fun none => absurd none (by omega)⟩
      · change first.val + (written ++ [digit]).length = cursor.val
        change first.val + written.length = slot.val at length
        simp
        omega
      · change out.val = digits.val.take first.val ++ (written ++ [digit]) ++ digits.val.drop cursor.val
        change out.val = updated.val.take first.val ++ written ++ updated.val.drop slot.val at shape
        rw [shape, keptPrefix, keptSuffix]
        simp
      · intro octet member
        rcases List.mem_append.mp member with earlier | last
        · exact decimal octet earlier
        · have same : octet = digit := by simpa using last
          rw [same, digitVal]
          omega
      · rw [decimalDigits_append_digit, value, quotientNat, digitVal]
        omega
      · intro _
        by_cases more : 0 < quotient.val
        · obtain ⟨head, isHead, nonzero⟩ := leading more
          refine ⟨head, ?_, nonzero⟩
          cases written with
          | nil => simp at isHead
          | cons first rest => simpa using isHead
        · have none : quotient.val = 0 := by omega
          have empty : written = [] := finished none
          subst empty
          refine ⟨digit, by simp, ?_⟩
          rw [digitVal]
          have small : rest.val < 10 := by omega
          have : rest.val % 10 = rest.val := Nat.mod_eq_of_lt small
          omega
    · rw [ite_eq_right positive]
      have zero : rest.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨[], by simp, by simp, by simp, by simp [decimalDigits, ← rank, zero], by omega, fun _ => rfl⟩

/-- The translated backward scan stops just after the last digit before
the cursor that is not `0`. -/
theorem significant_end_loop_spec (digits : Array U8 20#usize) (cursor : Usize)
    (bound : cursor.val ≤ 20) :
    WP.spec (lex.significant_end_loop digits cursor) (fun stop =>
      stop.val ≤ cursor.val ∧
      (∀ index, stop.val ≤ index → index < cursor.val → digits.val[index]? = some 48#u8) ∧
      (0 < stop.val → ∃ digit, digits.val[stop.val - 1]? = some digit ∧ digit ≠ 48#u8)) := by
  induction rank : cursor.val using Nat.strong_induction_on generalizing cursor with
  | h remaining ih =>
    rw [lex.significant_end_loop]
    by_cases positive : cursor > 0#usize
    · rw [ite_eq_left positive]
      have cursorPositive : 0 < cursor.val := by scalar_tac
      apply WP.spec_bind (UScalar.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      intro slot slotSpec
      have slotVal : slot.val + 1 = cursor.val := by
        have := slotSpec.1
        scalar_tac
      have inside : slot.val < digits.val.length := by
        have := digits.property
        scalar_tac
      apply WP.spec_bind (Array.index_usize_spec digits slot (by scalar_tac))
      intro digit read
      have located : digits.val[slot.val]? = some digit := by
        rw [List.getElem?_eq_getElem inside, read]
      by_cases nonzero : digit = 48#u8
      · have same : (digit != 48#u8) = false := by simp [nonzero]
        simp only [same, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (ih _ (by omega) slot (by omega) rfl)
        rintro stop ⟨below, zeros, last⟩
        refine ⟨by omega, ?_, last⟩
        intro index low high
        by_cases here : index = slot.val
        · rw [here, located, nonzero]
        · exact zeros index low (by omega)
      · have differs : (digit != 48#u8) = true := by simp [nonzero]
        simp only [differs, ↓reduceIte, WP.spec_ok]
        refine ⟨by omega, fun index low high => absurd high (by omega), fun _ => ⟨digit, ?_, nonzero⟩⟩
        rw [← slotVal, Nat.add_sub_cancel]
        exact located
    · rw [ite_eq_right positive]
      have zero : cursor.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, fun index low high => absurd high (by omega), fun pos => absurd pos (by omega)⟩

private theorem SignificandDigits.cons_inv {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (inside : cursor.val ≤ last.val) :
    ∃ (slot following : Usize) (octet : U8) (rest : List U8), digits = octet :: rest ∧
      slot.val = cursor.val + (if cursor = point then 1 else 0) ∧
      source.val[slot.val]? = some octet ∧ following.val = slot.val + 1 ∧
      SignificandDigits source point last following rest := by
  cases run with
  | exhausted past => omega
  | digit _ located read advance tail => exact ⟨_, _, _, _, rfl, located, read, advance, tail⟩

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
    obtain ⟨slot', following', octet', rest, rfl, located', read', advance', tail'⟩ :=
      second.cons_inv inside
    have sameSlot : slot' = slot := UScalar.eq_of_val_eq (located'.trans located.symm)
    subst sameSlot
    have sameOctet : octet' = octet := Option.some.inj (read'.symm.trans read)
    have sameFollowing : following' = following := UScalar.eq_of_val_eq (advance'.trans advance.symm)
    subst sameOctet sameFollowing
    rw [ih tail']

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
    refine ⟨fun digit member => decimal digit (List.mem_of_mem_take member),
      ⟨head, ?_, headNonzero⟩, ?_⟩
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
  by_cases none : integer = 0#u64
  · have same : orderAgainst 0 integer.val = .Equal := orderAgainst_equal (by rw [none]; simp)
    rw [same]
    simp [lex.compare_integer, zero, none]
  · have positive : (0 : ℚ) < (integer.val : ℚ) := by
      have nonzero : integer.val ≠ 0 := fun equal => none (UScalar.eq_of_val_eq equal)
      exact_mod_cast Nat.pos_of_ne_zero nonzero
    rw [orderAgainst_less positive]
    simp [lex.compare_integer, zero, none]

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
    rw [orderAgainst_less below]
    simp [lex.compare_integer, nonzero, sign]
  | Positive =>
    simp only [numberNegative, Bool.false_eq_true, ↓reduceIte, one_mul]
    by_cases zero : integer = 0#u64
    · have above : ((integer.val : Nat) : ℚ) <
          significandMagnitude digits * (10 : ℚ) ^ number.exponent.val := by
        rw [zero]
        simpa using scaled
      rw [orderAgainst_greater above]
      simp [lex.compare_integer, nonzero, sign, zero]
    · have positive : 0 < integer.val := by
        have nonzeroValue : integer.val ≠ 0 := fun equal => zero (UScalar.eq_of_val_eq equal)
        omega
      have fits : integer.val < 10 ^ (20#usize : Usize).val := by
        have top : integer.val ≤ U64.max := by scalar_tac
        have twenty : (20#usize : Usize).val = 20 := by scalar_tac
        rw [twenty]
        scalar_tac
      obtain ⟨⟨first, out⟩, writeRun, written, total, shape, decimal, value, leading, _⟩ :=
        ok_value (write_digits_loop_spec integer (Array.repeat 20#usize 48#u8) 20#usize fits
          (by scalar_tac))
      obtain ⟨stop, endRun, stopLe, zeros, last⟩ :=
        ok_value (significant_end_loop_spec out 20#usize (by scalar_tac))
      have twenty : (20#usize : Usize).val = 20 := by scalar_tac
      have total' : first.val + written.length = 20 := by simpa [twenty] using total
      have outLength : out.val.length = 20 := by
        have := out.property
        scalar_tac
      have outVal : out.val = List.replicate first.val 48#u8 ++ written := by
        have shape' : out.val = (Array.repeat 20#usize 48#u8).val.take first.val ++ written ++
            (Array.repeat 20#usize 48#u8).val.drop (20#usize : Usize).val := shape
        rw [shape', Array.repeat_val, twenty, List.take_replicate, List.drop_replicate,
          Nat.min_eq_left (by omega)]
        simp
      obtain ⟨afterPadding, significant, valueEq⟩ :=
        written_scientific (padding := List.replicate first.val 48#u8) (stop := stop.val) outVal
          decimal value (leading positive) (by rw [outLength]; simpa [twenty] using stopLe)
          (fun index low high => zeros index low (by rw [twenty]; omega)) last
      simp only [List.length_replicate] at afterPadding significant valueEq
      have limitBounds := significant.magnitude_bounds
      obtain ⟨scale, scaleRun, scaleSpec⟩ :=
        ok_value (UScalar.sub_spec (x := 19#usize) (y := first) (by scalar_tac))
      have scaleVal : scale.val = 19 - first.val := by
        have := scaleSpec.1
        scalar_tac
      have exponentVal : (UScalar.hcast .I16 scale).val = (scale.val : Int) := by
        have spec := UScalar.hcast_inBounds_spec .I16 scale (by scalar_tac)
        simpa [lift] using spec
      obtain ⟨limit, limitRun, limitVal, _⟩ := ok_value
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨first, stop⟩ out.to_slice
          (by scalar_tac) (by scalar_tac))
      have limitDigits : limit.val = written.take (stop.val - first.val) := by
        rw [limitVal, Array.val_to_slice, outVal]
        simp [List.slice]
      have compared := compare_significands_refines (source := source) (limit := limit)
        (mantissa := ⟨number.first, number.last, number.point, number.«end»⟩) run
      rw [limitDigits] at compared
      obtain ⟨below, above⟩ := compareSignificantOctets_magnitude digits
        (written.take (stop.val - first.val)) normalized.decimal significant.decimal
        normalized.last significant.last
      have integerValue : (integer.val : ℚ) =
          significandMagnitude (written.take (stop.val - first.val)) *
            (10 : ℚ) ^ (scale.val : Int) := by
        rw [valueEq]
        congr 2
        omega
      have tenPositive : (0 : ℚ) < (10 : ℚ) ^ (scale.val : Int) := zpow_pos (by norm_num) _
      simp only [lex.compare_integer, nonzero, sign, zero, bind_ok, ↓reduceIte, Bool.false_eq_true,
        lex.write_digits, writeRun]
      simp only [uncurry_apply_pair]
      simp only [lex.significant_end, endRun, scaleRun, bind_ok, lift, IScalar.lt_equiv, exponentVal,
        core.array.Array.index, core.ops.index.IndexSlice,
        Slice.index_SliceIndexRangeUsizeSliceInst, limitRun, compared]
      have zeroVal : (0#i8 : I8).val = 0 := rfl
      rw [zeroVal]
      set integerSignificand := significandMagnitude (written.take (stop.val - first.val))
      by_cases less : number.exponent.val < (scale.val : Int)
      · rw [ite_eq_left less, orderAgainst_less (by
          rw [integerValue]
          exact scientific_order range.2 limitBounds.1 less)]
      · rw [ite_eq_right less]
        by_cases greater : (scale.val : Int) < number.exponent.val
        · rw [ite_eq_left greater, orderAgainst_greater (by
            rw [integerValue]
            exact scientific_order limitBounds.2 range.1 greater)]
        · rw [ite_eq_right greater]
          have same : number.exponent.val = (scale.val : Int) := by omega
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
    obtain ⟨digits, run, valueEq⟩ := meaning
    obtain ⟨normalizedDigits, normalizedRun, _, _, _, _, normalized, _⟩ := decimal
    have same : normalizedDigits = digits := normalizedRun.unique run
    subst same
    have nonempty : normalizedDigits ≠ [] := by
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
  simp only [compare_number, scanned, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    compare_integer_meaning scanned meaning integer]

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
  obtain ⟨result, scanned, number, found, _, meaning⟩ :=
    ok_value (scan_general_number_ready source start lexeme tail read wire stopped noPoint noLower
      noUpper)
  subst found
  simp only [compare_number, scanned, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    compare_integer_meaning scanned meaning integer]

end JsonProtoSpec
