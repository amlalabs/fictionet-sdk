module

public import StructuredFields

@[expose] public section

namespace StructuredFields

/- States no RFC rule: proof helper: a suffix that can follow a Bare Item in serialized output. -/
/-- A suffix at a Bare Item boundary in the canonical field syntax. -/
def BareBoundary : List Char → Prop
  | [] => True
  | c :: _ => c = ';' ∨ c = ' ' ∨ c = ')' ∨ c = ','

theorem takeWhile_append_stop (test : Char → Bool) (body tail : List Char)
    (all : body.all test = true) (stop : (tail.head?.map test).getD false = false) :
    takeWhile test (body ++ tail) = (body, tail) := by
  induction body with
  | nil =>
    cases tail with
    | nil => rfl
    | cons c more => simpa [takeWhile] using stop
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [takeWhile, all.1, ih all.2]

private theorem digitChar (n : Nat) (bound : n < 10) :
    (Char.ofNat (48 + n)).toNat = 48 + n ∧ digits (Char.ofNat (48 + n)) = true := by
  have checked : ∀ i : Fin 10, (Char.ofNat (48 + i.val)).toNat = 48 + i.val ∧
      digits (Char.ofNat (48 + i.val)) = true := by decide +kernel
  exact checked ⟨n, bound⟩

private theorem digit_ne_sign (c : Char) (h : digits c = true) : c ≠ '-' := by
  intro eq
  subst c
  contradiction

private theorem digit_bounds (c : Char) (valid : digits c = true) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [digits, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at valid
  exact valid

private theorem digit_ascii (c : Char) (valid : digits c = true) : c.toNat < 128 := by
  have := digit_bounds c valid
  omega

private theorem number_dispatch (c : Char) (more : List Char) (numeric : c = '-' ∨ digits c = true) :
    bare (c :: more) = number (c :: more) := by
  have marker : ∀ ch : Char, ch.toNat < 48 → ch.toNat ≠ 45 → c ≠ ch := by
    intro ch low other eq
    subst ch
    rcases numeric with rfl | valid
    · exact other rfl
    · have := digit_bounds c valid
      omega
  have notQuestion : c ≠ '?' := by
    intro eq
    subst c
    have impossible : ¬('?' = '-' ∨ digits '?' = true) := by decide
    exact impossible numeric
  have notAt : c ≠ '@' := by
    intro eq
    subst c
    have impossible : ¬('@' = '-' ∨ digits '@' = true) := by decide
    exact impossible numeric
  have notColon : c ≠ ':' := by
    intro eq
    subst c
    have impossible : ¬(':' = '-' ∨ digits ':' = true) := by decide
    exact impossible numeric
  rw [bare.eq_7 c more (marker '"' (by decide) (by decide))
    (fun _ eq _ => marker '%' (by decide) (by decide) eq)
    notColon (fun _ eq _ => notQuestion eq) (fun _ eq _ => notQuestion eq) notAt]
  rcases numeric with rfl | valid <;> simp_all

private theorem all_digit_ascii (value : List Char) (valid : value.all digits = true) :
    value.all (·.toNat < 128) = true := by
  rw [List.all_eq_true] at valid ⊢
  intro c member
  exact decide_eq_true (digit_ascii c (valid c member))

private theorem numberValue_snoc (ds : List Char) (c : Char) :
    numberValue (ds ++ [c]) = numberValue ds * 10 + (c.toNat - 48) := by
  simp [numberValue, List.foldl_append]

/-- Decimal digit generation prepends the digits to its accumulator. -/
theorem decimalDigits_append (fuel n : Nat) (tail : List Char) :
    decimalDigits fuel n tail = decimalDigits fuel n [] ++ tail := by
  induction fuel generalizing n tail with
  | zero => rfl
  | succ fuel ih =>
    rw [decimalDigits, decimalDigits]
    split <;> rename_i h
    · simp
    · rw [ih, ih (n / 10) [Char.ofNat (48 + n % 10)], List.append_assoc]
      rfl

private theorem decimalDigits_valid (fuel n : Nat) (positive : 0 < fuel)
    (small : n < 10 ^ fuel) :
    let ds := decimalDigits fuel n []
    ds ≠ [] ∧ ds.length ≤ fuel ∧ ds.all digits = true ∧ numberValue ds = n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    dsimp only
    rw [decimalDigits]
    have digit := digitChar (n % 10) (Nat.mod_lt _ (by decide))
    split
    · rename_i short
      have rem : n % 10 = n := Nat.mod_eq_of_lt short
      rw [rem] at digit
      simp [digit.1, digit.2, numberValue, rem]
    · rename_i long
      rw [Nat.pow_succ] at small
      have fuelPositive : 0 < fuel := by
        cases fuel with
        | zero => simp at small; omega
        | succ => omega
      have fits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 small
      obtain ⟨_, length, chars, value⟩ := ih (n / 10) fuelPositive fits
      rw [decimalDigits_append fuel (n / 10), numberValue_snoc, value, digit.1]
      simp [chars, digit.2]
      omega

private theorem decimalDigits_extend (fuel n : Nat) (tail : List Char)
    (positive : 0 < fuel) (small : n < 10 ^ fuel) (extra : Nat) :
    decimalDigits (fuel + extra) n tail = decimalDigits fuel n tail := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.succ_add, decimalDigits, decimalDigits]
    split
    · rfl
    · rename_i long
      rw [Nat.pow_succ] at small
      have fuelPositive : 0 < fuel := by
        cases fuel with
        | zero => simp at small; omega
        | succ => omega
      exact ih (n / 10) _ fuelPositive ((Nat.div_lt_iff_lt_mul (by decide)).2 small)

private theorem digitBoundary (tail : List Char) (boundary : BareBoundary tail) :
    (tail.head?.map digits).getD false = false := by
  cases tail with
  | nil => rfl
  | cons c more =>
    rcases boundary with rfl | rfl | rfl | rfl <;> rfl

private theorem number_prefix (ds tail : List Char) (negative : Bool)
    (nonempty : ds ≠ []) (all : ds.all digits = true)
    (stop : (tail.head?.map digits).getD false = false) :
    number ((if negative then ['-'] else []) ++ ds ++ tail) =
      numberTail negative ds tail := by
  have scan := takeWhile_append_stop digits ds tail all stop
  cases ds with
  | nil => contradiction
  | cons c rest =>
    have noSign := digit_ne_sign c (List.all_eq_true.mp all c (by simp))
    simp only [List.cons_append] at scan
    cases negative with
    | false =>
      have core : numberSign (c :: (rest ++ tail)) = (false, c :: (rest ++ tail)) := by
        rw [numberSign.eq_2]
        intro more eq
        exact noSign (List.cons.inj eq).1
      simp [number, core, scan]
    | true => simp [number, numberSign, scan]

/- States no RFC rule: proof helper: the sign of an integer. -/
private def negative : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

private theorem sign_eq (n : Int) :
    (if negative n then ['-'] else []) = sign n := by cases n <;> rfl

private theorem signed_natAbs (n : Int) : signed (negative n) n.natAbs = n := by
  cases n <;> rfl

/-- RFC 9651 §§4.1.4 and 4.2.4 agree on every serialized Integer at a Bare Item boundary. -/
theorem integer_prefix_roundTrip (n : Int) (wire tail : List Char)
    (encoded : serializeInteger n = some wire) (boundary : BareBoundary tail) :
    number (wire ++ tail) = some (.integer n, tail) := by
  have bound : n.natAbs ≤ maxInteger := by
    unfold serializeInteger at encoded
    split at encoded <;> simp_all
  obtain ⟨nonempty, length, chars, value⟩ := decimalDigits_valid 15 n.natAbs (by decide)
    (by simpa [maxInteger] using Nat.lt_succ_of_le bound)
  have scan := number_prefix (natDigits n.natAbs) tail (negative n)
    nonempty chars (digitBoundary tail boundary)
  rw [sign_eq] at scan
  simp [serializeInteger, bound] at encoded
  subst wire
  change (natDigits n.natAbs).length ≤ 15 at length
  change numberValue (natDigits n.natAbs) = n.natAbs at value
  rw [scan]
  cases tail with
  | nil => simp [numberTail, length, value, bound, signed_natAbs]
  | cons c more =>
    rcases boundary with rfl | rfl | rfl | rfl <;>
      rw [numberTail.eq_2] <;> simp [length, value, bound, signed_natAbs]

private theorem decimalFraction_valid (n : Nat) :
    let ds := decimalFraction n
    1 ≤ ds.length ∧ ds.length ≤ 3 ∧ ds.all digits = true ∧
    10 ^ (3 - ds.length) * numberValue ds = n % 1000 := by
  let r := n % 1000
  have hundred := digitChar (r / 100) (by dsimp [r]; omega)
  have ten := digitChar (r / 10 % 10) (by omega)
  have unit := digitChar (r % 10) (by omega)
  let valid (ds : List Char) : Prop := 1 ≤ ds.length ∧ ds.length ≤ 3 ∧ ds.all digits = true ∧
    10 ^ (3 - ds.length) * numberValue ds = r
  change valid (decimalFraction n)
  change valid (if r % 100 = 0 then [Char.ofNat (48 + r / 100)]
    else if r % 10 = 0 then [Char.ofNat (48 + r / 100), Char.ofNat (48 + r / 10 % 10)]
    else [Char.ofNat (48 + r / 100), Char.ofNat (48 + r / 10 % 10), Char.ofNat (48 + r % 10)])
  have divDiv : r / 10 / 10 = r / 100 := Nat.div_div_eq_div_mul r 10 10
  split
  · simp [valid, numberValue, hundred.1, hundred.2]
    omega
  · split
    · simp [valid, numberValue, hundred.1, hundred.2, ten.1, ten.2]
      omega
    · simp [valid, numberValue, hundred.1, hundred.2, ten.1, ten.2, unit.1, unit.2]
      omega

/-- RFC 9651 §§4.1.5 and 4.2.4 agree on every serialized Decimal in thousandths
    at a Bare Item boundary, including negative values with a zero whole part. -/
theorem decimal_prefix_roundTrip (n : Int) (wire tail : List Char)
    (encoded : serializeDecimal n = some wire) (boundary : BareBoundary tail) :
    number (wire ++ tail) = some (.decimal n, tail) := by
  have bound : n.natAbs ≤ maxDecimal := by
    unfold serializeDecimal at encoded
    split at encoded <;> simp_all
  let whole := n.natAbs / 1000
  let frac := decimalFraction n.natAbs
  have wholeBound : whole < 10 ^ 12 := by
    simp only [maxDecimal] at bound
    dsimp [whole]
    omega
  have nonempty : natDigits whole ≠ [] := (decimalDigits_valid 15 whole (by decide)
    (by omega : whole < 10 ^ 15)).1
  have shorter := decimalDigits_valid 12 whole (by decide) wholeBound
  have length : (natDigits whole).length ≤ 12 := by
    unfold natDigits
    rw [show 15 = 12 + 3 from rfl, decimalDigits_extend 12 whole [] (by decide) wholeBound 3]
    exact shorter.2.1
  obtain ⟨lo, hi, fracChars, fracValue⟩ := decimalFraction_valid n.natAbs
  change 1 ≤ frac.length at lo
  change frac.length ≤ 3 at hi
  change frac.all digits = true at fracChars
  change 10 ^ (3 - frac.length) * numberValue frac = n.natAbs % 1000 at fracValue
  have scan := number_prefix (natDigits whole) ('.' :: frac ++ tail) (negative n)
    nonempty (decimalDigits_valid 15 whole (by decide) (by omega)).2.2.1 rfl
  rw [sign_eq] at scan
  simp [serializeDecimal, bound] at encoded
  subst wire
  simp only [List.append_assoc]
  change number (sign n ++ (natDigits whole ++ ('.' :: frac ++ tail))) = _
  rw [← List.append_assoc, scan]
  change numberTail (negative n) (natDigits whole) ('.' :: (frac ++ tail)) = _
  rw [numberTail.eq_1, takeWhile_append_stop digits frac tail fracChars
    (digitBoundary tail boundary)]
  have wholeValue : numberValue (natDigits whole) = whole :=
    (decimalDigits_valid 15 whole (by decide) (by omega)).2.2.2
  have magnitude : 1000 * whole + n.natAbs % 1000 = n.natAbs := by
    dsimp [whole]
    omega
  simp [length, lo, hi, wholeValue, fracValue, magnitude, bound, signed_natAbs]

/-- The Date marker selects the Integer grammar and preserves the signed epoch seconds. -/
theorem date_prefix_roundTrip (n : Int) (wire tail : List Char)
    (encoded : serializeBare (.date n) = some wire) (boundary : BareBoundary tail) :
    bare (wire ++ tail) = some (.date n, tail) := by
  cases written : serializeInteger n with
  | none => simp [serializeBare, written] at encoded
  | some digits =>
    simp [serializeBare, written] at encoded
    subst wire
    simp [bare, integer_prefix_roundTrip n digits tail written boundary]

private theorem serialized_number_dispatch (n : Int) (whole : Nat) (more : List Char)
    (fits : whole < 10 ^ 15) :
    bare (sign n ++ natDigits whole ++ more) = number (sign n ++ natDigits whole ++ more) := by
  obtain ⟨nonempty, _, digitOnly, _⟩ := decimalDigits_valid 15 whole (by decide) fits
  change natDigits whole ≠ [] at nonempty
  change (natDigits whole).all digits = true at digitOnly
  cases n with
  | negSucc n =>
    change bare ('-' :: (natDigits whole ++ more)) = _
    exact number_dispatch '-' _ (.inl rfl)
  | ofNat n =>
    cases raw : natDigits whole with
    | nil => contradiction
    | cons c rest =>
      rw [raw] at digitOnly
      simp only [List.all_cons, Bool.and_eq_true] at digitOnly
      simpa [sign, raw] using number_dispatch c (rest ++ more) (.inr digitOnly.1)

theorem integer_bare_roundTrip (n : Int) (wire tail : List Char)
    (encoded : serializeBare (.integer n) = some wire) (boundary : BareBoundary tail) :
    bare (wire ++ tail) = some (.integer n, tail) := by
  have read := integer_prefix_roundTrip n wire tail encoded boundary
  change serializeInteger n = some wire at encoded
  unfold serializeInteger at encoded
  split at encoded
  · rename_i fits
    injection encoded with wireEq
    subst wire
    simp only [maxInteger] at fits
    rw [serialized_number_dispatch n n.natAbs tail (by omega)]
    exact read
  · contradiction

theorem decimal_bare_roundTrip (n : Int) (wire tail : List Char)
    (encoded : serializeBare (.decimal n) = some wire) (boundary : BareBoundary tail) :
    bare (wire ++ tail) = some (.decimal n, tail) := by
  have read := decimal_prefix_roundTrip n wire tail encoded boundary
  change serializeDecimal n = some wire at encoded
  unfold serializeDecimal at encoded
  split at encoded
  · rename_i fits
    injection encoded with wireEq
    subst wire
    simp only [maxDecimal] at fits
    simp only [List.append_assoc] at read ⊢
    have small : n.natAbs / 1000 < 10 ^ 15 := by omega
    rw [← List.append_assoc, serialized_number_dispatch n (n.natAbs / 1000) _ small,
      List.append_assoc]
    exact read
  · contradiction

private theorem sign_ascii (n : Int) : (sign n).all (·.toNat < 128) = true := by
  cases n <;> rfl

theorem serializeInteger_ascii (n : Int) (wire : List Char)
    (encoded : serializeInteger n = some wire) : wire.all (·.toNat < 128) = true := by
  unfold serializeInteger at encoded
  split at encoded
  · rename_i fits
    injection encoded with eq
    subst wire
    simp only [maxInteger] at fits
    have digitsOnly := (decimalDigits_valid 15 n.natAbs (by decide) (by omega)).2.2.1
    simp only [List.all_append, sign_ascii, Bool.true_and]
    exact all_digit_ascii _ digitsOnly
  · contradiction

theorem serializeDecimal_ascii (n : Int) (wire : List Char)
    (encoded : serializeDecimal n = some wire) : wire.all (·.toNat < 128) = true := by
  unfold serializeDecimal at encoded
  split at encoded
  · rename_i fits
    injection encoded with eq
    subst wire
    simp only [maxDecimal] at fits
    have whole := (decimalDigits_valid 15 (n.natAbs / 1000) (by decide) (by omega)).2.2.1
    have frac := (decimalFraction_valid n.natAbs).2.2.1
    have wholeAscii : (natDigits (n.natAbs / 1000)).all (·.toNat < 128) = true :=
      all_digit_ascii _ whole
    have fracAscii := all_digit_ascii _ frac
    simp only [List.all_append, sign_ascii, wholeAscii, fracAscii, Bool.true_and, Bool.and_true]
    rfl
  · contradiction

end StructuredFields
