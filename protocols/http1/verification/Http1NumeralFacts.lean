import Http1Shared

/-! # Numerals: spec-only facts

The digit classes and values the numeral reader works with, over the octets
the translation sees, and their agreement with the specs: a decimal numeral
with the shared `HttpSemantics.decimal` (RFC 9110 section 8.6), a
hexadecimal one with `Http1Spec`'s `1*HEXDIG` and `hexValue` (RFC 9112
section 7.1). Imports no translation. -/

open Aeneas.Std

namespace Http1NumeralFacts

/-- Whether `x` is a digit of `base`: DIGIT for 10, and for 16 also the
letters A-F in either case (RFC 5234 2.3 and B.1). -/
def isDigitOf (base : Nat) (x : U8) : Bool :=
  (48 ≤ x.val && x.val ≤ 57) ||
    (base == 16 && ((65 ≤ x.val && x.val ≤ 70) || (97 ≤ x.val && x.val ≤ 102)))

/-- The value of a digit. -/
def valueOf (x : U8) : Nat :=
  if x.val ≤ 57 then x.val - 48 else if x.val ≤ 70 then x.val - 55 else x.val - 87

/-- The value of the digits `ds` of `base` read after the value `v`. -/
def fold (base : Nat) (v : Nat) (ds : List U8) : Nat :=
  ds.foldl (fun n x => base * n + valueOf x) v

theorem fold_nil (base v : Nat) : fold base v [] = v := rfl

theorem fold_cons (base v : Nat) (x : U8) (ds : List U8) :
    fold base v (x :: ds) = fold base (base * v + valueOf x) ds := rfl

theorem fold_append (base v : Nat) (a b : List U8) :
    fold base v (a ++ b) = fold base (fold base v a) b := by
  simp [fold, List.foldl_append]

/-! ## Decimal: the shared meaning -/

theorem digit_decimal (x : U8) : HttpSemantics.digit x = isDigitOf 10 x := by
  simp [HttpSemantics.digit, isDigitOf]

theorem fold_decimal (bs : List U8) (v : Nat) (h : bs.all (isDigitOf 10) = true) :
    bs.foldl (fun n b => 10 * n + (b.val - 48)) v = fold 10 v bs := by
  induction bs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hx : valueOf x = x.val - 48 := by
      have := h.1
      simp only [isDigitOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      unfold valueOf
      split <;> omega
    rw [List.foldl_cons, fold_cons, ← hx]
    exact ih _ h.2

/-- RFC 9110 8.6: the shared decimal meaning of a run of octets is the
reader's value exactly when the run is a nonempty sequence of digits. -/
theorem decimal_iff (bs : List U8) (n : Nat) :
    HttpSemantics.decimal bs = some n ↔
      bs ≠ [] ∧ bs.all (isDigitOf 10) = true ∧ n = fold 10 0 bs := by
  have hall : bs.all HttpSemantics.digit = bs.all (isDigitOf 10) := by
    simp [List.all_eq, digit_decimal]
  unfold HttpSemantics.decimal
  rw [hall]
  by_cases hd : bs.all (isDigitOf 10) = true
  · rw [fold_decimal bs 0 hd]
    cases bs with
    | nil => simp
    | cons x xs => simp [hd, eq_comm]
  · simp [hd]

/-! ## Hexadecimal: the HTTP/1 chunk-size grammar -/

open Http1Spec

theorem hexdig_octet (x : UInt8) : isDigitOf 16 (Shared.octet x) = isHexdig x := by
  rw [Bool.eq_iff_iff]
  simp only [isDigitOf, Shared.octet_value, isHexdig, isDigit, UInt8.le_iff_toNat_le,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, true_and,
    UInt8.reduceToNat]
  omega

theorem value_octet (x : UInt8) (h : isHexdig x = true) :
    valueOf (Shared.octet x) = hexDigitVal x := by
  simp only [isHexdig, isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h
  simp only [valueOf, Shared.octet_value, hexDigitVal, isDigit, UInt8.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq, UInt8.reduceToNat]
  split_ifs <;> omega

theorem fold_hex (s : List UInt8) (v : Nat) (h : s.all isHexdig = true) :
    fold 16 v (Shared.bytes s) = s.foldl (fun acc x => acc * 16 + hexDigitVal x) v := by
  induction s generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Shared.bytes, List.map_cons] at ih ⊢
    rw [fold_cons, List.foldl_cons, value_octet x h.1, Nat.mul_comm 16]
    exact ih _ h.2

theorem hexdigs_iff (s : List UInt8) : repMin 1 HEXDIG s ↔ s ≠ [] ∧ s.all isHexdig = true := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨?_, rep_oneOf_all isHexdig n s h⟩
    intro he
    subst s
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, rest, he, ⟨b, rfl, _⟩, _⟩ := h
      cases he
  · rintro ⟨hne, hd⟩
    exact repMin1_oneOf isHexdig s hne hd

theorem all_hex_octets (s : List UInt8) :
    (Shared.bytes s).all (isDigitOf 16) = s.all isHexdig := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hc : Shared.bytes (x :: xs) = Shared.octet x :: Shared.bytes xs := rfl
    rw [hc, List.all_cons, List.all_cons, hexdig_octet, ih]

theorem takeWhile_hex (s : List UInt8) :
    (Shared.bytes s).takeWhile (isDigitOf 16) = Shared.bytes (s.takeWhile isHexdig) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hc : Shared.bytes (x :: xs) = Shared.octet x :: Shared.bytes xs := rfl
    rw [hc, List.takeWhile_cons, List.takeWhile_cons, hexdig_octet]
    cases isHexdig x
    · rfl
    · simp only [↓reduceIte, ih]
      rfl

#print axioms decimal_iff
#print axioms fold_hex
#print axioms hexdigs_iff
#print axioms takeWhile_hex

end Http1NumeralFacts
