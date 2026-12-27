module

public import HttpsigProofs.Lemmas.Copy
public import HttpsigProofs.Lemmas.Lexical
public import StructuredFields.Numeric
public import FictionetProtoHttpsig.Groups.sf_serialize_emit_digits_loop0
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_digits_loop0

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private def placeDigits (n : Nat) : Nat → List Char
  | 0 => []
  | digits + 1 => Char.ofNat (48 + (n / 10 ^ digits) % 10) :: placeDigits n digits

private theorem place_digits_size (n count : Nat) : (placeDigits n count).length = count := by
  induction count <;> simp [placeDigits, *]

private theorem place_digits_snoc (n count : Nat) :
    placeDigits n (count + 1) = placeDigits (n / 10) count ++ [Char.ofNat (48 + n % 10)] := by
  induction count with
  | zero => simp [placeDigits]
  | succ count ih =>
    simp only [placeDigits, List.cons_append, ← ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [Nat.mul_comm 10]

private theorem place_digits_refines (n exponent fuel : Nat)
    (enough : exponent + 1 ≤ fuel)
    (highest : exponent = 0 ∨ 10 ^ exponent ≤ n)
    (finite : n < 10 ^ (exponent + 1)) :
    placeDigits n (exponent + 1) = StructuredFields.decimalDigits fuel n [] := by
  induction exponent generalizing n fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have digit : n < 10 := by simpa using finite
      simp [placeDigits, StructuredFields.decimalDigits, digit]
  | succ exponent ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have enoughFuel : exponent + 1 ≤ fuel := by omega
      have large : 10 ^ (exponent + 1) ≤ n := highest.resolve_left (by simp)
      have ten : 10 ≤ 10 ^ (exponent + 1) :=
        Nat.pow_le_pow_right (show 0 < (10 : Nat) by decide) (show 1 ≤ exponent + 1 by omega)
      have more : ¬ n < 10 := not_lt_of_ge (ten.trans large)
      have nextLow : 10 ^ exponent ≤ n / 10 := by
        apply (Nat.le_div_iff_mul_le (show 0 < (10 : Nat) by decide)).2
        simpa only [← Nat.pow_succ] using large
      have nextHigh : n / 10 < 10 ^ (exponent + 1) := by
        apply (Nat.div_lt_iff_lt_mul (show 0 < (10 : Nat) by decide)).2
        simpa only [← Nat.pow_succ] using finite
      rw [place_digits_snoc, StructuredFields.decimalDigits, ite_eq_right more,
        StructuredFields.decimalDigits_append, ih _ _ enoughFuel (.inr nextLow) nextHigh]

private theorem find_digit_place (n place : U64) (exponent steps : Nat)
    (position : place.val = 10 ^ exponent) (room : exponent + steps = 14)
    (highest : exponent = 0 ∨ place.val ≤ n.val) (bounded : n.val < 10 ^ 15) :
    ∃ final count, sf.serialize.emit_digits_loop0 n place = .ok final ∧
      final.val = 10 ^ count ∧ count ≤ 14 ∧
      (count = 0 ∨ 10 ^ count ≤ n.val) ∧ n.val < 10 ^ (count + 1) := by
  have positive : 0 < place.val := by rw [position]; exact Nat.pow_pos (by decide)
  obtain ⟨quotient, divided, quotientVal⟩ := returns (U64.div_spec n (Nat.ne_of_gt positive))
  have dividedVal : quotient.val = n.val / place.val := quotientVal
  by_cases advance : 10 ≤ quotient.val
  · have atLeast : place.val * 10 ≤ n.val := by
      rw [dividedVal] at advance
      have lower := (Nat.le_div_iff_mul_le positive).1 advance
      simpa only [Nat.mul_comm 10] using lower
    have newer : place.val * 10 = 10 ^ (exponent + 1) := by rw [position, Nat.pow_succ]
    have stepsPositive : 0 < steps := by
      by_contra! exhausted
      have last : exponent = 14 := by omega
      rw [newer, last] at atLeast
      omega
    have capacity : place.val * (10#u64).val ≤ U64.max := by
      have nBound : n.val ≤ U64.max := by scalar_tac
      exact atLeast.trans nBound
    obtain ⟨next, multiplied, nextValue⟩ := returns (U64.mul_spec (x := place) (y := 10#u64) capacity)
    have nextPlace : next.val = 10 ^ (exponent + 1) := nextValue.trans newer
    have nextHighest : next.val ≤ n.val := by rw [nextPlace, ← newer]; exact atLeast
    obtain ⟨final, count, run, exactPlace, countBound, leading, upper⟩ :=
      find_digit_place n next (exponent + 1) (steps - 1) nextPlace (by omega) (.inr nextHighest) bounded
    refine ⟨final, count, ?_, exactPlace, countBound, leading, upper⟩
    rw [sf.serialize.emit_digits_loop0]
    simp [divided, advance, multiplied, run]
  · have less : n.val / place.val < 10 := by omega
    have upper := (Nat.div_lt_iff_lt_mul positive).1 less
    refine ⟨place, exponent, ?_, position, by omega, ?_, ?_⟩
    · rw [sf.serialize.emit_digits_loop0]
      simp [divided, advance]
    · simpa only [position] using highest
    · simpa only [position, Nat.mul_comm 10, ← Nat.pow_succ] using upper
termination_by steps
decreasing_by omega

private def digitPlace : Nat → Nat
  | 0 => 0
  | count + 1 => 10 ^ count

private theorem digit_place_div (count : Nat) : digitPlace (count + 1) / 10 = digitPlace count := by
  cases count with
  | zero => rfl
  | succ count => simp [digitPlace, Nat.pow_succ]

/-- The bounded scalar casts and addition produce the RFC ASCII digit. -/
theorem decimal_octet (digit : U64) (bound : digit.val < 10) :
    ∃ small byte : U8, lift (UScalar.cast .U8 digit) = .ok small ∧
      (48#u8 + small) = Result.ok byte ∧
      charOf byte = Char.ofNat (48 + digit.val) := by
  obtain ⟨small, cast, value⟩ := returns (UScalar.cast_inBounds_spec .U8 digit (by scalar_tac))
  obtain ⟨byte, add, result⟩ := returns (U8.add_spec (x := 48#u8) (y := small) (by scalar_tac))
  change byte.val = 48 + small.val at result
  exact ⟨small, byte, cast, add, by simp only [charOf, result, value]⟩

private theorem write_place_digits (n : U64) (count : Nat)
    (place : U64) (writer : sf.payload.Writer) (out : Slice U8)
    (position : place.val = digitPlace count) (room : writer.at.val + count ≤ out.val.length) :
    ∃ stop encoded bytes, sf.serialize.emit_digits_loop1 writer out n place = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + count ∧ bytes.map charOf = placeDigits n.val count ∧
      OutputAt out encoded writer.at.val bytes := by
  induction count generalizing place writer out with
  | zero =>
    have stop : place = 0#u64 := by apply UScalar.eq_imp; exact position
    refine ⟨writer, out, [], ?_, by simp, rfl, ?_⟩
    · rw [sf.serialize.emit_digits_loop1]
      simp [stop]
    · simp [OutputAt]
  | succ count ih =>
    have power : place.val = 10 ^ count := position
    have nonzero : place.val ≠ 0 := by rw [power]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))
    obtain ⟨quotient, divided, quotientVal⟩ := returns (U64.div_spec n nonzero)
    obtain ⟨digit, reduced, digitVal⟩ := returns (U64.rem_spec quotient (y := 10#u64) (by decide))
    have number : digit.val = n.val / 10 ^ count % 10 := by
      change digit.val = quotient.val % 10 at digitVal
      rw [digitVal, show quotient.val = n.val / place.val from quotientVal, power]
    obtain ⟨small, byte, cast, add, octet⟩ := decimal_octet digit (by omega)
    obtain ⟨next, updated, pushed, cursor, stored⟩ := push_output writer out byte (by omega)
    obtain ⟨nextPlace, decrease, exactNext⟩ := returns (U64.div_spec place (y := 10#u64) (by decide))
    have nextPower : nextPlace.val = digitPlace count := by
      have quotient : nextPlace.val = place.val / 10 := exactNext
      rw [quotient, position, digit_place_div]
    obtain ⟨stop, encoded, bytes, rest, endAt, chars, layout⟩ :=
      ih nextPlace next updated nextPower (by rw [stored.1, cursor]; omega)
    refine ⟨stop, encoded, byte :: bytes, ?_, by omega, ?_, ?_⟩
    · rw [sf.serialize.emit_digits_loop1]
      simp [nonzero, divided, reduced, cast, add, pushed, branch_ok, decrease, rest]
    · simp [placeDigits, octet, number, chars]
    · exact outputAt_prepend _ _ _ _ _ _ stored (cursor ▸ layout)

/-- The translated decimal digit writer emits the exact RFC digits for any
    allowed nonnegative magnitude. Its two loops find the highest digit and
    write at most fifteen octets into available caller storage. -/
theorem emit_digits_refines (writer : sf.payload.Writer) (out : Slice U8) (n : U64)
    (bounded : n.val < 10 ^ 15)
    (room : writer.at.val + (StructuredFields.natDigits n.val).length ≤ out.val.length) :
    ∃ stop encoded bytes, sf.serialize.emit_digits writer out n = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + bytes.length ∧
      bytes.length ≤ 15 ∧ bytes.map charOf = StructuredFields.natDigits n.val ∧
      OutputAt out encoded writer.at.val bytes := by
  obtain ⟨place, count, found, power, countBound, leading, upper⟩ :=
    find_digit_place n 1#u64 0 14 rfl rfl (.inl rfl) bounded
  have grammar : placeDigits n.val (count + 1) = StructuredFields.natDigits n.val :=
    place_digits_refines n.val count 15 (by omega) leading upper
  have len : (StructuredFields.natDigits n.val).length = count + 1 := by
    rw [← grammar, place_digits_size]
  obtain ⟨stop, encoded, bytes, run, cursor, chars, layout⟩ :=
    write_place_digits n (count + 1) place writer out power (by simpa only [len] using room)
  have written := congrArg List.length chars
  simp only [List.length_map, place_digits_size] at written
  refine ⟨stop, encoded, bytes, ?_, by omega, by omega, chars.trans grammar, layout⟩
  simp [sf.serialize.emit_digits, found, run]

end HttpsigInterface
