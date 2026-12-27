module

public import JsonProofs.Lemmas.EncoderWriter
public import JsonProofs.Lemmas.Render
public import JsonProofs.Effect.Lex.NumberEmit
import all JsonProofs.Lemmas.Render
import all Init.Data.Repr

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

theorem ascii_digit (digit : Nat) (fits : digit < 10) :
    String.utf8EncodeChar digit.digitChar = [UInt8.ofNat (48 + digit)] := by
  have values : digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨
      digit = 5 ∨ digit = 6 ∨ digit = 7 ∨ digit = 8 ∨ digit = 9 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem exponentDigits_agree (magnitude : Nat) (fits : magnitude < 1000) :
    (exponentDigits magnitude (exponentWidth magnitude)).map (fun byte => UInt8.ofNat byte.val) =
      (Nat.toDigits 10 magnitude).flatMap String.utf8EncodeChar := by
  have byte (digit : Nat) (valid : digit < 10) :
      UInt8.ofNat (decimalByte digit).val = UInt8.ofNat (48 + digit) := by
    rw [decimalByte_value _ (by omega)]
    rfl
  by_cases hundreds : 100 ≤ magnitude
  · have width : exponentWidth magnitude = 3 := by simp [exponentWidth, hundreds]
    rw [width, Nat.toDigits_of_base_le (by decide) (by omega),
      Nat.toDigits_of_base_le (by decide) (by omega), Nat.toDigits_of_lt_base (by omega)]
    have i100 : (10 : Int) ^ 2 = 100 := by decide
    have i10 : (10 : Int) ^ 1 = 10 := by decide
    have div100 : (magnitude : Int) / 100 = ((magnitude / 100 : Nat) : Int) := rfl
    have rem100 : (magnitude : Int) % 100 = ((magnitude % 100 : Nat) : Int) := rfl
    have div10 (n : Nat) : (n : Int) / 10 = ((n / 10 : Nat) : Int) := rfl
    have rem10 (n : Nat) : (n : Int) % 10 = ((n % 10 : Nat) : Int) := rfl
    simp only [exponentDigits, i100, i10, pow_zero, Int.ediv_one, List.map_cons,
      List.map_nil, div100, rem100, div10, rem10]
    have head : magnitude / 10 / 10 = magnitude / 100 := by omega
    have middle : magnitude / 10 % 10 = magnitude % 100 / 10 := by omega
    have tail : magnitude % 100 % 10 = magnitude % 10 := by omega
    simp only [head, middle, tail, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ascii_digit _ (by omega : magnitude / 100 < 10),
      ascii_digit _ (by omega : magnitude % 100 / 10 < 10), ascii_digit _ (by omega : magnitude % 10 < 10),
      byte _ (by omega : magnitude / 100 < 10), byte _ (by omega : magnitude % 100 / 10 < 10),
      byte _ (by omega : magnitude % 10 < 10)]
    rfl
  · by_cases tens : 10 ≤ magnitude
    · have width : exponentWidth magnitude = 2 := by simp [exponentWidth, hundreds, tens]
      rw [width, Nat.toDigits_of_base_le (by decide) tens, Nat.toDigits_of_lt_base (by omega)]
      have i10 : (10 : Int) ^ 1 = 10 := by decide
      have div10 : (magnitude : Int) / 10 = ((magnitude / 10 : Nat) : Int) := rfl
      have rem10 : (magnitude : Int) % 10 = ((magnitude % 10 : Nat) : Int) := rfl
      simp only [exponentDigits, i10, pow_zero, Int.ediv_one, List.map_cons,
        List.map_nil, div10, rem10, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ascii_digit _ (by omega : magnitude / 10 < 10),
        ascii_digit _ (by omega : magnitude % 10 < 10), byte _ (by omega : magnitude / 10 < 10),
        byte _ (by omega : magnitude % 10 < 10)]
      rfl
    · have width : exponentWidth magnitude = 1 := by simp [exponentWidth, hundreds, tens]
      rw [width, Nat.toDigits_of_lt_base (by omega)]
      simp (disch := omega) [exponentDigits, ascii_digit, byte]

private theorem exponentBytes_chars (exponent : Int) (lower : -1000 < exponent) (upper : exponent < 1000) :
    (exponentBytes exponent).map (fun byte => UInt8.ofNat byte.val) =
      (renderExponent exponent).flatMap String.utf8EncodeChar := by
  cases exponent with
  | ofNat magnitude =>
    cases magnitude with
    | zero => rfl
    | succ magnitude =>
      change ((magnitude + 1 : Nat) : Int) < 1000 at upper
      have fits : magnitude + 1 < 1000 := by omega
      have positive : 0 < ((magnitude + 1 : Nat) : Int) := by omega
      have nonzero : Int.ofNat (magnitude + 1) ≠ 0 := ne_of_gt positive
      have nonnegative : ¬ Int.ofNat (magnitude + 1) < 0 := not_lt_of_ge positive.le
      rw [exponentBytes, ite_eq_right nonzero, ite_eq_right nonnegative, renderExponent] <;> try omega
      have agrees := exponentDigits_agree (magnitude + 1) fits
      exact congrArg (101 :: ·) agrees
  | negSucc magnitude =>
    have fits : magnitude + 1 < 1000 := by omega
    have opposite : -Int.negSucc magnitude = (magnitude + 1 : Nat) := by omega
    rw [exponentBytes, ite_eq_right (by omega), ite_eq_left (by omega), opposite, renderExponent]
    exact congrArg (fun digits => 101 :: 45 :: digits) (exponentDigits_agree (magnitude + 1) fits)

end JsonProtoSpec.Runtime
