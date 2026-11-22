import FictionetCodec.Groups.base64_digit
import FictionetCodec.Groups.base64_symbol

open Aeneas Aeneas.Std Result

namespace CodecMeaning.Base64

/-- The six-bit value of an octet in the RFC 4648 section 4 alphabet. -/
def digitValue (c : Nat) : Option Nat :=
  if 65 ≤ c ∧ c ≤ 90 then some (c - 65)
  else if 97 ≤ c ∧ c ≤ 122 then some (c - 97 + 26)
  else if 48 ≤ c ∧ c ≤ 57 then some (c - 48 + 52)
  else if c = 43 then some 62
  else if c = 47 then some 63
  else none

/-- The octet at a six-bit index in the RFC 4648 section 4 alphabet. -/
def symbolValue (d : Nat) : Nat :=
  if d < 26 then 65 + d
  else if d < 52 then 97 + (d - 26)
  else if d < 62 then 48 + (d - 52)
  else if d = 62 then 43
  else 47

private def byte (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

private theorem byte_val (n : Nat) : (byte n).val = n % 256 := rfl

private theorem byte_eq_iff (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private theorem plus_val : (43#8#uscalar : U8).val = 43 := rfl
private theorem slash_val : (47#8#uscalar : U8).val = 47 := rfl
private theorem lastTwo_val : (62#8#uscalar : U8).val = 62 := rfl

theorem digit_spec (c : U8) :
    fictionet_codec.base64.digit c = ok ((digitValue c.val).map byte) := by
  simp only [fictionet_codec.base64.digit, lift, bind_ok]
  unfold digitValue
  repeat' split
  all_goals try simp only [byte_eq_iff, plus_val, slash_val] at *
  all_goals
    first
    | rfl
    | (exfalso; scalar_tac)
    | (congr 2; apply UScalar.eq_of_val_eq
       simp only [core.num.U8.wrapping_sub_val_eq, core.num.U8.wrapping_add_val_eq, byte_val]
       scalar_tac)

theorem symbol_spec (c : U8) :
    fictionet_codec.base64.symbol c = ok (byte (symbolValue (c.val % 64))) := by
  simp only [fictionet_codec.base64.symbol, lift, bind_ok]
  have hv : (c &&& 63#u8).val = c.val % 64 := by
    change (c.bv &&& 63#8).toNat = c.bv.toNat % 64
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod c.val 6
  unfold symbolValue
  repeat' split
  all_goals try simp only [byte_eq_iff, lastTwo_val] at *
  all_goals
    first
    | rfl
    | (exfalso; scalar_tac)
    | (congr 1; apply UScalar.eq_of_val_eq
       simp only [core.num.U8.wrapping_sub_val_eq, core.num.U8.wrapping_add_val_eq, byte_val, hv]
       scalar_tac)

theorem digitValue_symbolValue {d : Nat} (h : d < 64) :
    digitValue (symbolValue d) = some d := by
  by_cases h₁ : d < 26
  · simp only [symbolValue, h₁, ↓reduceIte]
    unfold digitValue
    repeat' split <;> first | omega | (congr 1; omega)
  by_cases h₂ : d < 52
  · simp only [symbolValue, h₁, h₂, ↓reduceIte]
    rw [digitValue, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  by_cases h₃ : d < 62
  · simp only [symbolValue, h₁, h₂, h₃, ↓reduceIte]
    rw [digitValue, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  have hlast : d = 62 ∨ d = 63 := by omega
  rcases hlast with rfl | rfl <;> decide

/-- Encoding and decoding one digit preserves its low six bits. -/
theorem digit_symbol (c : U8) :
    (fictionet_codec.base64.symbol c >>= fictionet_codec.base64.digit) =
      ok (some (byte (c.val % 64))) := by
  change Std.bind (fictionet_codec.base64.symbol c) fictionet_codec.base64.digit = _
  rw [symbol_spec, bind_ok, digit_spec, byte_val, Nat.mod_eq_of_lt]
  · rw [digitValue_symbolValue (Nat.mod_lt _ (by decide))]
    rfl
  · have hd := Nat.mod_lt c.val (by decide : 0 < 64)
    generalize c.val % 64 = d at hd ⊢
    by_cases h₁ : d < 26
    · simp only [symbolValue, h₁, ↓reduceIte]
      omega
    by_cases h₂ : d < 52
    · simp only [symbolValue, h₁, h₂, ↓reduceIte]
      omega
    by_cases h₃ : d < 62
    · simp only [symbolValue, h₁, h₂, h₃, ↓reduceIte]
      omega
    have hlast : d = 62 ∨ d = 63 := by omega
    rcases hlast with rfl | rfl <;> decide

end CodecMeaning.Base64
