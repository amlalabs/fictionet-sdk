import Ipv6Walk

/-! # Octet and slice facts for the chain and tail checks of `ipv6::encode`

Shared lemmas about big-endian words, `natBytes` and slices of the octets a
packet holds, used by `Ipv6EncodeTail` and `Ipv6EncodeChain`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6EncodeWords

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- `if c then a else b` is `a` when `c` holds. -/
theorem ite_yes {α : Type} {c : Prop} {_ : Decidable c} (a b : α) (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

/-- `if c then a else b` is `b` when `c` fails. -/
theorem ite_no {α : Type} {c : Prop} {_ : Decidable c} (a b : α) (h : ¬ c) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

/-! ## Octets, and the octets after a position -/

theorem byteAt_drop (b : Bytes) (k i : Nat) : byteAt (b.drop k) i = byteAt b (k + i) := by
  simp [byteAt, List.getElem?_drop]

theorem be16_drop (b : Bytes) (k i : Nat) : be16 (b.drop k) i = be16 b (k + i) := by
  simp only [Ipv6Walk.be16_eq, byteAt_drop, Nat.add_assoc]

theorem be32_drop (b : Bytes) (k i : Nat) : be32 (b.drop k) i = be32 b (k + i) := by
  simp only [Ipv6Walk.be32_eq, byteAt_drop, Nat.add_assoc]

theorem be16_lt (b : Bytes) (i : Nat) : be16 b i < 2 ^ 16 := by
  rw [Ipv6Walk.be16_eq]
  have := Ipv6Walk.byteAt_lt b i
  have := Ipv6Walk.byteAt_lt b (i + 1)
  norm_num
  omega

theorem be32_lt (b : Bytes) (i : Nat) : be32 b i < 2 ^ 32 := by
  rw [Ipv6Walk.be32_eq]
  have := Ipv6Walk.byteAt_lt b i
  have := Ipv6Walk.byteAt_lt b (i + 1)
  have := Ipv6Walk.byteAt_lt b (i + 2)
  have := Ipv6Walk.byteAt_lt b (i + 3)
  norm_num
  omega

/-- The `Usize` value survives the cast to `U64`. -/
theorem cast_usize_u64 (k : Usize) : (UScalar.cast .U64 k).val = k.val := by
  have hk := k.hBounds
  have hn : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have h2 : k.val < 2 ^ 64 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hn)
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt h2

/-! ## Words, slices and `natBytes` -/

/-- The four big-endian octets of a number, as the spec's `natBytes` writes them. -/
theorem natBytes_four (x a0 a1 a2 a3 : Nat) (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (h3 : a3 < 256) (hx : x = ((a0 * 256 + a1) * 256 + a2) * 256 + a3) :
    natBytes 4 x = [UInt8.ofNat a0, UInt8.ofNat a1, UInt8.ofNat a2, UInt8.ofNat a3] := by
  subst hx
  have e0 : (((a0 * 256 + a1) * 256 + a2) * 256 + a3) / 16777216 % 256 = a0 := by omega
  have e1 : (((a0 * 256 + a1) * 256 + a2) * 256 + a3) / 65536 % 256 = a1 := by omega
  have e2 : (((a0 * 256 + a1) * 256 + a2) * 256 + a3) / 256 % 256 = a2 := by omega
  have e3 : (((a0 * 256 + a1) * 256 + a2) * 256 + a3) % 256 = a3 := by omega
  simp [natBytes, List.range_succ, e0, e1, e2, e3]

/-- The four octets at `i` of `b`, as `slice` takes them and `byteAt` reads them. -/
theorem slice_four (b : Bytes) (i : Nat) (h : i + 4 ≤ b.length) :
    ∃ c0 c1 c2 c3 : UInt8, slice b i 4 = [c0, c1, c2, c3] ∧ byteAt b i = c0.toNat ∧
      byteAt b (i + 1) = c1.toNat ∧ byteAt b (i + 2) = c2.toNat ∧ byteAt b (i + 3) = c3.toNat := by
  have hl : 4 ≤ (b.drop i).length := by simp; omega
  have key : ∀ l : Bytes, 4 ≤ l.length → ∃ c0 c1 c2 c3 rest, l = c0 :: c1 :: c2 :: c3 :: rest := by
    intro l hl
    match l, hl with
    | [], hl => simp at hl
    | [_], hl => simp at hl
    | [_, _], hl => simp at hl
    | [_, _, _], hl => simp at hl
    | c0 :: c1 :: c2 :: c3 :: rest, _ => exact ⟨c0, c1, c2, c3, rest, rfl⟩
  obtain ⟨c0, c1, c2, c3, rest, hd⟩ := key _ hl
  refine ⟨c0, c1, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
  · simp [slice, hd]
  · have e := byteAt_drop b i 0
    rw [hd, Nat.add_zero] at e
    rw [← e]
    simp [byteAt]
  · have e := byteAt_drop b i 1
    rw [hd] at e
    rw [← e]
    simp [byteAt]
  · have e := byteAt_drop b i 2
    rw [hd] at e
    rw [← e]
    simp [byteAt]
  · have e := byteAt_drop b i 3
    rw [hd] at e
    rw [← e]
    simp [byteAt]

/-- The big-endian word at `i` is the four octets there, as `natBytes` writes it. -/
theorem natBytes4_slice (b : Bytes) (i : Nat) (h : i + 4 ≤ b.length) :
    natBytes 4 (be32 b i) = slice b i 4 := by
  obtain ⟨c0, c1, c2, c3, hs, h0, h1, h2, h3⟩ := slice_four b i h
  rw [hs, Ipv6Walk.be32_eq, h0, h1, h2, h3]
  rw [natBytes_four _ _ _ _ _ (UInt8.toNat_lt c0) (UInt8.toNat_lt c1) (UInt8.toNat_lt c2)
    (UInt8.toNat_lt c3) rfl]
  simp

theorem slice_length (b : Bytes) (a l : Nat) (h : a + l ≤ b.length) :
    (slice b a l).length = l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- A slice followed by the rest of the list is the list after the slice's start. -/
theorem slice_append_drop (b : Bytes) (a l : Nat) :
    slice b a l ++ b.drop (a + l) = b.drop a := by
  have h := List.take_append_drop l (b.drop a)
  have e : (b.drop a).drop l = b.drop (a + l) := by
    simp [List.drop_drop]
  unfold slice
  rw [← e]
  exact h

end Ipv6EncodeWords
