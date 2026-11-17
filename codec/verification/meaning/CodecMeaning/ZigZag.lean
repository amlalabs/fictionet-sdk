import Library
import FictionetCodec.Groups.leb128_zigzag_encode32
import FictionetCodec.Groups.leb128_zigzag_decode32
import FictionetCodec.Groups.leb128_zigzag_encode64
import FictionetCodec.Groups.leb128_zigzag_decode64

open Aeneas Aeneas.Std Result fictionet_codec

namespace CodecMeaning.ZigZag

/-- Shift the signed value left one bit and complement it when negative. -/
def encoded {w : Nat} (bits : BitVec w) : BitVec w :=
  (bits <<< 1) ^^^ bits.sshiftRight (w - 1)

/-- A set low bit encodes a negative value. Drop it and restore
the original bit pattern. -/
def decoded {w : Nat} (bits : BitVec w) : BitVec w :=
  (bits >>> 1) ^^^ (if bits.getLsbD 0 then BitVec.allOnes w else 0)

theorem decoded_encoded {w : Nat} (bits : BitVec w) : decoded (encoded bits) = bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have positive : 0 < w := by omega
  have hs (j : Nat) (hj : j < w) :
      (bits.sshiftRight (w - 1)).getLsbD j = bits.msb := by
    rw [BitVec.getLsbD_sshiftRight]
    simp only [show ¬w ≤ j by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases h : w - 1 + j < w
    · have hj0 : j = 0 := by omega
      simpa [h, hj0, positive] using (BitVec.msb_eq_getLsbD_last (x := bits)).symm
    · simp [h]
  have hsign : (encoded bits).getLsbD 0 = bits.msb := by
    simp [encoded, hs 0 positive]
  rw [decoded, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, hsign]
  by_cases ht : 1 + i < w
  · have hidx : 1 + i - 1 = i := by omega
    have hshift : ¬1 + i < 1 := by omega
    simp only [encoded, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, ht, decide_true,
      hshift, decide_false, Bool.not_false, Bool.true_and, hidx, hs _ ht]
    cases bits.msb <;> simp [hi]
  · have hlast : i = w - 1 := by omega
    rw [BitVec.getLsbD_of_ge _ _ (by omega : w ≤ 1+i), hlast]
    rw [← BitVec.msb_eq_getLsbD_last bits]
    have hbound : w - 1 < w := by omega
    cases bits.msb
    · simp
    · simp [hbound]

private theorem low_bit_mask {w : Nat} (bits : BitVec w) :
    bits &&& 1 = if bits.getLsbD 0 then 1 else 0 := by
  change bits &&& 1#w = if bits.getLsbD 0 then 1#w else 0#w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := by omega
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, hw, decide_true,
      Bool.and_true]
    cases bits.getLsbD 0
    · simp
    · simp [hw]
  | succ i =>
    split <;> simp

theorem encode32_spec (x : I32) :
    ∃ y : U32, leb128.zigzag_encode32 x = ok y ∧ y.bv = encoded x.bv := by
  obtain ⟨a, ha, _, hav⟩ := Library.ok_of_spec (I32.ShiftLeft_IScalar_spec x 1#i32 (by decide) (by decide))
  obtain ⟨b, hb, _, hbv⟩ := Library.ok_of_spec (I32.ShiftRight_IScalar_spec x 31#i32 (by decide) (by decide))
  refine ⟨IScalar.hcast .U32 (a ^^^ b), ?_, ?_⟩
  · simp only [leb128.zigzag_encode32, ha, hb, lift, bind_ok]
  · simpa [encoded, IScalarTy.numBits, UScalarTy.numBits] using congrArg₂ HXor.hXor hav hbv

theorem decode32_spec (x : U32) :
    ∃ y : I32, leb128.zigzag_decode32 x = ok y ∧ y.bv = decoded x.bv := by
  obtain ⟨a, ha, _, hav⟩ := Library.ok_of_spec (U32.ShiftRight_IScalar_spec x 1#i32 (by decide) (by decide))
  cases h : x.bv.getLsbD 0 with
  | false =>
    have hm : x &&& 1#u32 = 0#u32 := by
      apply UScalar.eq_of_val_eq
      change (x.bv &&& 1).toNat = 0
      rw [low_bit_mask, h]
      rfl
    refine ⟨UScalar.hcast .I32 a ^^^ 0#i32, ?_, ?_⟩
    · simp only [leb128.zigzag_decode32, ha, lift, bind_ok, hm]
      have hz : -. (UScalar.hcast .I32 0#u32) = ok (0#i32) := rfl
      simp only [hz, bind_ok]
    · unfold decoded
      rw [h]
      simp [hav]
  | true =>
    have hm : x &&& 1#u32 = 1#u32 := by
      apply UScalar.eq_of_val_eq
      change (x.bv &&& 1).toNat = 1
      rw [low_bit_mask, h]
      rfl
    refine ⟨UScalar.hcast .I32 a ^^^ (-1)#i32, ?_, ?_⟩
    · simp only [leb128.zigzag_decode32, ha, lift, bind_ok, hm]
      have hm : -. (UScalar.hcast .I32 1#u32) = ok ((-1)#i32) := rfl
      simp only [hm, bind_ok]
    · unfold decoded
      rw [h]
      simp [hav]

theorem round_trip32 (x : I32) :
    Std.bind (leb128.zigzag_encode32 x) leb128.zigzag_decode32 = ok x := by
  obtain ⟨encodedValue, he, hev⟩ := encode32_spec x
  obtain ⟨actual, hd, hdv⟩ := decode32_spec encodedValue
  have hbits : actual.bv = x.bv := by rw [hdv, hev, decoded_encoded]
  have hx : actual = x := by cases actual; cases x; congr
  rw [he, bind_ok, hd, hx]

theorem encode64_spec (x : I64) :
    ∃ y : U64, leb128.zigzag_encode64 x = ok y ∧ y.bv = encoded x.bv := by
  obtain ⟨a, ha, _, hav⟩ := Library.ok_of_spec (I64.ShiftLeft_IScalar_spec x 1#i32 (by decide) (by decide))
  obtain ⟨b, hb, _, hbv⟩ := Library.ok_of_spec (I64.ShiftRight_IScalar_spec x 63#i32 (by decide) (by decide))
  refine ⟨IScalar.hcast .U64 (a ^^^ b), ?_, ?_⟩
  · simp only [leb128.zigzag_encode64, ha, hb, lift, bind_ok]
  · simpa [encoded, IScalarTy.numBits, UScalarTy.numBits] using congrArg₂ HXor.hXor hav hbv

theorem decode64_spec (x : U64) :
    ∃ y : I64, leb128.zigzag_decode64 x = ok y ∧ y.bv = decoded x.bv := by
  obtain ⟨a, ha, _, hav⟩ := Library.ok_of_spec (U64.ShiftRight_IScalar_spec x 1#i32 (by decide) (by decide))
  cases h : x.bv.getLsbD 0 with
  | false =>
    have hm : x &&& 1#u64 = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change (x.bv &&& 1).toNat = 0
      rw [low_bit_mask, h]
      rfl
    refine ⟨UScalar.hcast .I64 a ^^^ 0#i64, ?_, ?_⟩
    · simp only [leb128.zigzag_decode64, ha, lift, bind_ok, hm]
      have hz : -. (UScalar.hcast .I64 0#u64) = ok (0#i64) := rfl
      simp only [hz, bind_ok]
    · unfold decoded
      rw [h]
      simp [hav]
  | true =>
    have hm : x &&& 1#u64 = 1#u64 := by
      apply UScalar.eq_of_val_eq
      change (x.bv &&& 1).toNat = 1
      rw [low_bit_mask, h]
      rfl
    refine ⟨UScalar.hcast .I64 a ^^^ (-1)#i64, ?_, ?_⟩
    · simp only [leb128.zigzag_decode64, ha, lift, bind_ok, hm]
      have hm : -. (UScalar.hcast .I64 1#u64) = ok ((-1)#i64) := rfl
      simp only [hm, bind_ok]
    · unfold decoded
      rw [h]
      simp [hav]

theorem round_trip64 (x : I64) :
    Std.bind (leb128.zigzag_encode64 x) leb128.zigzag_decode64 = ok x := by
  obtain ⟨encodedValue, he, hev⟩ := encode64_spec x
  obtain ⟨actual, hd, hdv⟩ := decode64_spec encodedValue
  have hbits : actual.bv = x.bv := by rw [hdv, hev, decoded_encoded]
  have hx : actual = x := by cases actual; cases x; congr
  rw [he, bind_ok, hd, hx]

end CodecMeaning.ZigZag
