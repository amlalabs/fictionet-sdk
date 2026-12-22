module

public import PzBe
import all FictionetPz.Groups.byteorder_U16_bits
import all FictionetPz.Groups.byteorder_U16_get
import all FictionetPz.Groups.byteorder_U16_octet_bits
import all FictionetPz.Groups.byteorder_U16_set
import all FictionetPz.Groups.byteorder_U16_set_bits
import all FictionetPz.Groups.byteorder_U32_bits
import all FictionetPz.Groups.byteorder_U32_get
import all FictionetPz.Groups.byteorder_U32_octet_bits
import all FictionetPz.Groups.byteorder_U32_set
import all FictionetPz.Groups.byteorder_U32_set_bits
import all FictionetPz.Groups.byteorder_U64_bits
import all FictionetPz.Groups.byteorder_U64_get
import all FictionetPz.Groups.byteorder_U64_octet_bits
import all FictionetPz.Groups.byteorder_U64_set
import all FictionetPz.Groups.byteorder_U64_set_bits

/-! # Bit fields

`bits` and `set_bits` on `U16`, `U32` and `U64` (`pz/src/lib.rs`), proved
once: `bits` reads bits `s .. s + w` of the number; `set_bits` writes the
low `w` bits of its value there, and every bit outside them stays, so every
other bit field of the word reads the same. Each derived getter and setter is
one call of these, and its theorem one step with these specs. Kernel proofs
only: no `bv_decide`. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result

namespace Pz

/-- The bits of a mask `2 ^ w - 1`: the low `w`. -/
theorem mask_bit {W : Nat} (m : BitVec W) (w i : Nat) (hm : m.toNat = 2 ^ w - 1) :
    m.getLsbD i = decide (i < w) := by
  rw [← BitVec.testBit_toNat, hm, Nat.testBit_two_pow_sub_one]

/-- A shift and a mask read `w` bits. -/
theorem bits_toNat {W : Nat} (n m : BitVec W) (s w : Nat) (hm : m.toNat = 2 ^ w - 1) :
    ((n >>> s) &&& m).toNat = n.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

/-- After a set, its `w` bits read back the low `w` bits of the value. -/
theorem setBits_get {W : Nat} (s w : Nat) (n x m : BitVec W) (hm : m.toNat = 2 ^ w - 1)
    (hsw : s + w ≤ W) :
    ((n &&& ~~~(m <<< s)) ||| ((x &&& m) <<< s)).toNat / 2 ^ s % 2 ^ w = x.toNat % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    mask_bit m w _ hm]
  by_cases hi : i < w
  · have h1 : i + s < W := by omega
    have h2 : ¬ i + s < s := by omega
    have h3 : i + s - s = i := by omega
    simp [hi, h1, h2, h3]
  · simp [hi]

/-- After a set, every bit outside its `w` bits is the old one. -/
theorem setBits_other {W : Nat} (s w : Nat) (n x m : BitVec W) (hm : m.toNat = 2 ^ w - 1)
    (t u : Nat) (hd : t + u ≤ s ∨ s + w ≤ t) :
    ((n &&& ~~~(m <<< s)) ||| ((x &&& m) <<< s)).toNat / 2 ^ t % 2 ^ u =
      n.toNat / 2 ^ t % 2 ^ u := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    mask_bit m w _ hm]
  by_cases hi : i < u
  · by_cases hl : i + t < s
    · simp only [hi, hl, decide_true, decide_false, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.and_false, Bool.or_false, Bool.not_false, Bool.and_true]
      by_cases hW : i + t < W
      · simp [hW]
      · simp [hW, BitVec.getLsbD_of_ge n (i + t) (by omega)]
    · have hw : ¬ i + t - s < w := by omega
      by_cases hW : i + t < W
      · simp [hi, hl, hw, hW]
      · simp [hi, hl, hw, hW, BitVec.getLsbD_of_ge n (i + t) (by omega)]
  · simp [hi]

/-- `U16::bits`: bits `s .. s + w` of the number. -/
theorem u16_bits_spec (x : fictionet_pz.byteorder.U16) (s : Std.U32) (m : Std.U16) (w : Nat)
    (hs : s.val < 16) (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U16.bits x s m ⦃ r =>
      r.val = (core.num.U16.from_be_bytes x).val / 2 ^ s.val % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U16.bits
  simp only [u16_get, bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = (core.num.U16.from_be_bytes x).bv.toNat / 2 ^ s.val % 2 ^ w
  have hk := bits_toNat (core.num.U16.from_be_bytes x).bv m.bv s.val w hm
  rw [← h2] at hk
  exact hk

/-- `U16::set_bits`: bits `s .. s + w` read back the low `w` bits of `v`, and
every bit outside them is the old one. -/
theorem u16_set_bits_spec (x : fictionet_pz.byteorder.U16) (s : Std.U32) (m v : Std.U16) (w : Nat)
    (hs : s.val < 16) (hm : m.val = 2 ^ w - 1) (hsw : s.val + w ≤ 16) :
    fictionet_pz.byteorder.U16.set_bits x s m v ⦃ x' =>
      (core.num.U16.from_be_bytes x').val / 2 ^ s.val % 2 ^ w = v.val % 2 ^ w ∧
      ∀ t u, (t + u ≤ s.val ∨ s.val + w ≤ t) →
        (core.num.U16.from_be_bytes x').val / 2 ^ t % 2 ^ u =
          (core.num.U16.from_be_bytes x).val / 2 ^ t % 2 ^ u ⦄ := by
  unfold fictionet_pz.byteorder.U16.set_bits fictionet_pz.byteorder.U16.set
  simp only [u16_get, bind_ok, lift]
  step as ⟨i1, h1, h2⟩
  step as ⟨i5, h5, h6⟩
  simp only [be16_from_to]
  have hb : (((core.num.U16.from_be_bytes x) &&& ~~~i1) ||| i5).bv =
      ((core.num.U16.from_be_bytes x).bv &&& ~~~(m.bv <<< s.val)) ||| ((v.bv &&& m.bv) <<< s.val) := by
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, h2, h6]
  refine ⟨?_, fun t u hd => ?_⟩
  · show (((core.num.U16.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ s.val % 2 ^ w = v.bv.toNat % 2 ^ w
    rw [hb]
    exact setBits_get _ _ _ _ _ hm hsw
  · show (((core.num.U16.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ t % 2 ^ u =
      (core.num.U16.from_be_bytes x).bv.toNat / 2 ^ t % 2 ^ u
    rw [hb]
    exact setBits_other _ _ _ _ _ hm t u hd

/-- `U32::bits`: bits `s .. s + w` of the number. -/
theorem u32_bits_spec (x : fictionet_pz.byteorder.U32) (s : Std.U32) (m : Std.U32) (w : Nat)
    (hs : s.val < 32) (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U32.bits x s m ⦃ r =>
      r.val = (core.num.U32.from_be_bytes x).val / 2 ^ s.val % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U32.bits
  simp only [u32_get, bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = (core.num.U32.from_be_bytes x).bv.toNat / 2 ^ s.val % 2 ^ w
  have hk := bits_toNat (core.num.U32.from_be_bytes x).bv m.bv s.val w hm
  rw [← h2] at hk
  exact hk

/-- `U32::set_bits`: bits `s .. s + w` read back the low `w` bits of `v`, and
every bit outside them is the old one. -/
theorem u32_set_bits_spec (x : fictionet_pz.byteorder.U32) (s : Std.U32) (m v : Std.U32) (w : Nat)
    (hs : s.val < 32) (hm : m.val = 2 ^ w - 1) (hsw : s.val + w ≤ 32) :
    fictionet_pz.byteorder.U32.set_bits x s m v ⦃ x' =>
      (core.num.U32.from_be_bytes x').val / 2 ^ s.val % 2 ^ w = v.val % 2 ^ w ∧
      ∀ t u, (t + u ≤ s.val ∨ s.val + w ≤ t) →
        (core.num.U32.from_be_bytes x').val / 2 ^ t % 2 ^ u =
          (core.num.U32.from_be_bytes x).val / 2 ^ t % 2 ^ u ⦄ := by
  unfold fictionet_pz.byteorder.U32.set_bits fictionet_pz.byteorder.U32.set
  simp only [u32_get, bind_ok, lift]
  step as ⟨i1, h1, h2⟩
  step as ⟨i5, h5, h6⟩
  simp only [be32_from_to]
  have hb : (((core.num.U32.from_be_bytes x) &&& ~~~i1) ||| i5).bv =
      ((core.num.U32.from_be_bytes x).bv &&& ~~~(m.bv <<< s.val)) ||| ((v.bv &&& m.bv) <<< s.val) := by
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, h2, h6]
  refine ⟨?_, fun t u hd => ?_⟩
  · show (((core.num.U32.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ s.val % 2 ^ w = v.bv.toNat % 2 ^ w
    rw [hb]
    exact setBits_get _ _ _ _ _ hm hsw
  · show (((core.num.U32.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ t % 2 ^ u =
      (core.num.U32.from_be_bytes x).bv.toNat / 2 ^ t % 2 ^ u
    rw [hb]
    exact setBits_other _ _ _ _ _ hm t u hd

/-- `U64::bits`: bits `s .. s + w` of the number. -/
theorem u64_bits_spec (x : fictionet_pz.byteorder.U64) (s : Std.U32) (m : Std.U64) (w : Nat)
    (hs : s.val < 64) (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U64.bits x s m ⦃ r =>
      r.val = (core.num.U64.from_be_bytes x).val / 2 ^ s.val % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U64.bits
  simp only [u64_get, bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = (core.num.U64.from_be_bytes x).bv.toNat / 2 ^ s.val % 2 ^ w
  have hk := bits_toNat (core.num.U64.from_be_bytes x).bv m.bv s.val w hm
  rw [← h2] at hk
  exact hk

/-- `U64::set_bits`: bits `s .. s + w` read back the low `w` bits of `v`, and
every bit outside them is the old one. -/
theorem u64_set_bits_spec (x : fictionet_pz.byteorder.U64) (s : Std.U32) (m v : Std.U64) (w : Nat)
    (hs : s.val < 64) (hm : m.val = 2 ^ w - 1) (hsw : s.val + w ≤ 64) :
    fictionet_pz.byteorder.U64.set_bits x s m v ⦃ x' =>
      (core.num.U64.from_be_bytes x').val / 2 ^ s.val % 2 ^ w = v.val % 2 ^ w ∧
      ∀ t u, (t + u ≤ s.val ∨ s.val + w ≤ t) →
        (core.num.U64.from_be_bytes x').val / 2 ^ t % 2 ^ u =
          (core.num.U64.from_be_bytes x).val / 2 ^ t % 2 ^ u ⦄ := by
  unfold fictionet_pz.byteorder.U64.set_bits fictionet_pz.byteorder.U64.set
  simp only [u64_get, bind_ok, lift]
  step as ⟨i1, h1, h2⟩
  step as ⟨i5, h5, h6⟩
  simp only [be64_from_to]
  have hb : (((core.num.U64.from_be_bytes x) &&& ~~~i1) ||| i5).bv =
      ((core.num.U64.from_be_bytes x).bv &&& ~~~(m.bv <<< s.val)) ||| ((v.bv &&& m.bv) <<< s.val) := by
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, h2, h6]
  refine ⟨?_, fun t u hd => ?_⟩
  · show (((core.num.U64.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ s.val % 2 ^ w = v.bv.toNat % 2 ^ w
    rw [hb]
    exact setBits_get _ _ _ _ _ hm hsw
  · show (((core.num.U64.from_be_bytes x) &&& ~~~i1) ||| i5).bv.toNat / 2 ^ t % 2 ^ u =
      (core.num.U64.from_be_bytes x).bv.toNat / 2 ^ t % 2 ^ u
    rw [hb]
    exact setBits_other _ _ _ _ _ hm t u hd

/-! ## A bit field inside one octet

`octet_bits` reads bits `s .. s + w` of one octet. As a bit field of the
whole number it is bits `8 k + s ..` of it, where `k` octets lie below it. -/

/-- The number a run of octets gives: the bits `s .. s + w` of the octet `q`,
with `k` octets below it and any above, are bits `8 k + s ..` of the number. -/
theorem octet_nat (hi q lo k s w : Nat) (hlo : lo < 256 ^ k) (hsw : s + w ≤ 8) :
    (hi * 256 ^ (k + 1) + q * 256 ^ k + lo) / 2 ^ (8 * k + s) % 2 ^ w = q / 2 ^ s % 2 ^ w := by
  have h256 : (256 : Nat) ^ k = 2 ^ (8 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm]
  have hpos : 0 < 256 ^ k := by positivity
  have e1 : (hi * 256 ^ (k + 1) + q * 256 ^ k + lo) / 256 ^ k = hi * 256 + q := by
    have : hi * 256 ^ (k + 1) + q * 256 ^ k + lo = lo + (hi * 256 + q) * 256 ^ k := by ring
    rw [this, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo]; simp
  have e2 : (hi * 256 ^ (k + 1) + q * 256 ^ k + lo) / 2 ^ (8 * k + s) = (hi * 256 + q) / 2 ^ s := by
    rw [show 2 ^ (8 * k + s) = 256 ^ k * 2 ^ s by rw [pow_add, h256], ← Nat.div_div_eq_div_mul, e1]
  rw [e2]
  have h8 : (256 : Nat) = 2 ^ s * 2 ^ (8 - s) := by
    rw [← pow_add, show s + (8 - s) = 8 by omega]; norm_num
  have e3 : (hi * 256 + q) / 2 ^ s = q / 2 ^ s + hi * 2 ^ (8 - s) := by
    have : hi * 256 + q = q + (hi * 2 ^ (8 - s)) * 2 ^ s := by rw [h8]; ring
    rw [this, Nat.add_mul_div_right _ _ (by positivity)]
  rw [e3]
  have e4 : hi * 2 ^ (8 - s) = (hi * 2 ^ (8 - s - w)) * 2 ^ w := by
    rw [mul_assoc, ← pow_add, show 8 - s - w + w = 8 - s by omega]
  rw [e4]
  simp [Nat.add_mod]

/-- A 16-bit array is its two octets. -/
theorem arr2_val (x : Std.Array U8 2#usize) : x.val = [x.val[0]!, x.val[1]!] := by
  have h : x.val.length = 2 := by simp
  rcases hl : x.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [hl] at h ⊢

/-- The number a 16-bit array gives, from its two octets. -/
theorem be16_get (x : Std.Array U8 2#usize) :
    (core.num.U16.from_be_bytes x).val = x.val[0]!.val * 256 + x.val[1]!.val := by
  have hx : x = Std.Array.make 2#usize [x.val[0]!, x.val[1]!] := by
    apply Std.Array.ext
    rw [Std.Array.make_val]
    exact arr2_val x
  conv_lhs => rw [hx]
  exact be16_val _ _

/-- `U16::octet_bits`: bits `s .. s + w` of octet `i` are bits `8 (1 - i) + s ..`
of the number. -/
theorem u16_octet_bits_spec (x : fictionet_pz.byteorder.U16) (i : Std.Usize) (s : Std.U32)
    (m : Std.U8) (w : Nat) (hi : i.val < 2) (hs8 : s.val < 8) (hsw : s.val + w ≤ 8)
    (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U16.octet_bits x i s m ⦃ r =>
      r.val = (core.num.U16.from_be_bytes x).val / 2 ^ (8 * (1 - i.val) + s.val) % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U16.octet_bits
  rw [arr_index x i (by simpa using hi)]
  simp only [bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = _
  have hk := bits_toNat (x.val[i.val]!).bv m.bv s.val w hm
  rw [← h2] at hk
  rw [hk, be16_get]
  have hb0 : x.val[0]!.val < 256 := x.val[0]!.hBounds
  have hb1 : x.val[1]!.val < 256 := x.val[1]!.hBounds
  have h01 : i.val = 0 ∨ i.val = 1 := by omega
  rcases h01 with h | h
  · rw [h]
    have := octet_nat 0 (x.val[0]!.val) (x.val[1]!.val) 1 s.val w (by simpa using hb1) hsw
    simpa using this.symm
  · rw [h]
    have := octet_nat (x.val[0]!.val) (x.val[1]!.val) 0 0 s.val w (by simp) hsw
    simpa using this.symm

/-- A 32-bit array is its octets. -/
theorem arr4_val (x : Std.Array U8 4#usize) : x.val = [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!] := by
  have h : x.val.length = 4 := by simp
  rcases hl : x.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, ⟨a4, l⟩⟩⟩⟩⟩ <;> simp [hl] at h ⊢

/-- The number a 32-bit array gives, from its octets. -/
theorem be32_get (x : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes x).val = (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) := by
  have hx : x = Std.Array.make 4#usize [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!] := by
    apply Std.Array.ext
    rw [Std.Array.make_val]
    exact arr4_val x
  conv_lhs => rw [hx]
  have := be32_val x.val[0]! x.val[1]! x.val[2]! x.val[3]!
  simpa using this

/-- `U32::octet_bits`: bits `s .. s + w` of octet `i` are bits `8 (3 - i) + s ..`
of the number. -/
theorem u32_octet_bits_spec (x : fictionet_pz.byteorder.U32) (i : Std.Usize) (s : Std.U32)
    (m : Std.U8) (w : Nat) (hi : i.val < 4) (hs8 : s.val < 8) (hsw : s.val + w ≤ 8)
    (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U32.octet_bits x i s m ⦃ r =>
      r.val = (core.num.U32.from_be_bytes x).val / 2 ^ (8 * (3 - i.val) + s.val) % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U32.octet_bits
  rw [arr_index x i (by simpa using hi)]
  simp only [bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = _
  have hk := bits_toNat (x.val[i.val]!).bv m.bv s.val w hm
  rw [← h2] at hk
  rw [hk, be32_get]
  have hb0 : x.val[0]!.val < 256 := x.val[0]!.hBounds
  have hb1 : x.val[1]!.val < 256 := x.val[1]!.hBounds
  have hb2 : x.val[2]!.val < 256 := x.val[2]!.hBounds
  have hb3 : x.val[3]!.val < 256 := x.val[3]!.hBounds
  have hcase : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hcase with h | h | h | h
  · rw [h]
    have := octet_nat 0 x.val[0]!.val ((x.val[1]!.val * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) 3 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : 0 * 256 ^ (3 + 1) + x.val[0]!.val * 256 ^ 3 + ((x.val[1]!.val * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) = (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat x.val[0]!.val x.val[1]!.val (x.val[2]!.val * 256 + x.val[3]!.val) 2 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : x.val[0]!.val * 256 ^ (2 + 1) + x.val[1]!.val * 256 ^ 2 + (x.val[2]!.val * 256 + x.val[3]!.val) = (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat (x.val[0]!.val * 256 + x.val[1]!.val) x.val[2]!.val x.val[3]!.val 1 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : (x.val[0]!.val * 256 + x.val[1]!.val) * 256 ^ (1 + 1) + x.val[2]!.val * 256 ^ 1 + x.val[3]!.val = (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat ((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) x.val[3]!.val 0 0 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : ((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 ^ (0 + 1) + x.val[3]!.val * 256 ^ 0 + 0 = (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) := by
      norm_num
    rw [e] at this
    simpa using this.symm

/-- A 64-bit array is its octets. -/
theorem arr8_val (x : Std.Array U8 8#usize) : x.val = [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!, x.val[4]!, x.val[5]!, x.val[6]!, x.val[7]!] := by
  have h : x.val.length = 8 := by simp
  rcases hl : x.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hl] at h ⊢

/-- The number a 64-bit array gives, from its octets. -/
theorem be64_get (x : Std.Array U8 8#usize) :
    (core.num.U64.from_be_bytes x).val = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
  have hx : x = Std.Array.make 8#usize [x.val[0]!, x.val[1]!, x.val[2]!, x.val[3]!, x.val[4]!, x.val[5]!, x.val[6]!, x.val[7]!] := by
    apply Std.Array.ext
    rw [Std.Array.make_val]
    exact arr8_val x
  conv_lhs => rw [hx]
  have := be64_val x.val[0]! x.val[1]! x.val[2]! x.val[3]! x.val[4]! x.val[5]! x.val[6]! x.val[7]!
  simpa using this

/-- `U64::octet_bits`: bits `s .. s + w` of octet `i` are bits `8 (7 - i) + s ..`
of the number. -/
theorem u64_octet_bits_spec (x : fictionet_pz.byteorder.U64) (i : Std.Usize) (s : Std.U32)
    (m : Std.U8) (w : Nat) (hi : i.val < 8) (hs8 : s.val < 8) (hsw : s.val + w ≤ 8)
    (hm : m.val = 2 ^ w - 1) :
    fictionet_pz.byteorder.U64.octet_bits x i s m ⦃ r =>
      r.val = (core.num.U64.from_be_bytes x).val / 2 ^ (8 * (7 - i.val) + s.val) % 2 ^ w ⦄ := by
  unfold fictionet_pz.byteorder.U64.octet_bits
  rw [arr_index x i (by simpa using hi)]
  simp only [bind_ok]
  step as ⟨i1, h1, h2⟩
  show (i1.bv &&& m.bv).toNat = _
  have hk := bits_toNat (x.val[i.val]!).bv m.bv s.val w hm
  rw [← h2] at hk
  rw [hk, be64_get]
  have hb0 : x.val[0]!.val < 256 := x.val[0]!.hBounds
  have hb1 : x.val[1]!.val < 256 := x.val[1]!.hBounds
  have hb2 : x.val[2]!.val < 256 := x.val[2]!.hBounds
  have hb3 : x.val[3]!.val < 256 := x.val[3]!.hBounds
  have hb4 : x.val[4]!.val < 256 := x.val[4]!.hBounds
  have hb5 : x.val[5]!.val < 256 := x.val[5]!.hBounds
  have hb6 : x.val[6]!.val < 256 := x.val[6]!.hBounds
  have hb7 : x.val[7]!.val < 256 := x.val[7]!.hBounds
  have hcase : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · rw [h]
    have := octet_nat 0 x.val[0]!.val ((((((x.val[1]!.val * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) 7 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : 0 * 256 ^ (7 + 1) + x.val[0]!.val * 256 ^ 7 + ((((((x.val[1]!.val * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat x.val[0]!.val x.val[1]!.val (((((x.val[2]!.val * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) 6 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : x.val[0]!.val * 256 ^ (6 + 1) + x.val[1]!.val * 256 ^ 6 + (((((x.val[2]!.val * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat (x.val[0]!.val * 256 + x.val[1]!.val) x.val[2]!.val ((((x.val[3]!.val * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) 5 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : (x.val[0]!.val * 256 + x.val[1]!.val) * 256 ^ (5 + 1) + x.val[2]!.val * 256 ^ 5 + ((((x.val[3]!.val * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat ((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) x.val[3]!.val (((x.val[4]!.val * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) 4 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : ((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 ^ (4 + 1) + x.val[3]!.val * 256 ^ 4 + (((x.val[4]!.val * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) x.val[4]!.val ((x.val[5]!.val * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) 3 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : (((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 ^ (3 + 1) + x.val[4]!.val * 256 ^ 3 + ((x.val[5]!.val * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat ((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) x.val[5]!.val (x.val[6]!.val * 256 + x.val[7]!.val) 2 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : ((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 ^ (2 + 1) + x.val[5]!.val * 256 ^ 2 + (x.val[6]!.val * 256 + x.val[7]!.val) = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat (((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) x.val[6]!.val x.val[7]!.val 1 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : (((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 ^ (1 + 1) + x.val[6]!.val * 256 ^ 1 + x.val[7]!.val = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num; ring
    rw [e] at this
    simpa using this.symm
  · rw [h]
    have := octet_nat ((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) x.val[7]!.val 0 0 s.val w (by simp only [Nat.reducePow]; omega) hsw
    have e : ((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 ^ (0 + 1) + x.val[7]!.val * 256 ^ 0 + 0 = (((((((x.val[0]!.val * 256 + x.val[1]!.val) * 256 + x.val[2]!.val) * 256 + x.val[3]!.val) * 256 + x.val[4]!.val) * 256 + x.val[5]!.val) * 256 + x.val[6]!.val) * 256 + x.val[7]!.val) := by
      norm_num
    rw [e] at this
    simpa using this.symm

/-- A derived getter against its theorem: one `bits`, then the narrowing
cast, which keeps the value since it has `w` bits; or, for a bit field inside
one octet, one `octet_bits`. -/
macro "pz_bits " w:num : tactic => `(tactic| (
  first
  | (step with Pz.u16_octet_bits_spec (w := $w) as ⟨r, hr⟩
     simpa using hr)
  | (step with Pz.u32_octet_bits_spec (w := $w) as ⟨r, hr⟩
     simpa using hr)
  | (step with Pz.u64_octet_bits_spec (w := $w) as ⟨r, hr⟩
     simpa using hr)
  | (first
       | step with Pz.u16_bits_spec (w := $w) as ⟨r, hr⟩
       | step with Pz.u32_bits_spec (w := $w) as ⟨r, hr⟩
       | step with Pz.u64_bits_spec (w := $w) as ⟨r, hr⟩
     first
       | simpa using hr
       | (have hlt : r.val < 2 ^ $w := by rw [hr]; exact Nat.mod_lt _ (by positivity)
          simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          rw [Nat.mod_eq_of_lt (by omega)]
          simpa using hr))))

/-- A derived setter against its theorem: the widening cast keeps the value,
then one `set_bits`. -/
macro "pz_set_bits " w:num : tactic => `(tactic| (
  try simp only [lift, bind_ok]
  first
  | step with Pz.u16_set_bits_spec (w := $w) as ⟨u, h1, h2⟩
  | step with Pz.u32_set_bits_spec (w := $w) as ⟨u, h1, h2⟩
  | step with Pz.u64_set_bits_spec (w := $w) as ⟨u, h1, h2⟩
  repeat' apply And.intro
  all_goals first
    | rfl
    | simpa using h1
    | (simp at h1
       rw [h1]
       congr 1
       exact Nat.mod_eq_of_lt (by scalar_tac))
    | (intro t u hd
       simpa using h2 t u (by simpa using hd))))

end Pz
