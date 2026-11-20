module

public import PzBe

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

/-- A derived getter against its theorem: one `bits`, then the narrowing
cast, which keeps the value since it has `w` bits. -/
macro "pz_bits " w:num : tactic => `(tactic| (
  first
  | step with Pz.u16_bits_spec (w := $w) as ⟨r, hr⟩
  | step with Pz.u32_bits_spec (w := $w) as ⟨r, hr⟩
  | step with Pz.u64_bits_spec (w := $w) as ⟨r, hr⟩
  first
  | simpa using hr
  | (have hlt : r.val < 2 ^ $w := by rw [hr]; exact Nat.mod_lt _ (by positivity)
     simp only [UScalar.cast_val_eq, UScalarTy.numBits]
     rw [Nat.mod_eq_of_lt (by omega)]
     simpa using hr)))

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
