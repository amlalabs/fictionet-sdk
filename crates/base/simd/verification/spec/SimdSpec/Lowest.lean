module

public import FictionetSimd
import all FictionetSimd.Groups.core_num_U64_wrapping_neg
import all FictionetSimd.Groups.plain_lowest

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec

private theorem isolate (x : BitVec 64) (hx : x ≠ 0) :
    x &&& -x = BitVec.ofNat 64 (2 ^ x.ctz.toNat) := by
  have hp : x.ctz.toNat < 64 := by
    have h := BitVec.ctz_lt_iff_ne_zero.mpr hx
    simpa [BitVec.lt_def] using h
  have hpow : 2 ^ x.ctz.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_neg, ← BitVec.ofNatLT_eq_ofNat hpow,
    BitVec.getLsbD_ofNatLT, Nat.testBit_two_pow]
  rcases lt_trichotomy i x.ctz.toNat with h | rfl | h
  · simp [BitVec.getLsbD_false_of_lt_ctz h, h.ne']
  · have hnone : ¬ ∃ j < x.ctz.toNat, x.getLsbD j = true := by
      rintro ⟨j, hj, htrue⟩
      rw [BitVec.getLsbD_false_of_lt_ctz hj] at htrue
      contradiction
    simp [BitVec.getLsbD_true_ctz_of_ne_zero hx, hnone]
  · have hex : ∃ j < i, x.getLsbD j = true := ⟨_, h, BitVec.getLsbD_true_ctz_of_ne_zero hx⟩
    cases x.getLsbD i <;> simp [hi, hex, h.ne]

/-- The nonzero mask case returns the number of trailing zero bits, hence the
index of its first set bit. -/
@[step] theorem lowest_spec (bits : U64) (h : bits.val ≠ 0) :
    plain.lowest bits ⦃ r => r.val = bits.bv.ctz.toNat ⦄ := by
  have hbits : bits.bv ≠ 0 := by
    intro heq
    exact h (congrArg BitVec.toNat heq)
  have hp : bits.bv.ctz.toNat < 64 := by
    have hlt := BitVec.ctz_lt_iff_ne_zero.mpr hbits
    simpa [BitVec.lt_def] using hlt
  have hpow : 2 ^ bits.bv.ctz.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hp
  have hfield : (bits &&& U64.wrapping_sub 0#u64 bits).bv =
      BitVec.ofNat 64 (2 ^ bits.bv.ctz.toNat) := by
    change (bits.bv &&& (U64.wrapping_sub 0#u64 bits).bv) = _
    simpa using isolate bits.bv hbits
  have hleading : (core.num.U64.leading_zeros
      (bits &&& U64.wrapping_sub 0#u64 bits)).val = 63 - bits.bv.ctz.toNat := by
    change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros
      (bits &&& U64.wrapping_sub 0#u64 bits).bv)).toNat = _
    rw [Aeneas.Std.BitVec.leadingZeros, hfield]
    have hpos : 0 < 2 ^ bits.bv.ctz.toNat := Nat.two_pow_pos _
    have hnonzero : BitVec.ofNat 64 (2 ^ bits.bv.ctz.toNat) ≠ 0 := by
      intro heq
      have hzero := congrArg BitVec.toNat heq
      change (BitVec.ofNat 64 (2 ^ bits.bv.ctz.toNat)).toNat = 0 at hzero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow] at hzero
      omega
    simp only [ite_eq_right hnonzero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow,
      Nat.log_pow (by decide : 1 < 2), UScalarTy.U64_numBits_eq]
    rw [Nat.mod_eq_of_lt (by omega : 64 - bits.bv.ctz.toNat - 1 < 2 ^ 32)]
    omega
  rw [plain.lowest]
  step
  simp only [fictionet_simd.core.num.U64.wrapping_neg, bind_ok, lift]
  have fits : (core.num.U64.leading_zeros
      (bits &&& U64.wrapping_sub 0#u64 bits)).val ≤ (63#u32).val := by
    rw [hleading]
    change 63 - bits.bv.ctz.toNat ≤ 63
    omega
  apply WP.spec_mono (UScalar.sub_spec fits)
  intro r hr
  rw [hr.1, hleading]
  change 63 - (63 - bits.bv.ctz.toNat) = bits.bv.ctz.toNat
  omega

end SimdSpec
