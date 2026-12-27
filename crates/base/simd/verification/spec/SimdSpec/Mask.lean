module

public import SimdSpec.Lanes
import all FictionetSimd.Groups.plain_mask_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec
namespace Lanes

/-- The integer formed by packing the high bits of the first `k` lanes. -/
def maskPrefix (a : Lanes n) : Nat → Nat
  | 0 => 0
  | k + 1 => maskPrefix a k + ((a.getD k 0) >>> 7).toNat * 2 ^ k

/-- Bit `i` is the high bit of lane `i`. -/
def mask (a : Lanes n) : Nat := maskPrefix a n

theorem maskPrefix_lt_pow (a : Lanes n) (k : Nat) : maskPrefix a k < 2 ^ k := by
  induction k with
  | zero => simp [maskPrefix]
  | succ k ih =>
    have hi : (a.getD k 0).toNat < 256 := (a.getD k 0).isLt
    have hbit : ((a.getD k 0) >>> 7).toNat ≤ 1 := by
      simp [BitVec.toNat_ushiftRight]
      omega
    rw [maskPrefix, Nat.pow_succ]
    have := Nat.mul_le_mul_right (2 ^ k) hbit
    omega

private theorem maskPrefix_testBit (a : Lanes n) (k i : Nat) :
    (maskPrefix a k).testBit i = (decide (i < k) && (a.getD i 0).getLsbD 7) := by
  induction k with
  | zero => simp [maskPrefix]
  | succ k ih =>
    rw [maskPrefix, Nat.add_comm, Nat.mul_comm _ (2 ^ k),
      Nat.testBit_two_pow_mul_add _ (maskPrefix_lt_pow a k) i]
    by_cases before : i < k
    · have within : i < k + 1 := by omega
      simp [before, ih, within]
    · by_cases current : i = k
      · subst i
        simp [BitVec.testBit_toNat]
      · have outside : ¬ i < k + 1 := by omega
        have low : ((a.getD k 0) >>> 7).toNat < 2 ^ 1 :=
          BitVec.toNat_ushiftRight_lt (a.getD k 0) 7 (by decide)
        have noBit : (((a.getD k 0) >>> 7).toNat).testBit (i - k) = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [ite_eq_right before, noBit]
        simp [outside]

/-- Each in-range mask bit is its lane's high bit. Bits above the mask are zero. -/
theorem mask_testBit (a : Lanes n) (i : Nat) :
    (mask a).testBit i = (decide (i < n) && (a.getD i 0).getLsbD 7) :=
  maskPrefix_testBit a n i

/-- A zero mask means every lane has its high bit clear. -/
theorem mask_eq_zero_iff (a : Lanes n) :
    mask a = 0 ↔ ∀ i, i < n → (a.getD i 0).getLsbD 7 = false := by
  constructor
  · intro clear i hi
    have h := congrArg (fun mask : Nat => mask.testBit i) clear
    simpa [mask_testBit, hi] using h
  · intro all
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [mask_testBit, decide_eq_true hi, Bool.true_and, all i hi]
      simp
    · simp [mask_testBit, hi]

/-- All mask bits are set exactly when all lanes have their high bit set. -/
theorem mask_eq_all_ones_iff (a : Lanes n) :
    mask a = 2 ^ n - 1 ↔ ∀ i, i < n → (a.getD i 0).getLsbD 7 = true := by
  constructor
  · intro full i hi
    have h := congrArg (fun mask : Nat => mask.testBit i) full
    simpa [mask_testBit, hi] using h
  · intro all
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · simp only [mask_testBit, Nat.testBit_two_pow_sub_one]
      rw [decide_eq_true hi, Bool.true_and, all i hi]
    · simp [mask_testBit, hi]

end Lanes

private theorem mask_loop_spec {N : Usize} (value : plain.Bytes N) (bits : U64) (lane : Usize)
    (hN : N.val ≤ 64) (hl : lane.val ≤ N.val)
    (hb : bits.val = Lanes.maskPrefix (lanes value) lane.val) :
    plain.mask_loop value bits lane ⦃ r => r.val = Lanes.mask (lanes value) ⦄ := by
  induction hk : N.val - lane.val using Nat.strong_induction_on generalizing bits lane with
  | _ k ih =>
    rw [plain.mask_loop]
    split
    · rename_i hlt
      have hl : lane.val < N.val := by scalar_tac
      have hpow : 2 ^ (lane.val + 1) ≤ 2 ^ 64 :=
        Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (by omega)
      have hbound := Lanes.maskPrefix_lt_pow (lanes value) (lane.val + 1)
      step as ⟨byte, hbyte⟩
      step as ⟨high, _, hhigh⟩
      step as ⟨wide, hwide⟩
      step as ⟨field, hfield, _⟩
      have hbyte' : (lanes value).getD lane.val 0 = byte.bv := by
        rw [getD_lanes_of_lt value _ hl]
        simp [hbyte, Array.getElem!_Nat_eq, hl]
      have hterm :
          ((lanes value).getD lane.val 0 >>> 7).toNat * 2 ^ lane.val < 2 ^ 64 := by
        rw [Lanes.maskPrefix] at hbound
        have := lt_of_lt_of_le hbound hpow
        omega
      have hfieldNat : field.val =
          ((lanes value).getD lane.val 0 >>> 7).toNat * 2 ^ lane.val := by
        have hcast : wide.val = high.val := by rw [hwide, U8.cast_U64_val_eq]
        have hhighNat : high.val = ((lanes value).getD lane.val 0 >>> 7).toNat := by
          rw [hbyte']
          exact congrArg BitVec.toNat hhigh
        rw [hfield, Nat.shiftLeft_eq, hcast, hhighNat, U64.size_eq]
        exact Nat.mod_eq_of_lt hterm
      have hnext : bits.val + field.val = Lanes.maskPrefix (lanes value) (lane.val + 1) := by
        rw [hb, hfieldNat, Lanes.maskPrefix]
      have hadd : bits.val + field.val ≤ U64.max := by
        rw [hnext]
        have := lt_of_lt_of_le hbound hpow
        scalar_tac
      step as ⟨bits', hbits'⟩
      step as ⟨lane', hlane'⟩
      apply ih (N.val - lane'.val) (by omega) bits' lane' (by omega)
      · rw [hbits', hlane', hnext]
      · rfl
    · rename_i hge
      have he : lane.val = N.val := by scalar_tac
      simpa [WP.spec_ok, Lanes.mask, he] using hb

/-- The translated loop packs all the lane high bits without overflowing its
64-bit result. -/
@[step] theorem mask_spec {N : Usize} (value : plain.Bytes N) (hN : N.val ≤ 64) :
    plain.mask value ⦃ r => r.val = Lanes.mask (lanes value) ⦄ := by
  rw [plain.mask]
  step
  apply mask_loop_spec value 0#u64 0#usize hN (by simp)
  rfl

end SimdSpec
