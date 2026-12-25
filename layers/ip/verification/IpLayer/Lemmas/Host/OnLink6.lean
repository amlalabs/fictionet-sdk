import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # The networks of the configured IPv6 addresses (`Configured6::on_link`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip
open FictionetSpec.Ip.Host.Whole (onPrefix6)
set_option autoImplicit false

namespace IpLayerHost

/-- `destination` is on the network of `cidr`, as `mask6` compares them. -/
def onNetwork6 (destination : U128) (cidr : Cidr6) : Bool :=
  (cidr.address.bv &&& mask6Of cidr.«prefix».val) == (destination.bv &&& mask6Of cidr.«prefix».val)

private theorem on_link_loop_run (six : Configured6) (destination : U128) :
    ∀ (left : Nat) («at» : Usize), 8 - «at».val = left →
      Configured6.on_link_loop six destination «at» =
        ok (((configuredCidrs six).drop «at».val).any (onNetwork6 destination)) := by
  have places : six.addresses.val.length = 8 := six.addresses.property
  have length : (configuredCidrs six).length = min six.len.val 8 := by
    rw [configuredCidrs, List.length_take, places]
  intro left
  induction left with
  | zero =>
    intro i rest
    have past : ((i < six.len) && (i < 8#usize)) = false := by
      have : ¬ i < 8#usize := by scalar_tac
      simp [this]
    rw [Configured6.on_link_loop, IpEffect.CONFIGURED6_eq, bind_ok, List.drop_eq_nil_of_le (by omega)]
    simp only [past, Bool.false_eq_true, ↓reduceIte, List.any_nil]
  | succ left again =>
    intro i rest
    rw [Configured6.on_link_loop, IpEffect.CONFIGURED6_eq, bind_ok]
    by_cases inside : i.val < six.len.val
    · have within : ((i < six.len) && (i < 8#usize)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨inside, show i.val < 8 by omega⟩
      obtain ⟨cidr, read, isCidr⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      obtain ⟨mask, maskRun, isMask⟩ := ok_of_spec (mask6_spec cidr.«prefix»)
      obtain ⟨next, nextRun, isNext⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have after : next.val = i.val + 1 := by simpa using isNext
      have first : (configuredCidrs six).drop i.val = cidr :: (configuredCidrs six).drop next.val := by
        rw [List.drop_eq_getElem_cons (by omega), after]
        congr 1
        simp [configuredCidrs, isCidr]
      have same : ((cidr.address &&& mask) = (destination &&& mask)) ↔ onNetwork6 destination cidr = true := by
        rw [onNetwork6, beq_iff_eq, ← isMask]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      simp only [within, ↓reduceIte, read, maskRun, lift, bind_ok, first, List.any_cons]
      by_cases near : (cidr.address &&& mask) = (destination &&& mask)
      · simp only [near, same.mp near, ↓reduceIte, Bool.true_or]
      · have far : onNetwork6 destination cidr = false := Bool.eq_false_iff.mpr fun h => near (same.mpr h)
        simp only [near, far, ↓reduceIte, Bool.false_or, nextRun, bind_ok]
        exact again next (by omega)
    · have past : ((i < six.len) && (i < 8#usize)) = false := by
        have : ¬ i < six.len := inside
        simp [this]
      rw [List.drop_eq_nil_of_le (by omega)]
      simp only [past, Bool.false_eq_true, ↓reduceIte, List.any_nil]

/-- `Configured6::on_link` says whether the destination is on the network of a configured address. -/
theorem on_link_run (six : Configured6) (destination : U128) :
    Configured6.on_link six destination = ok ((configuredCidrs six).any (onNetwork6 destination)) := by
  have run := on_link_loop_run six destination 8 0#usize rfl
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at run
  exact run

private theorem masked_eq_iff (x y : BitVec 128) (low : Nat) :
    (x &&& BitVec.allOnes 128 <<< low) = (y &&& BitVec.allOnes 128 <<< low) ↔
      x.toNat / 2 ^ low = y.toNat / 2 ^ low := by
  have cut (z : BitVec 128) : z &&& BitVec.allOnes 128 <<< low = (z >>> low) <<< low := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    by_cases below : i < low
    · simp [below]
    · have again : low + (i - low) = i := by omega
      have less : i - low < 128 := by omega
      simp [below, inside, again, less]
  have back (z : BitVec 128) : (z &&& BitVec.allOnes 128 <<< low) >>> low = z >>> low := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    by_cases high : low + i < 128
    · simp [high, inside]
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt high)]
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight,
    ← BitVec.toNat_ushiftRight, BitVec.toNat_inj]
  exact ⟨fun h => by rw [← back x, ← back y, h], fun h => by rw [cut x, cut y, h]⟩

/-- `mask6` compares two addresses by what is left of their low bits, as `onPrefix6` does. -/
theorem onPrefix6_eq (a : List UInt8) (cidr : Cidr6) :
    onPrefix6 a (natBytes 16 cidr.address.val, cidr.«prefix».val) =
      ((BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of cidr.«prefix».val) ==
        (cidr.address.bv &&& mask6Of cidr.«prefix».val)) := by
  have mask : mask6Of cidr.«prefix».val = BitVec.allOnes 128 <<< (128 - cidr.«prefix».val) := by
    unfold mask6Of RfcFormIpReading.ipMask6
    by_cases none : cidr.«prefix».val = 0
    · rw [none]; decide
    · by_cases all : 128 ≤ cidr.«prefix».val
      · simp [none, all, Nat.sub_eq_zero_of_le all]
      · simp [none, all]
  have small : beNat a 0 16 < 2 ^ 128 := beNat_lt a 0 16
  have own : beNat (natBytes 16 cidr.address.val) 0 16 = cidr.address.val := by
    rw [beNat_natBytes]; exact Nat.mod_eq_of_lt cidr.address.hBounds
  rw [Bool.eq_iff_iff, onPrefix6, beq_iff_eq, beq_iff_eq, mask, masked_eq_iff, own, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  exact Iff.rfl

end IpLayerHost
