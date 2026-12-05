import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.Wire.OwnPlace

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `nat_mul_two_pow_or_eq_add`, `wrapping6_loop_aux`. -/
open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdWire

theorem nat_mul_two_pow_or_eq_add (n : Nat) :
    ∀ x y : Nat, y < 2 ^ n → (x * 2 ^ n) ||| y = x * 2 ^ n + y := by
  induction n with
  | zero =>
    intro x y hy
    have hy0 : y = 0 := by omega
    subst hy0; simp
  | succ k ih =>
    intro x y hy
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_lor]
    cases j with
    | zero =>
      have heven : (x * 2 ^ (k + 1)).testBit 0 = false := by
        rw [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc]
        simp
      have hadd0 : (x * 2 ^ (k + 1) + y).testBit 0 = y.testBit 0 := by
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc]
        simp [Nat.mul_comm _ 2]
      rw [heven, Bool.false_or, hadd0]
    | succ j' =>
      have h1 : (x * 2 ^ (k + 1)).testBit (j' + 1) = (x * 2 ^ k).testBit j' := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      have h2 : y.testBit (j' + 1) = (y / 2).testBit j' := Nat.testBit_succ y j'
      have h3 : (x * 2 ^ (k + 1) + y).testBit (j' + 1) = (x * 2 ^ k + y / 2).testBit j' := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
            Nat.mul_add_div (by decide)]
      rw [h1, h2, h3, ← Nat.testBit_lor, ih x (y / 2) (by rw [Nat.pow_succ] at hy; omega)]

theorem wrapping6_loop_aux (out : Slice U8) :
    ∀ (m : Nat) (acc : U128) (i : Usize),
      i.val ≤ 16 → 16 - i.val = m → acc.val < 2 ^ (8 * i.val) →
      ∃ dst, Link.wrapping6_loop out acc i = ok dst ∧
        dst.val = acc.val * 2 ^ (8 * m) +
          Wire.beNat ((List.range m).map fun k => out.val.getD (38 + i.val + k) 0#u8) := by
  intro m
  induction m with
  | zero =>
    intro acc i hi hdiff hacc
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ (i < 16#usize) := by intro h; scalar_tac
    refine ⟨acc, ?_, by simp [Wire.beNat]⟩
    unfold Link.wrapping6_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro acc i hi hdiff hacc
    have hi_lt : i.val < 16 := by omega
    have hlt : i < 16#usize := by
      have : (16#usize).val = 16 := rfl
      scalar_tac
    have h14 : HEADER.val = 14 := by simp [HEADER]
    have h24 : (24#usize).val = 24 := rfl
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := 24#usize) (by scalar_tac))
    have hi1_eq : i1.val = 38 := by omega
    obtain ⟨atIdx, hat, hatv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := i) (by scalar_tac))
    have hat_eq : atIdx.val = 38 + i.val := by omega
    let byte : U8 := out.val.getD (38 + i.val) 0#u8
    have hbyte_run : (if atIdx < Slice.len out then Slice.index_usize out atIdx else ok 0#u8) = ok byte := by
      by_cases hlt_out : atIdx < Slice.len out
      · have hlt_v : atIdx.val < out.val.length := by
          have : atIdx.val < (Slice.len out).val := by scalar_tac
          simp only [Slice.len_val, Slice.length] at this; exact this
        obtain ⟨b, hb, hbeq⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec out atIdx (by simp [Slice.length]; exact hlt_v))
        simp only [hlt_out, ↓reduceIte, hb, ok.injEq, byte]
        rw [hbeq, List.getD_eq_getElem _ _ (by omega)]
        congr 1
      · have hge_v : out.val.length ≤ atIdx.val := by
          have : ¬ (atIdx.val < (Slice.len out).val) := fun h => hlt_out (by scalar_tac)
          simp only [Slice.len_val, Slice.length] at this; omega
        simp only [hlt_out, ↓reduceIte, ok.injEq, byte]
        rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨i3, hi3, hi3_v, _⟩ := LinkStationSend.ok_of_spec
      (U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide))
    have hi3v : i3.val = acc.val * 256 := by
      have h1 : i3.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hi3_v
      have hbound : acc.val * 2 ^ 8 < U128.size := by
        have hpow : 2 ^ (8 * i.val) * 2 ^ 8 ≤ 2 ^ 128 := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hsz : U128.size = 2 ^ 128 := by
          simp [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
        have : acc.val * 2 ^ 8 < 2 ^ (8 * i.val) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hacc (by decide)
        omega
      rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hbound]; rfl
    let i4 : UScalar .U128 := core.convert.num.FromU128U8.from byte
    have hi4v : i4.val = byte.val := by
      simp only [i4, core.convert.num.FromU128U8.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      exact Nat.mod_eq_of_lt (by omega)
    let dest1 : UScalar .U128 := i3 ||| i4
    have hdest1v : dest1.val = acc.val * 256 + byte.val := by
      have hor : dest1.val = i3.val ||| i4.val := by
        have hbv : dest1.bv = i3.bv ||| i4.bv := rfl
        change dest1.bv.toNat = i3.bv.toNat ||| i4.bv.toNat
        rw [hbv]; exact BitVec.toNat_or i3.bv i4.bv
      rw [hor, hi3v, hi4v]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      exact nat_mul_two_pow_or_eq_add 8 acc.val byte.val (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5_eq : i5.val = i.val + 1 := hi5v
    have hdest1_lt : dest1.val < 2 ^ (8 * i5.val) := by
      rw [hdest1v, hi5_eq, Nat.mul_add, Nat.pow_add]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      have : acc.val + 1 ≤ 2 ^ (8 * i.val) := hacc
      have hmul : (acc.val + 1) * 2 ^ 8 ≤ 2 ^ (8 * i.val) * 2 ^ 8 :=
        Nat.mul_le_mul_right _ this
      omega
    obtain ⟨dst, hrec, hdstv⟩ := ih dest1 i5 (by omega) (by omega) hdest1_lt
    refine ⟨dst, ?_, ?_⟩
    · unfold Link.wrapping6_loop
      simp only [hlt, ↓reduceIte, hi1, Std.bind_ok, hat, hbyte_run, hi3, lift, hi5]
      exact hrec
    · have hrange : (List.range (m + 1)).map (fun k => out.val.getD (38 + i.val + k) 0#u8) =
          byte :: (List.range m).map (fun k => out.val.getD (38 + i5.val + k) 0#u8) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _; dsimp only [Function.comp_def]; rw [hi5_eq]; congr 1; omega
      have hbe_cons : ∀ (b : U8) (bs : List U8),
          Wire.beNat (b :: bs) = b.val * 2 ^ (8 * bs.length) + Wire.beNat bs := by
        intro b bs
        have h1 := Wire.beNat_append [b] bs
        simp only [List.singleton_append, Wire.beNat, List.foldl_cons, List.foldl_nil,
          Nat.zero_mul, Nat.zero_add] at h1
        unfold Wire.beNat
        simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
        rw [h1]
        congr 1
        rw [Nat.pow_mul]
      rw [hrange, hbe_cons, List.length_map, List.length_range, hdstv, hdest1v]
      have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

end LinkLayerNdWire
