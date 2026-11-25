import TcpLayerTopTimersTickRow

/-! # Phase 4 (`TcpLayerTopTimersTickCalmMask`): `refresh_cold_mask` makes the mask sound

`refresh_cold_mask_sound`: the row `Conn::refresh_cold_mask` returns satisfies
`ColdMaskSound` (its `COLD_TX` bit is set whenever `coldTx` holds and its `COLD_RX`
bit whenever `coldRx` holds), and it differs from its input only in `cold_mask`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalmMask

private theorem bit0_set (a b : Nat) : (((1 ||| a) ||| b) &&& 1) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x => Nat.testBit x 0) h
  have h1 : Nat.testBit 1 0 = true := by decide
  simp only [Nat.testBit_and, Nat.testBit_or, h1, Bool.true_or, Bool.true_and,
    Nat.zero_testBit] at h0
  exact Bool.noConfusion h0

private theorem bit1_set (a b : Nat) : (((a ||| 2) ||| b) &&& 2) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x => Nat.testBit x 1) h
  have h1 : Nat.testBit 2 1 = true := by decide
  simp only [Nat.testBit_and, Nat.testBit_or, h1, Bool.or_true, Bool.true_or, Bool.and_true,
    Nat.zero_testBit] at h0
  exact Bool.noConfusion h0

/-- The row `refresh_cold_mask` returns is its input with a new `cold_mask`, and that
mask is sound. -/
theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    c' = { c with cold_mask := c'.cold_mask } ∧ ColdMaskSound c' := by
  have heq : c' = { c with cold_mask := c'.cold_mask } := by
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM c
    rw [hm] at h; obtain rfl := ok_inj h; rfl
  refine ⟨heq, ?_⟩
  have htx : coldTx c' = coldTx c := by rw [heq]; rfl
  have hrx : coldRx c' = coldRx c := by rw [heq]; rfl
  unfold conn.Conn.refresh_cold_mask at h
  obtain ⟨⟨r_rec, in_fast⟩, hrec, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨o_hop, b_hop⟩, hhop, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e_en, b_een⟩, heen, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e_on, b_eon⟩, heon, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨st_s, b_inact⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s_ts, b_ts⟩, hts, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨alg, b_reno⟩, halg, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain ⟨b7, hb7, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hrec_e : r_rec = c.congestion.recovery ∧
      in_fast = (match c.congestion.recovery with | .Fast => true | _ => false) := by
    cases h1 : c.congestion.recovery <;> rw [h1] at hrec <;>
      exact ⟨(Prod.mk.inj (ok_inj hrec)).1.symm, (Prod.mk.inj (ok_inj hrec)).2.symm⟩
  have hhop_e : o_hop = c.hop_limit ∧ b_hop = c.hop_limit.isSome := by
    cases h1 : c.hop_limit <;> rw [h1] at hhop <;>
      exact ⟨(Prod.mk.inj (ok_inj hhop)).1.symm, (Prod.mk.inj (ok_inj hhop)).2.symm⟩
  have heen_e : e_en = c.ecn.enabled ∧
      b_een = (match c.ecn.enabled with | .On => true | .Off => false) := by
    cases h1 : c.ecn.enabled <;> rw [h1] at heen <;>
      exact ⟨(Prod.mk.inj (ok_inj heen)).1.symm, (Prod.mk.inj (ok_inj heen)).2.symm⟩
  have heon_e : e_on = c.agreed.ecn ∧
      b_eon = (match c.agreed.ecn with | .On => true | .Off => false) := by
    cases h1 : c.agreed.ecn <;> rw [h1] at heon <;>
      exact ⟨(Prod.mk.inj (ok_inj heon)).1.symm, (Prod.mk.inj (ok_inj heon)).2.symm⟩
  have hst_e : st_s = c.state ∧
      decide (¬ b_inact = true) =
        (match c.state with | .Closed | .Listen | .SynSent => false | _ => true) := by
    cases h1 : c.state <;> rw [h1] at hst <;>
      exact ⟨(Prod.mk.inj (ok_inj hst)).1.symm, by rw [← (Prod.mk.inj (ok_inj hst)).2]; rfl⟩
  have hts_e : s_ts = c.agreed.stamps ∧
      b_ts = (match c.agreed.stamps with | .On => true | .Off => false) := by
    cases h1 : c.agreed.stamps <;> rw [h1] at hts <;>
      exact ⟨(Prod.mk.inj (ok_inj hts)).1.symm, (Prod.mk.inj (ok_inj hts)).2.symm⟩
  have halg_e : alg = c.cc.algorithm ∧
      decide (¬ b_reno = true) = (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
    cases h1 : c.cc.algorithm <;> rw [h1] at halg <;>
      exact ⟨(Prod.mk.inj (ok_inj halg)).1.symm, by rw [← (Prod.mk.inj (ok_inj halg)).2]; rfl⟩
  have hb6_e : b6 = (match c.agreed.ecn with | .On => true | .Off => false) := by
    rw [heon_e.1] at hb6
    cases h1 : c.agreed.ecn <;> rw [h1] at hb6 <;> exact (ok_inj hb6).symm
  have hb7_e : decide (¬ b7 = true) = (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
    rw [halg_e.1] at hb7
    cases h1 : c.cc.algorithm <;> rw [h1] at hb7 <;> rw [← ok_inj hb7] <;> rfl
  obtain rfl := ok_inj h
  have hdef : ∀ (x y z : U8), ((x ||| y) ||| z).val = (x.val ||| y.val) ||| z.val :=
    fun _ _ _ => rfl
  have htx1 : conn.COLD_TX.val = 1 := by simp [conn.COLD_TX]
  have hrx2 : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
  have hone : (UScalar.cast_fromBool UScalarTy.U8 true).val = 1 := by decide
  refine ⟨fun hct => ?_, fun hcr => ?_⟩
  · rw [htx] at hct
    have htx_true : ((((((((((((((c.tos != 0#u8) || b_hop) || b_een) || b_eon) ||
        c.ecn.timer_hold) || c.ecn.ece_owed) || c.ecn.cwr_owed) || c.send_cold.urgent_active) ||
        (c.send_cold.prev_loss_end != 0#u64)) || in_fast) ||
        (decide (¬ b_inact = true) && decide (c.send.window = 0#u64))) ||
        decide (c.recv.early.len > 0#usize)) || b_ts) || decide (¬ b_reno = true)) = true := by
      unfold coldTx at hct
      rw [hrec_e.2, hhop_e.2, heen_e.2, heon_e.2, hst_e.2, hts_e.2, halg_e.2]
      have hgt_eq : decide (c.recv.early.len > 0#usize) = decide (0 < c.recv.early.len.val) := by
        simp [UScalar.lt_equiv]
      have hwin_eq : decide (c.send.window = 0#u64) = (c.send.window == 0#u64) := by
        by_cases hw : c.send.window = 0#u64 <;> simp [hw]
      rw [hgt_eq, hwin_eq]
      simp only [Bool.or_eq_true] at hct ⊢
      tauto
    dsimp only
    rw [htx_true, hdef, hone, htx1]
    exact bit0_set _ _
  · rw [hrx] at hcr
    have hrx_true : (((((((((c.send_cold.urgent_active || (c.send_cold.prev_loss_end != 0#u64)) ||
        in_fast) || decide (c.sacked.len > 0#usize)) || c.reopen.from_tw) ||
        c.retrans.r1_advised) || c.ecn.timer_hold) || b6) || decide (¬ b7 = true)) ||
        c.recv_cold.urgent_signaled) = true := by
      unfold coldRx at hcr
      rw [hrec_e.2, hb6_e, hb7_e]
      have hgt_eq : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) := by
        simp [UScalar.lt_equiv]
      rw [hgt_eq]
      simp only [Bool.or_eq_true] at hcr ⊢
      tauto
    rw [hrx_true] at hi2
    obtain ⟨i2', hi2', hi2v', _⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool UScalarTy.U8 true) 1#i32
        (UScalar.size .U8) (by decide) (by decide) rfl)
    have hi2_eq : i2 = i2' := ok_inj (hi2.symm.trans hi2')
    subst hi2_eq
    have hi2v : i2.val = 2 := by
      have : i2.val = ((UScalar.cast_fromBool UScalarTy.U8 true).val <<< 1) % 2 ^ 8 := by
        simpa [U8.size, UScalar.size, U8.numBits, UScalarTy.numBits] using hi2v'
      rw [this, hone]; rfl
    dsimp only
    rw [hdef, hi2v, hrx2]
    exact bit1_set _ _

#print axioms refresh_cold_mask_sound

end TcpLayerTopTimersTickCalmMask
