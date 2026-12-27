module

public import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
public import Library
public import FictionetLayerTcp.Groups.output_Conn_options
import all FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap

@[expose] public section

/-! # `Conn::sack_blocks_cap`, the one place proofs read it

`sack_blocks_cap` computes how many SACK blocks fit in the TCP options of a
segment (0 when SACK is off, no early runs exist, or `has_text` with zero
`send_mss`; otherwise `min raw fit` where `raw ≤ 3` with timestamps and `≤ 4`
without).

`sack_blocks_cap_eq` states this equation directly as `sackBlocksCapValue`.
This is the only file that unfolds `output.Conn.sack_blocks_cap`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The natural-number SACK block cap for `self` and `has_text` (always at most 4). -/
def sackBlocksCapNat (self : conn.Conn B E) (has_text : Bool) : Nat :=
  match self.incarnation.agreed.sack with
  | .Off => 0
  | .On =>
    if self.early.len = 0#usize then 0
    else if has_text && self.incarnation.agreed.send_mss = 0#u64 then 0
    else
      let maxBlocks := match self.incarnation.agreed.stamps with | .On => 3 | .Off => 4
      let raw := min self.early.len.val maxBlocks
      let avail := if has_text then self.incarnation.agreed.send_mss.val - 1
        else self.incarnation.agreed.send_mss.val
      let fit := match self.incarnation.agreed.stamps with
        | .On => avail / 8
        | .Off => if 12 ≤ avail then (avail - 4) / 8 else 0
      min raw fit

theorem sackBlocksCapNat_le4 (self : conn.Conn B E) (has_text : Bool) :
    sackBlocksCapNat self has_text ≤ 4 := by
  unfold sackBlocksCapNat
  cases self.incarnation.agreed.sack with
  | Off => simp
  | On =>
    dsimp only
    split
    · omega
    · split
      · omega
      · cases self.incarnation.agreed.stamps <;> dsimp only <;> omega

/-- The `Usize` SACK block cap `sack_blocks_cap` answers. -/
def sackBlocksCapValue (self : conn.Conn B E) (has_text : Bool) : Usize :=
  UScalar.ofNatCore (sackBlocksCapNat self has_text) (by
    have h4 := sackBlocksCapNat_le4 self has_text
    have hmax : 4 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;>
        (simp only [UScalarTy.numBits, h]; decide)
    omega)

theorem sackBlocksCapValue_val (self : conn.Conn B E) (has_text : Bool) :
    (sackBlocksCapValue self has_text).val = sackBlocksCapNat self has_text :=
  UScalar.ofNatCore_val_eq _

theorem sackBlocksCapValue_le4 (self : conn.Conn B E) (has_text : Bool) :
    (sackBlocksCapValue self has_text).val ≤ 4 := by
  rw [sackBlocksCapValue_val]
  exact sackBlocksCapNat_le4 self has_text

/-- The effect lemma of `sack_blocks_cap`, the only proof that unfolds it. -/
theorem sack_blocks_cap_eq (self : conn.Conn B E) (has_text : Bool) :
    output.Conn.sack_blocks_cap iR iM eR eM self has_text =
      ok (sackBlocksCapValue self has_text) := by
  unfold output.Conn.sack_blocks_cap
  cases hsack : self.incarnation.agreed.sack with
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or,
      ↓reduceIte, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [sackBlocksCapValue_val, sackBlocksCapNat, hsack]
  | On =>
    simp only [bind_ok, not_true_eq_false, decide_false, Bool.false_or]
    by_cases he0 : self.early.len = 0#usize
    · simp only [he0, decide_true, ↓reduceIte, Result.ok.injEq]
      apply UScalar.eq_of_val_eq
      simp [sackBlocksCapValue_val, sackBlocksCapNat, hsack, he0]
    · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hzero : has_text && decide (self.incarnation.agreed.send_mss = 0#u64)
      · cases self.incarnation.agreed.stamps <;>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hzero] <;>
          (split <;>
            simp only [bind_ok, Result.ok.injEq] <;>
            apply UScalar.eq_of_val_eq <;>
            simp [sackBlocksCapValue_val, sackBlocksCapNat, hsack, he0, hzero])
      · have havail : ∃ av : U64,
            (if has_text then self.incarnation.agreed.send_mss - 1#u64
              else ok self.incarnation.agreed.send_mss) = ok av ∧
            av.val = if has_text then self.incarnation.agreed.send_mss.val - 1
              else self.incarnation.agreed.send_mss.val := by
          cases has_text with
          | false => exact ⟨self.incarnation.agreed.send_mss, rfl, rfl⟩
          | true =>
            have hne0 : self.incarnation.agreed.send_mss.val ≠ 0 := by
              intro h0
              have hmss0 : self.incarnation.agreed.send_mss = 0#u64 :=
                UScalar.eq_of_val_eq (by simpa using h0)
              exact hzero (by simp [hmss0])
            obtain ⟨av, hav, havv⟩ := Library.sub_ok self.incarnation.agreed.send_mss 1#u64
              (by have h1 : (1#u64 : U64).val = 1 := rfl; omega)
            exact ⟨av, hav, by simpa using havv⟩
        obtain ⟨av, hav, havv⟩ := havail
        have finish_tail (max_b : Usize) (fit_fn : U64 → Result U64) (ft : U64)
            (hmb_le4 : max_b.val ≤ 4)
            (hfit : fit_fn av = ok ft)
            (hcap : sackBlocksCapNat self has_text = min (min self.early.len.val max_b.val) ft.val) :
            (do
              let raw ← if self.early.len < max_b then ok self.early.len else ok max_b
              if has_text && decide (self.incarnation.agreed.send_mss = 0#u64) then ok 0#usize
              else
                let avail ←
                  if has_text then self.incarnation.agreed.send_mss - 1#u64
                  else ok self.incarnation.agreed.send_mss
                let fit ← fit_fn avail
                let i ← lift (UScalar.cast .U64 raw)
                if i < fit then ok raw else ok (UScalar.cast .Usize fit)) =
              ok (sackBlocksCapValue self has_text) := by
          let raw : Usize := if self.early.len < max_b then self.early.len else max_b
          have hraw_eq : (if self.early.len < max_b then ok self.early.len else ok max_b) =
              ok raw := by
            by_cases h : self.early.len < max_b <;> simp [raw, h]
          have hraw_val : raw.val = min self.early.len.val max_b.val := by
            dsimp only [raw]
            split
            · rename_i hlt
              rw [UScalar.lt_equiv] at hlt
              omega
            · rename_i hge
              rw [UScalar.lt_equiv] at hge
              omega
          have hraw_le4 : raw.val ≤ 4 := by omega
          rw [hraw_eq, bind_ok]
          simp only [hzero, Bool.false_eq_true, ↓reduceIte]
          rw [hav, bind_ok, hfit, bind_ok]
          simp only [lift, bind_ok]
          have hcast_raw : (UScalar.cast .U64 raw).val = raw.val := by
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          by_cases hlt : UScalar.cast .U64 raw < ft
          · simp only [hlt, ↓reduceIte, Result.ok.injEq]
            apply UScalar.eq_of_val_eq
            have hltv : raw.val < ft.val := by
              rw [UScalar.lt_equiv, hcast_raw] at hlt
              exact hlt
            rw [sackBlocksCapValue_val, hcap, ← hraw_val]
            omega
          · simp only [hlt, ↓reduceIte, Result.ok.injEq]
            apply UScalar.eq_of_val_eq
            have hge : ft.val ≤ raw.val := by
              rw [UScalar.lt_equiv, hcast_raw] at hlt
              omega
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            have hft_lt : ft.val < 2 ^ System.Platform.numBits := by
              rcases System.Platform.numBits_eq with hb | hb <;> (rw [hb]; omega)
            rw [Nat.mod_eq_of_lt hft_lt, sackBlocksCapValue_val, hcap, ← hraw_val]
            omega
        cases hst : self.incarnation.agreed.stamps with
        | On =>
          simp only [bind_ok, ↓reduceIte]
          obtain ⟨ft, hft, hftv⟩ := Library.ok_of_spec (U64.div_spec (x := av) (y := 8#u64) (by decide))
          refine finish_tail 3#usize _ ft (by simp) hft ?_
          simp only [sackBlocksCapNat, hsack, he0, hzero, hst, Bool.false_eq_true, ↓reduceIte]
          have h3 : (3#usize : Usize).val = 3 := by simp
          have hftv' : ft.val = av.val / 8 := by simpa using hftv
          rw [h3, hftv', havv]
        | Off =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          have h4 : (4#usize : Usize).val = 4 := by simp
          by_cases h12 : (12#u64 : U64) ≤ av
          · have h12v : 12 ≤ av.val := by simpa using h12
            obtain ⟨i, hi, hiv⟩ := Library.sub_ok av 4#u64
              (by have h4u : (4#u64 : U64).val = 4 := rfl; omega)
            obtain ⟨ft, hft, hftv⟩ := Library.ok_of_spec (U64.div_spec (x := i) (y := 8#u64) (by decide))
            refine finish_tail 4#usize _ ft (by simp) ?_ ?_
            · simp only [ge_iff_le, h12, ↓reduceIte, hi, bind_ok, hft]
            · simp only [sackBlocksCapNat, hsack, he0, hzero, hst, Bool.false_eq_true, ↓reduceIte]
              have hiv' : i.val = av.val - 4 := by simpa using hiv
              have hftv' : ft.val = i.val / 8 := by simpa using hftv
              rw [h4, hftv', hiv', ← havv]
              simp [h12v]
          · have h12v : ¬ 12 ≤ av.val := by
              rw [UScalar.le_equiv] at h12
              simpa using h12
            refine finish_tail 4#usize _ 0#u64 (by simp) ?_ ?_
            · simp only [ge_iff_le, h12, ↓reduceIte]
            · simp only [sackBlocksCapNat, hsack, he0, hzero, hst, Bool.false_eq_true, ↓reduceIte]
              have h0 : (0#u64 : U64).val = 0 := by simp
              rw [h4, h0, ← havv]
              simp [h12v]

end TcpEffect
