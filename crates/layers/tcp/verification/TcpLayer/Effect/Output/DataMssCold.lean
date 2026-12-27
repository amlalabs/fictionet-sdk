module

public import FictionetLayerTcp.Groups.output_Conn_data_mss_cold
public import TcpLayer.Effect.Output.SackBlocksCap
public import Library
import all FictionetLayerTcp.Groups.output_Conn_data_mss_cold

@[expose] public section

/-! # `Conn::data_mss_cold`, the one place proofs read it

`data_mss_cold` computes the per-segment data cap when cold transmit options
may be present: it asks `sack_blocks_cap self true`, returning `send_mss` when
zero blocks fit, and otherwise subtracting the SACK option overhead (`8 * blocks`
with timestamps, `4 + 8 * blocks` without) via `seq.sub0`.

`data_mss_cold_effect` states both outcomes as `DataMssColdRun`. This is the
only file that unfolds `output.Conn.data_mss_cold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `data_mss_cold` answers. -/
inductive DataMssColdRun (self : conn.Conn B E) : U64 → Prop
  | no_blocks
      (zero : sackBlocksCapNat self true = 0) :
      DataMssColdRun self self.incarnation.agreed.send_mss
  | with_blocks {extra out : U64}
      (pos : sackBlocksCapNat self true ≠ 0)
      (extra_eq : extra.val = match self.incarnation.agreed.stamps with
        | .On => 8 * sackBlocksCapNat self true
        | .Off => 4 + 8 * sackBlocksCapNat self true)
      (sub_ok : seq.sub0 self.incarnation.agreed.send_mss extra = ok out) :
      DataMssColdRun self out

/-- `DataMssColdRun` is deterministic. -/
theorem DataMssColdRun.det {self : conn.Conn B E} {r1 r2 : U64}
    (h1 : DataMssColdRun self r1) (h2 : DataMssColdRun self r2) : r1 = r2 := by
  match h1, h2 with
  | .no_blocks (zero := _), .no_blocks (zero := _) => rfl
  | .no_blocks (zero := hz), .with_blocks (pos := hp) .. => exact absurd hz hp
  | .with_blocks (pos := hp) .., .no_blocks (zero := hz) => exact absurd hz hp
  | .with_blocks (extra := e1) (extra_eq := he1) (sub_ok := hs1) ..,
    .with_blocks (extra := e2) (extra_eq := he2) (sub_ok := hs2) .. =>
    have heq : e2 = e1 := UScalar.eq_of_val_eq (he2.trans he1.symm)
    rw [heq, hs1, Result.ok.injEq] at hs2
    exact hs2

private theorem cast_cap_val (self : conn.Conn B E) :
    (UScalar.cast .U64 (sackBlocksCapValue self true)).val = sackBlocksCapNat self true := by
  have h4 := sackBlocksCapNat_le4 self true
  rw [UScalar.cast_val_eq, sackBlocksCapValue_val]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

theorem data_mss_cold_to_run {self : conn.Conn B E} {out : U64}
    (h : output.Conn.data_mss_cold iR iM eR eM self = ok out) :
    DataMssColdRun self out := by
  unfold output.Conn.data_mss_cold at h
  rw [sack_blocks_cap_eq, bind_ok] at h
  simp only [lift, bind_ok] at h
  have hcv := cast_cap_val self
  by_cases hz : UScalar.cast .U64 (sackBlocksCapValue self true) = 0#u64
  · simp only [hz, ↓reduceIte, Result.ok.injEq] at h
    subst h
    have hzn : sackBlocksCapNat self true = 0 := by
      have : (UScalar.cast .U64 (sackBlocksCapValue self true)).val = 0 := by rw [hz]; rfl
      omega
    exact .no_blocks hzn
  · simp only [hz, ↓reduceIte] at h
    have hpos : sackBlocksCapNat self true ≠ 0 := by
      intro h0
      exact hz (UScalar.eq_of_val_eq (by simpa using hcv.trans h0))
    have h4 := sackBlocksCapNat_le4 self true
    obtain ⟨prod, hprod, hprodv⟩ := Library.ok_of_spec
      (U64.mul_spec (x := 8#u64) (y := UScalar.cast .U64 (sackBlocksCapValue self true)) (by scalar_tac))
    have hprodv' : prod.val = 8 * sackBlocksCapNat self true := by
      have : prod.val = 8 * (UScalar.cast .U64 (sackBlocksCapValue self true)).val := by
        simpa using hprodv
      omega
    cases hst : self.incarnation.agreed.stamps with
    | On =>
      simp only [hst, bind_ok, ↓reduceIte] at h
      rw [hprod, bind_ok] at h
      exact .with_blocks hpos (by rw [hst]; exact hprodv') h
    | Off =>
      simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      rw [hprod, bind_ok] at h
      obtain ⟨extra, hex, hsub⟩ := Library.bind_ok_inv h
      have hexv : extra.val = 4 + 8 * sackBlocksCapNat self true := by
        have hadd := Library.add_val hex
        have h4u : (4#u64 : U64).val = 4 := rfl
        omega
      exact .with_blocks hpos (by rw [hst]; exact hexv) hsub

theorem data_mss_cold_of_run {self : conn.Conn B E} {out : U64}
    (run : DataMssColdRun self out) :
    output.Conn.data_mss_cold iR iM eR eM self = ok out := by
  unfold output.Conn.data_mss_cold
  rw [sack_blocks_cap_eq, bind_ok]
  simp only [lift, bind_ok]
  have hcv := cast_cap_val self
  match run with
  | .no_blocks (zero := hz) =>
    have hcast0 : UScalar.cast .U64 (sackBlocksCapValue self true) = 0#u64 :=
      UScalar.eq_of_val_eq (by simpa using hcv.trans hz)
    simp only [hcast0, ↓reduceIte]
  | .with_blocks (extra := extra) (pos := hp) (extra_eq := hex) (sub_ok := hsub) =>
    have hne0 : UScalar.cast .U64 (sackBlocksCapValue self true) ≠ 0#u64 := by
      intro h0
      have h0v : (UScalar.cast .U64 (sackBlocksCapValue self true)).val = 0 := by
        rw [h0]
        rfl
      exact hp (hcv.symm.trans h0v)
    simp only [hne0, ↓reduceIte]
    have h4 := sackBlocksCapNat_le4 self true
    obtain ⟨prod, hprod, hprodv⟩ := Library.ok_of_spec
      (U64.mul_spec (x := 8#u64) (y := UScalar.cast .U64 (sackBlocksCapValue self true)) (by scalar_tac))
    have hprodv' : prod.val = 8 * sackBlocksCapNat self true := by
      have : prod.val = 8 * (UScalar.cast .U64 (sackBlocksCapValue self true)).val := by
        simpa using hprodv
      omega
    cases hst : self.incarnation.agreed.stamps with
    | On =>
      simp only [bind_ok, ↓reduceIte]
      rw [hprod, bind_ok]
      have heq : prod = extra := UScalar.eq_of_val_eq (by
        rw [hst] at hex
        exact hprodv'.trans hex.symm)
      rw [heq]
      exact hsub
    | Off =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [hprod, bind_ok]
      obtain ⟨ex, hex', hexv'⟩ := Library.ok_of_spec
        (U64.add_spec (x := 4#u64) (y := prod) (by scalar_tac))
      rw [hex', bind_ok]
      have heq : ex = extra := UScalar.eq_of_val_eq (by
        have hexv : ex.val = 4 + 8 * sackBlocksCapNat self true := by
          have : ex.val = 4 + prod.val := by simpa using hexv'
          omega
        rw [hst] at hex
        exact hexv.trans hex.symm)
      rw [heq]
      exact hsub

/-- The effect lemma of `data_mss_cold`, the only proof that unfolds it. -/
theorem data_mss_cold_effect (self : conn.Conn B E) (out : U64) :
    output.Conn.data_mss_cold iR iM eR eM self = ok out ↔ DataMssColdRun self out :=
  ⟨data_mss_cold_to_run iR iM eR eM, data_mss_cold_of_run iR iM eR eM⟩

end TcpEffect
