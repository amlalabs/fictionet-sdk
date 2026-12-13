import FictionetLayerTcp
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Lemmas.Emit.Plan.Text

/-! # The frame of `TextFits`

`data_mss` reads the row's `COLD_TX` bit, its count of early runs and its agreement
(output.rs `data_mss`, `data_mss_cold`, `sack_blocks_cap`). A step that keeps the three
keeps `data_mss` (`data_mss_frame`) and so `TextFits` (`textFits_frame`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersQuiet

section
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem sackBlocksCapNat_frame (c c' : conn.Conn B E)
    (early : c'.early.len = c.early.len)
    (agreed : c'.incarnation.agreed = c.incarnation.agreed) (b : Bool) :
    TcpEffect.sackBlocksCapNat c' b = TcpEffect.sackBlocksCapNat c b := by
  unfold TcpEffect.sackBlocksCapNat
  rw [early, agreed]

theorem data_mss_cold_run_frame (c c' : conn.Conn B E) (out : U64)
    (early : c'.early.len = c.early.len)
    (agreed : c'.incarnation.agreed = c.incarnation.agreed)
    (run : TcpEffect.DataMssColdRun c out) : TcpEffect.DataMssColdRun c' out := by
  have cap := sackBlocksCapNat_frame c c' early agreed true
  cases run with
  | no_blocks zero =>
    have r := TcpEffect.DataMssColdRun.no_blocks (self := c') (by rw [cap]; exact zero)
    rw [agreed] at r
    exact r
  | with_blocks pos extra_eq sub_ok =>
    exact .with_blocks (by rw [cap]; exact pos) (by rw [cap, agreed]; exact extra_eq)
      (by rw [agreed]; exact sub_ok)

/-- `data_mss` after a step that keeps the `COLD_TX` bit, the count of early runs and the
agreement. -/
theorem data_mss_frame (c c' : conn.Conn B E) (dm : U64)
    (mask : (c'.incarnation.cold_mask &&& conn.COLD_TX) = (c.incarnation.cold_mask &&& conn.COLD_TX))
    (early : c'.early.len = c.early.len)
    (agreed : c'.incarnation.agreed = c.incarnation.agreed)
    (h : output.Conn.data_mss iR iM eR eM c = ok dm) :
    output.Conn.data_mss iR iM eR eM c' = ok dm := by
  cases (TcpEffect.data_mss_effect iR iM eR eM c dm).mp h with
  | hot clear => rw [TcpEffect.data_mss_hot iR iM eR eM c' (mask.trans clear), agreed]
  | cold set cold_ok =>
    rw [TcpEffect.data_mss_cold_eq iR iM eR eM c' (by rw [mask]; exact set)]
    exact TcpEffect.data_mss_cold_of_run iR iM eR eM
      (data_mss_cold_run_frame c c' dm early agreed
        (TcpEffect.data_mss_cold_to_run iR iM eR eM cold_ok))

/-- `TextFits` after a step that keeps the `COLD_TX` bit, the count of early runs and the
agreement. -/
theorem textFits_frame (c c' : conn.Conn B E) (pl : output.Plan)
    (mask : (c'.incarnation.cold_mask &&& conn.COLD_TX) = (c.incarnation.cold_mask &&& conn.COLD_TX))
    (early : c'.early.len = c.early.len)
    (agreed : c'.incarnation.agreed = c.incarnation.agreed)
    (h : TcpLayerTopEmitPlanText.TextFits iR iM eR eM c pl) :
    TcpLayerTopEmitPlanText.TextFits iR iM eR eM c' pl := by
  intro pos
  obtain ⟨dm, hdm, hle⟩ := h pos
  exact ⟨dm, data_mss_frame iR iM eR eM c c' dm mask early agreed hdm, hle⟩

end

end TcpLayerTopTimersQuiet
