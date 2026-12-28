import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.Sent.ArmFields
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.Output.SentZwp

/-! # The steps of `Conn::sent` before its tail keep the wait between window probes

Only `sent_probe` and `end_probes`, which the tail calls, write `probe_ms` (RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem sentColdZwp_probe_ms {row0 out : conn.Conn B E} {plan : output.Plan} {endSeq now : U64}
    (h : SentColdZwpRun iR iM eR eM row0 plan endSeq now out) :
    out.incarnation.retrans.probe_ms = row0.incarnation.retrans.probe_ms := by
  cases h with
  | open_win _ => rfl
  | probe _ hz =>
    obtain rfl := Library.ok_inj ((sent_zwp_eq iR iM eR eM _ _ _ _).symm.trans hz)
    unfold sentZwpRow
    split <;> rfl

theorem sentColdEcn_probe_ms {self1 out : conn.Conn B E} {plan : output.Plan} {prevMax : U64}
    (h : SentColdEcnRun iR iM eR eM self1 plan prevMax out) :
    out.incarnation.retrans.probe_ms = self1.incarnation.retrans.probe_ms := by
  cases h with
  | keep _ => rfl
  | clear_cwr _ hr =>
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (hm.symm.trans hr)
    rfl

theorem sentColdTx_probe_ms {row0 out : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
    (h : SentColdTxRun iR iM eR eM row0 plan prevMax endSeq now out) :
    out.incarnation.retrans.probe_ms = row0.incarnation.retrans.probe_ms := by
  cases h with
  | mk z e _ _ => exact (sentColdEcn_probe_ms e).trans (sentColdZwp_probe_ms z)

theorem sent_cold_probe_ms {self out : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
    (h : output.Conn.sent_cold iR iM eR eM self plan prevMax endSeq now = ok out) :
    out.incarnation.retrans.probe_ms = self.incarnation.retrans.probe_ms := by
  cases (sent_cold_effect iR iM eR eM self plan prevMax endSeq now out).mp h with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ tx => have kept := sentColdTx_probe_ms tx; exact kept
  | no_iw _ _ tx => have kept := sentColdTx_probe_ms tx; exact kept

theorem sentRetrans_probe_ms {self self5 out : conn.Conn B E} {plan : output.Plan}
    {endSeq now : U64} {changed changed' : Bool}
    (h : SentRetransRun iR iM eR eM self self5 plan endSeq now changed out changed') :
    out.incarnation.retrans.probe_ms = self5.incarnation.retrans.probe_ms := by
  cases h with
  | skip _ => rfl
  | empty _ _ _ => exact (sentArmFields_probe _ _ _ _ _ _ _ _).2.2.1
  | text_hot _ _ _ _ => exact (sentArmFields_probe _ _ _ _ _ _ _ _).2.2.1
  | text_cold _ _ _ _ cold =>
    have kept := sent_cold_probe_ms cold
    exact (sentArmFields_probe _ _ _ _ _ _ _ _).2.2.1.trans kept

theorem sentSynFinCold_probe_ms {self6 out : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64}
    (h : SentSynFinColdRun iR iM eR eM self6 plan prevMax endSeq now out) :
    out.incarnation.retrans.probe_ms = self6.incarnation.retrans.probe_ms := by
  cases h with
  | skip _ => rfl
  | cold _ _ _ hc => exact sent_cold_probe_ms hc

end TcpEffect
