import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery.FinishFastRecoveryTotal
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Arrive.RecoveryAck

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem recovery_acked_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.send_cold := sc } ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (ka = true → c.incarnation.karn.active = true) := by
  obtain ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, kept⟩ :=
    recovery_acked_total_keep iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
  exact ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, fun h => kept.symm.trans h⟩

theorem recovery_ack_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_ack iR iM eR eM c acked ack = ok
        { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc } ∧
      CongestionWf cg c.incarnation.cc.cubic ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset := by
  obtain ⟨ep_s, hep⟩ := ep_round_ack_total iR iM eR eM c ack
  obtain ⟨cg1, hcg1, hm1, hrec1, _⟩ := TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec c.incarnation.congestion acked ack
  let c1 : conn.Conn B E := { c with incarnation.congestion := cg1, incarnation.send_cold := { c.incarnation.send_cold with ep_seg_sent := ep_s } }
  have hwf1 : CongestionWf c1.incarnation.congestion c1.incarnation.cc.cubic := ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩
  obtain ⟨rs, cw', ka, sc1, hra, hu, hua, hrxt, hpm, htba, htb, hto, _⟩ :=
    recovery_acked_total_spec iR iM eR eM lwE c1 hsacked huna_max hmax_lim hwf1
  let self1 : conn.Conn B E := { c1 with
    incarnation.resend := rs, incarnation.congestion := { cg1 with cwnd := cw' },
    incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc1 }
  by_cases hgt : ack > c.incarnation.congestion.recover
  · obtain ⟨windowEnd, finished⟩ := finish_fast_recovery_total iR iM eR eM self1 ack
    let c2 : conn.Conn B E := { self1 with
      incarnation.congestion.round_end := c.incarnation.send.max,
      incarnation.send_cold.prev_loss_start := ack,
      incarnation.send_cold.prev_loss_end := windowEnd,
      incarnation.send_cold.sack_resent := 0#u64,
      incarnation.send_cold.ep_seg_budget := 0#u64,
      incarnation.send_cold.ep_seg_sent := 0#u64 }
    obtain ⟨cm, hcm, hdef, _⟩ := refresh_cold_mask_spec iR iM eR eM c2
    refine ⟨cm, rs, { cg1 with cwnd := cw', round_end := c.incarnation.send.max }, ka,
      c2.incarnation.send_cold, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      hdef, hu, hua, hrxt, hpm, htba, htb, hto⟩
    exact (TcpEffect.recovery_ack_effect iR iM eR eM c acked ack _).mpr
      (.exited hep hcg1 hra hgt finished hcm)
  · refine ⟨c.incarnation.cold_mask, rs, { cg1 with cwnd := cw' }, ka, sc1, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      rfl, hu, hua, hrxt, hpm, htba, htb, hto⟩
    exact (TcpEffect.recovery_ack_effect iR iM eR eM c acked ack _).mpr
      (.stayed hep hcg1 hra (Nat.le_of_not_lt hgt))

end ConnUna
end TcpLayerTopCloseArriveUnaSpec
