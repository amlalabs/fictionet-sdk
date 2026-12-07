import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Data.Cong.ArriveRecoveryAckedSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Arrive.FinishFastRecovery
import TcpLayer.Effect.Arrive.RecoveryAck
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataFast

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCong

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

theorem arrive_recovery_ack_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hinv : SackBoardInv lwE c)
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hspan : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 2 ^ 31)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.recovery_ack bR bM eR eM c acked ack = ok c' ∧
      c' = { c with
        incarnation.resend := c'.incarnation.resend
        incarnation.congestion := c'.incarnation.congestion
        incarnation.karn := c'.incarnation.karn
        incarnation.send_cold := c'.incarnation.send_cold
        incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic) := by
  obtain ⟨ep_s, hep⟩ := TcpLayerTopCloseArriveAckSpec.ep_round_ack_total bR bM eR eM c ack
  obtain ⟨cg, hcg, hm, -, -, -, -, -, -, -, hwf1⟩ :=
    congestion_recovery_ack_spec c.incarnation.congestion acked ack
  obtain ⟨c1, hc1, hc1eq, -, hwf2⟩ :=
    arrive_recovery_acked_spec lwE
      { c with incarnation.congestion := cg, incarnation.send_cold := { c.incarnation.send_cold with ep_seg_sent := ep_s } }
      hinv hle hspan (by rw [hm]; exact hmss)
  by_cases hgt : ack > c.incarnation.congestion.recover
  · have hfin : ∃ pe : U64, arrive.Conn.finish_fast_recovery bR bM eR eM c1 ack =
        ok { c1 with
          incarnation.congestion := { c1.incarnation.congestion with round_end := c1.incarnation.send.max },
          incarnation.send_cold := { c1.incarnation.send_cold with
            prev_loss_start := ack, prev_loss_end := pe,
            sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 } } := by
      rw [TcpEffect.finish_fast_recovery_eq]
      exact ⟨TcpEffect.finishFastRecoveryEnd c1 ack, rfl⟩
    obtain ⟨pe, hpe⟩ := hfin
    set c2 : conn.Conn B E :=
      { c1 with
        incarnation.congestion := { c1.incarnation.congestion with round_end := c1.incarnation.send.max },
        incarnation.send_cold := { c1.incarnation.send_cold with
          prev_loss_start := ack, prev_loss_end := pe,
          sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 } }
    obtain ⟨c', hc', hc'eq, hdef', hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c2
    have hrec := (TcpEffect.recovery_ack_effect bR bM eR eM c acked ack c').mpr
      (.exited hep hcg hc1 hgt hpe hc')
    refine ⟨c', hrec, ?_, by rw [hdef']; dsimp only [c2]; rw [hc1eq], fun _ => hsync', fun h => ?_⟩
    · rw [hc'eq]; dsimp only [c2]; rw [hc1eq]
    · rw [hc'eq]; dsimp only [c2]; exact hwf2 (hwf1 _ h)
  · have hrec := (TcpEffect.recovery_ack_effect bR bM eR eM c acked ack c1).mpr
      (.stayed hep hcg hc1 (Nat.le_of_not_lt hgt))
    refine ⟨c1, hrec, ?_, by rw [hc1eq], fun hs hz => ?_, fun h => hwf2 (hwf1 _ h)⟩
    · rw [hc1eq]
    · rw [hc1eq] at hz ⊢; exact hs hz

#print axioms arrive_recovery_ack_spec

end TcpLayerTopDataCong
