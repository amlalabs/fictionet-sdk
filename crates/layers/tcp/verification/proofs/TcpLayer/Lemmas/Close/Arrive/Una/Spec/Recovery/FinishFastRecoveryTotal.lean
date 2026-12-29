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
import TcpLayer.Lemmas.Scoreboard.FirstHoleTotal
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Congestion.SackWindow
import TcpLayer.Effect.Arrive.SackRecovery
import TcpLayer.Effect.Arrive.RecoveryAcked
import TcpLayer.Effect.Arrive.FinishFastRecovery

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopCloseArriveUnaSpec: SACK recovery, recovery_acked and recovery_ack total specs -/

/-! ## 2. SACK recovery (`sack_recovery`, `recovery_acked`, `recovery_ack`) -/

private theorem sack_window_total_spec (c : congestion.Congestion) (flight pipe : U64) :
    ∃ cw' : U64, congestion.sack_window c flight pipe = ok { c with cwnd := cw' } ∧
      cw'.val ≤ c.cwnd.val ∧ min c.cwnd.val c.ssthresh.val ≤ cw'.val := by
  obtain ⟨i, hi, _⟩ := seq_sub0_spec flight pipe
  obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists c.cwnd (core.num.U64.saturating_add c.ssthresh i)
  refine ⟨i2, (TcpEffect.Congestion.sack_window_effect _ _ _ _).mpr ⟨i, i2, hi, hi2, rfl⟩, by rw [hi2v]; exact Nat.min_le_left _ _, ?_⟩
  rw [hi2v, core.num.U64.saturating_add_val_eq]
  have bound : c.ssthresh.val ≤ UScalar.max .U64 := by scalar_tac
  omega

theorem sack_recovery_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' rm' : U64),
      arrive.Conn.sack_recovery iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.send_cold := { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 } } ∧
      cw'.val ≤ c.incarnation.congestion.cwnd.val ∧
      (c.incarnation.resend = conn.Resend.First → rs = conn.Resend.First) ∧
      min c.congestion.cwnd.val c.congestion.ssthresh.val ≤ cw'.val := by
  obtain ⟨edge, hedge, _⟩ := runs_lost_edge_total eR eM lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val
    (TcpLayerSackInv.runsInv_mono hsacked (Nat.le_succ _) (Nat.le_refl _)) hmax_lim c.incarnation.congestion.mss hwf.1
  obtain ⟨pipe, hpipe, hpipe_le⟩ := runs_pipe_total eR eM lwE c.sacked c.incarnation.send.una c.incarnation.send.max edge
    c.incarnation.send_cold.rxt (TcpLayerSackInv.runsInv_mono hsacked (Nat.le_succ _) (Nat.le_refl _)) huna_max hmax_lim
  obtain ⟨fl, hfl, _⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
  have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by
    rw [TcpEffect.Congestion.flight_eq]; exact hfl
  obtain ⟨cw', hcw', hcwle, floor⟩ := sack_window_total_spec c.incarnation.congestion fl pipe
  have hcw'_eq : ({ c.incarnation.congestion with cwnd := cw' } : congestion.Congestion) =
      { c.incarnation.congestion with cwnd := cw' } := rfl
  cases hrs : c.incarnation.resend with
  | First =>
    exact ⟨conn.Resend.First, cw', c.incarnation.send_cold.room,
      (TcpEffect.sack_recovery_effect iR iM eR eM c _).mpr (.keep_first hedge hpipe hflight hcw' hrs),
      hcwle, (fun _ => rfl), floor⟩
  | No | Lost =>
    have hnf : c.incarnation.resend ≠ conn.Resend.First := by rw [hrs]; intro h; cases h
    by_cases hbud : c.incarnation.send_cold.ep_seg_budget ≤ c.incarnation.send_cold.ep_seg_sent
    · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room,
        (TcpEffect.sack_recovery_effect iR iM eR eM c _).mpr
          (.budget_exhausted hedge hpipe hflight hcw' hnf hbud),
        hcwle, (fun h => by cases h), floor⟩
    · have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hm := hwf.1
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.incarnation.congestion.mss) (by rw [u64_max_eq]; omega))
      by_cases hlt : c.incarnation.congestion.ssthresh < pm
      · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room,
          (TcpEffect.sack_recovery_effect iR iM eR eM c _).mpr
            (.window_full hedge hpipe hflight hcw' hnf (Nat.lt_of_not_le hbud) hpm hlt),
          hcwle, (fun h => by cases h), floor⟩
      · obtain ⟨i1, hi1, _⟩ := TcpEffect.max64_exists c.incarnation.send.una c.incarnation.send_cold.rxt
        obtain ⟨a, b, hfh, -⟩ := TcpLayerScoreboard.runs_first_hole_total lwE c.sacked hsacked.len_le i1 edge
        by_cases hge : b ≤ a
        · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room,
            (TcpEffect.sack_recovery_effect iR iM eR eM c _).mpr
              (.no_hole hedge hpipe hflight hcw' hnf (Nat.lt_of_not_le hbud) hpm
                (Nat.le_of_not_lt hlt) hi1 hfh hge),
            hcwle, (fun h => by cases h), floor⟩
        · have hge_pm : pm.val ≤ c.incarnation.congestion.ssthresh.val := by
            have : ¬ (c.incarnation.congestion.ssthresh.val < pm.val) := hlt; omega
          obtain ⟨i4, hi4, _⟩ := ok_of_spec
            (UScalar.sub_spec (x := c.incarnation.congestion.ssthresh) (y := pipe) (by omega))
          exact ⟨conn.Resend.Lost, cw', i4,
            (TcpEffect.sack_recovery_effect iR iM eR eM c _).mpr
              (.resend_lost hedge hpipe hflight hcw' hnf (Nat.lt_of_not_le hbud) hpm
                (Nat.le_of_not_lt hlt) hi1 hfh (Nat.lt_of_not_le hge) hi4),
            hcwle, (fun h => by cases h), floor⟩

theorem recovery_acked_total_keep (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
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
      ka = c.incarnation.karn.active := by
  cases hrec : c.incarnation.congestion.recovery with
  | None | Timeout =>
    have hnf : c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast := by
      rw [hrec]; intro h; cases h
    refine ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
      c.incarnation.send_cold,
      (TcpEffect.recovery_acked_effect iR iM eR eM c _).mpr (.not_fast hnf),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Fast =>
    cases hrep : c.incarnation.congestion.repair with
    | Sack =>
      obtain ⟨rs, cw', rm', hsr, _, _⟩ :=
        sack_recovery_total_spec iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
      exact ⟨rs, cw', c.incarnation.karn.active,
        { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 },
        (TcpEffect.recovery_acked_effect iR iM eR eM c _).mpr (.sack hrec hrep hsr),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Partial =>
      by_cases reached : c.incarnation.send_cold.rxt ≤ c.incarnation.send.una
      · exact ⟨conn.Resend.First, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          (TcpEffect.recovery_acked_effect iR iM eR eM c _).mpr (.partial_resend hrec hrep reached),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          (TcpEffect.recovery_acked_effect iR iM eR eM c _).mpr
            (.partial_no_resend hrec hrep (Nat.lt_of_not_le reached)),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem finish_fast_recovery_total (c : conn.Conn B E) (ack : U64) :
    ∃ windowEnd : U64,
      arrive.Conn.finish_fast_recovery iR iM eR eM c ack =
        ok { c with
          incarnation.congestion.round_end := c.incarnation.send.max,
          incarnation.send_cold.prev_loss_start := ack,
          incarnation.send_cold.prev_loss_end := windowEnd,
          incarnation.send_cold.sack_resent := 0#u64,
          incarnation.send_cold.ep_seg_budget := 0#u64,
          incarnation.send_cold.ep_seg_sent := 0#u64,
          incarnation.send_cold.sack_dups := 0#u8 } :=
  ⟨TcpEffect.finishFastRecoveryEnd c ack, TcpEffect.finish_fast_recovery_eq iR iM eR eM c ack⟩

end ConnUna
end TcpLayerTopCloseArriveUnaSpec
