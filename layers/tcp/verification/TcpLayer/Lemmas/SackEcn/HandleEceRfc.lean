import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpSegmentRfc
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import Sockets.Spec.Core
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Arrive.HandleEce

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSackEcn

/-- Abstract real-arithmetic `TcpProtoSpec.Cubic.State` view of a `conn.Conn`'s
congestion and CUBIC fields. Written as a local notation so no theorem signature
mentions a package-local definition (required by `#rfc_acceptance`). -/
local notation "cubicState⟦" c "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     inTimeout := match congestion.Congestion.recovery (conn.Incarnation.congestion (conn.Conn.incarnation c)) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

/-! ## 7. `handle_ece_rfc` (RFC 3168 §6.1.2 / RFC 5681 / RFC 9438 §4.6) -/

/-- RFC 3168 §§5, 6.1.2, RFC 5681, and RFC 9438 §4.6: handle at most one
ECE response per window of transmitted data. A sent FIN contributes a
sequence number but no data. When the prior reduction is still outstanding
or there is no new data beyond the marker, the connection is unchanged.
Otherwise set CWR and advance the marker to the data end. At the minimum
window, hold the retransmit timer. Above it, reduce the congestion window
and threshold according to Reno or CUBIC. While our SYN is unacknowledged
(SND.UNA = ISS) nothing we sent was ECN-Capable (§6.1.1), so the connection
is unchanged. -/
theorem handle_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c') :
    let dataEnd := match c.incarnation.send.fin with
      | .Sent _ => core.num.U64.saturating_sub c.incarnation.send.max 1#u64
      | _ => c.incarnation.send.max
    ((c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨ dataEnd.val ≤ c.incarnation.ecn.reduced_until.val) → c' = c) ∧
    (c.incarnation.send.una ≠ c.incarnation.send.iss →
      c.incarnation.ecn.reduced_until.val ≤ c.incarnation.send.una.val → c.incarnation.ecn.reduced_until.val < dataEnd.val →
      c'.incarnation.ecn.cwr_owed = true ∧
      c'.incarnation.ecn.reduced_until = dataEnd ∧
      (c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val →
        c'.incarnation.ecn.timer_hold = true ∧
        ∃ rto, conn.Conn.rto_ms iR iM eR eM c = ok rto ∧
          ((c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
            (core.num.U64.saturating_add c.now rto).val > c.incarnation.timers.retransmit.val →
            c'.incarnation.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
            c'.incarnation.timers.wake.val ≤ c'.incarnation.timers.retransmit.val) ∧
          ((c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) →
            (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val →
            c'.incarnation.timers = c.incarnation.timers)) ∧
      (c.incarnation.congestion.mss.val < c.incarnation.congestion.cwnd.val →
        c'.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.cwnd.val ∧
        c'.incarnation.congestion.ssthresh.val ≤ c.incarnation.congestion.ssthresh.val ∧
        (c.settings.algorithm = congestion.Algorithm.Reno →
          c'.incarnation.congestion.cwnd.val = max (c.incarnation.congestion.cwnd.val / 2) c.incarnation.congestion.mss.val ∧
          c'.incarnation.congestion.ssthresh.val =
            min (min c.incarnation.congestion.ssthresh.val
              (TcpProtoSpec.lossThreshold (c.incarnation.send.max.val - c.incarnation.send.una.val) c.incarnation.congestion.mss.val))
              (max (c.incarnation.congestion.cwnd.val / 2) c.incarnation.congestion.mss.val)) ∧
        (c.settings.algorithm = congestion.Algorithm.Cubic →
          ∃ s_rfc : TcpProtoSpec.Cubic.State,
            TcpProtoSpec.Cubic.EceDecreaseOk cubicState⟦c⟧ ((c.incarnation.send.max.val - c.incarnation.send.una.val : Nat) : ℝ) s_rfc ∧
            s_rfc.wMax - 1 < (c'.incarnation.cc.cubic.w_max.val : ℝ) ∧ (c'.incarnation.cc.cubic.w_max.val : ℝ) ≤ s_rfc.wMax ∧
            (c'.incarnation.cc.cubic.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
            (c'.incarnation.congestion.cwnd.val : ℝ) ≤ s_rfc.cwnd ∧
            (c'.incarnation.congestion.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
            c'.incarnation.cc.cubic.epoch_active = false))) ∧
    (c.incarnation.send.una = c.incarnation.send.iss → c' = c) := by
  cases (TcpEffect.handle_ece_effect iR iM eR eM c c').mp h with
  | guarded data_end_ok hguard =>
    rw [TcpLayerTier1.eceDataEnd_read] at data_end_ok
    obtain rfl := ok_inj data_end_ok
    refine ⟨fun _ => rfl, fun hne h1 h2 => ?_, fun _ => rfl⟩
    change c.incarnation.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd c.incarnation.send).val at h2
    rcases hguard with hi | hl | hd
    · exact absurd hi hne
    · have hl' : c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val := hl
      omega
    · have hd' : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val := hd
      omega
  | @minCwnd dataEnd flight newSsthresh self1 _ data_end_ok not_iss past_reduced more_data flight_ok cwnd_le_mss timer _ refresh_ok =>
    rw [TcpLayerTier1.eceDataEnd_read] at data_end_ok
    obtain rfl := ok_inj data_end_ok
    rw [TcpEffect.Congestion.flight_eq] at flight_ok
    have hfv := sub0_val flight_ok
    have hcwnd_lev : c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val := cwnd_le_mss
    have hnotg : ¬ (c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val) := by
      rintro (hl | hd) <;> [exact absurd hl (Nat.not_lt_of_le past_reduced); exact absurd hd (Nat.not_le_of_gt more_data)]
    refine ⟨fun hg => absurd hg hnotg, fun _ _ _ => ?_, fun hi => absurd hi not_iss⟩
    obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ refresh_ok
    let rto := TcpEffect.rtoMs c
    have hrto_c : conn.Conn.rto_ms iR iM eR eM c = ok rto := TcpEffect.rto_ms_eq iR iM eR eM c
    have hst : self1.ecn.cwr_owed = true ∧ self1.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.incarnation.send ∧
        self1.ecn.timer_hold = true ∧
        (((c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
            (core.num.U64.saturating_add c.now rto).val > c.incarnation.timers.retransmit.val →
            self1.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
            self1.timers.wake.val ≤ self1.timers.retransmit.val) ∧
          ((c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) →
            (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val →
            self1.timers = c.incarnation.timers)) := by
      cases timer with
      | rearm rearm_needed set_ok =>
        obtain ⟨t, ht_eq, hret, hwake⟩ := set_retransmit_spec iR iM eR eM _ _ _ set_ok
        rw [ht_eq]
        refine ⟨rfl, rfl, rfl, fun _ => ⟨hret, by rw [hret]; exact hwake⟩, fun hnf hle => ?_⟩
        rcases rearm_needed with ⟨hfar, notHeld⟩ | hgt
        · rcases hnf with finite | held
          · exact (finite hfar).elim
          · rw [held] at notHeld; cases notHeld
        · change c.incarnation.timers.retransmit.val < (core.num.U64.saturating_add c.now rto).val at hgt
          omega
      | keep no_rearm =>
        refine ⟨rfl, rfl, rfl, fun hor => ?_, fun _ _ => rfl⟩
        rcases hor with hfar | hgt
        · rcases no_rearm.1 with finite | held
          · exact (finite hfar.1).elim
          · rw [held] at hfar; cases hfar.2
        · change c.incarnation.timers.retransmit.val < (core.num.U64.saturating_add c.now rto).val at hgt
          have hle : (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val := no_rearm.2
          omega
    rw [hm]
    exact ⟨hst.1, hst.2.1, fun _ => ⟨hst.2.2.1, rto, hrto_c, hst.2.2.2.1, hst.2.2.2.2⟩, fun hgt => by omega⟩
  | @aboveMss dataEnd flight cg cc _ data_end_ok not_iss past_reduced more_data flight_ok mss_lt_cwnd cc_step refresh_ok =>
    rw [TcpLayerTier1.eceDataEnd_read] at data_end_ok
    obtain rfl := ok_inj data_end_ok
    rw [TcpEffect.Congestion.flight_eq] at flight_ok
    have hfv := sub0_val flight_ok
    have hcwnd_gtv : c.incarnation.congestion.mss.val < c.incarnation.congestion.cwnd.val := mss_lt_cwnd
    have hnotg : ¬ (c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val) := by
      rintro (hl | hd) <;> [exact absurd hl (Nat.not_lt_of_le past_reduced); exact absurd hd (Nat.not_le_of_gt more_data)]
    refine ⟨fun hg => absurd hg hnotg, fun _ _ _ => ?_, fun hi => absurd hi not_iss⟩
    obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ refresh_ok
    rw [hm]
    refine ⟨rfl, rfl, fun hle => by omega, fun _ => ?_⟩
    cases cc_step with
    | @reno half threshold halg hhalf hthresh =>
      have hhalfv := (div_ok c.incarnation.congestion.cwnd 2#u64 half hhalf).2
      have hthv := loss_threshold_val flight c.incarnation.congestion.mss threshold hthresh
      refine ⟨?_, ?_, fun hreno => ?_, fun hcubic => by rw [halg] at hcubic; cases hcubic⟩
      · show (TcpEffect.greater half c.incarnation.congestion.mss).val ≤ c.incarnation.congestion.cwnd.val
        rw [TcpEffect.greater_val, hhalfv]
        exact Nat.max_le.mpr ⟨Nat.div_le_self _ _, by omega⟩
      · show (TcpEffect.lesser (TcpEffect.lesser c.incarnation.congestion.ssthresh threshold)
            (TcpEffect.greater half c.incarnation.congestion.mss)).val ≤ c.incarnation.congestion.ssthresh.val
        rw [TcpEffect.lesser_val, TcpEffect.lesser_val]
        exact le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      · show (TcpEffect.greater half c.incarnation.congestion.mss).val = _ ∧
            (TcpEffect.lesser (TcpEffect.lesser c.incarnation.congestion.ssthresh threshold)
              (TcpEffect.greater half c.incarnation.congestion.mss)).val = _
        rw [TcpEffect.greater_val, TcpEffect.lesser_val, TcpEffect.lesser_val, TcpEffect.greater_val,
          hhalfv, hthv, hfv]
        exact ⟨rfl, rfl⟩
    | @cubic c1 cb halg hc1 =>
      have hece := TcpLayerCubic.cubic_on_ece_rfc c.incarnation.congestion c1 c.incarnation.cc.cubic cb flight hc1
      rw [hfv] at hece
      obtain ⟨s_rfc, h1, h2, h3, h4, _, h6, _, h8, _, _, h11⟩ := hece
      have hcw_le : (TcpEffect.lesser c.incarnation.congestion.cwnd c1.cwnd).val ≤ c.incarnation.congestion.cwnd.val := by
        rw [TcpEffect.lesser_val]; exact Nat.min_le_left _ _
      have hss_le : (TcpEffect.lesser c.incarnation.congestion.ssthresh c1.ssthresh).val ≤ c.incarnation.congestion.ssthresh.val := by
        rw [TcpEffect.lesser_val]; exact Nat.min_le_left _ _
      have hcw_le' : ((TcpEffect.lesser c.incarnation.congestion.cwnd c1.cwnd).val : ℝ) ≤ s_rfc.cwnd := by
        have hle : (TcpEffect.lesser c.incarnation.congestion.cwnd c1.cwnd).val ≤ c1.cwnd.val := by
          rw [TcpEffect.lesser_val]; exact Nat.min_le_right _ _
        exact le_trans (by exact_mod_cast hle) h6
      have hss_le' : ((TcpEffect.lesser c.incarnation.congestion.ssthresh c1.ssthresh).val : ℝ) ≤ s_rfc.ssthresh := by
        have hle : (TcpEffect.lesser c.incarnation.congestion.ssthresh c1.ssthresh).val ≤ c1.ssthresh.val := by
          rw [TcpEffect.lesser_val]; exact Nat.min_le_right _ _
        exact le_trans (by exact_mod_cast hle) h8
      refine ⟨hcw_le, hss_le, fun hreno => ?_,
        fun _ => ⟨s_rfc, h1, h2, h3, h4, hcw_le', hss_le', h11⟩⟩
      rw [halg] at hreno
      cases hreno

end TcpLayerSackEcn
