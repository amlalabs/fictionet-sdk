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
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rename_i hguard
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
    refine ⟨fun _ => (ok_inj h).symm, fun hne h1 h2 => ?_, fun _ => (ok_inj h).symm⟩
    change c.incarnation.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd c.incarnation.send).val at h2
    rcases hguard with (hi | hl) | hd
    · exact absurd hi hne
    · have hl' : c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val := hl
      omega
    · have hd' : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val := hd
      omega
  · rename_i hnoguard
    have hnotg : ¬ (c.incarnation.send.una.val < c.incarnation.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤ c.incarnation.ecn.reduced_until.val) := by
      intro hg; apply hnoguard
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hg with hg | hg
      · exact Or.inl (Or.inr hg)
      · exact Or.inr hg
    have hnoiss : c.incarnation.send.una ≠ c.incarnation.send.iss := by
      intro hi; apply hnoguard
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl hi)
    obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
    rw [TcpEffect.Congestion.flight_eq] at hflight
    have hfv := sub0_val hflight
    refine ⟨fun hg => absurd hg hnotg, fun _ _ _ => ?_, fun hi => absurd hi hnoiss⟩
    split at h
    · rename_i hcwnd_le
      have hcwnd_lev : c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val := hcwnd_le
      obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨⟨i1, cc1⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      have hrto_c : conn.Conn.rto_ms iR iM eR eM c = ok rto := by
        rw [rto_ms_congr_rtt iR iM eR eM c _ rfl]; exact hrto
      have hst : self1.ecn.cwr_owed = true ∧ self1.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.incarnation.send ∧
          self1.ecn.timer_hold = true ∧
          (((c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
              (core.num.U64.saturating_add c.now rto).val > c.incarnation.timers.retransmit.val →
              self1.timers.retransmit = core.num.U64.saturating_add c.now rto ∧
              self1.timers.wake.val ≤ self1.timers.retransmit.val) ∧
            ((c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) →
              (core.num.U64.saturating_add c.now rto).val ≤ c.incarnation.timers.retransmit.val →
              self1.timers = c.incarnation.timers)) := by
        split at hself1
        · rename_i hcond
          obtain ⟨t, ht_eq, hret, hwake⟩ := set_retransmit_spec iR iM eR eM _ _ _ hself1
          rw [ht_eq]
          refine ⟨rfl, rfl, rfl, fun _ => ⟨hret, by rw [hret]; exact hwake⟩, fun hnf hle => ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hcond
          rcases hcond with ⟨hfar, notHeld⟩ | hgt
          · rcases hnf with finite | held
            · exact (finite hfar).elim
            · exact (notHeld held).elim
          · have : c.incarnation.timers.retransmit.val < (core.num.U64.saturating_add c.now rto).val := hgt
            omega
        · rename_i hcond
          have heq := ok_inj hself1
          subst heq
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', not_or] at hcond
          refine ⟨rfl, rfl, rfl, fun hor => ?_, fun _ _ => rfl⟩
          rcases hor with hfar | hgt
          · exact (hcond.1 ⟨hfar.1, by simp [hfar.2]⟩).elim
          · exact absurd (show core.num.U64.saturating_add c.now rto > c.incarnation.timers.retransmit from hgt) hcond.2
      rw [hm]
      exact ⟨hst.1, hst.2.1, fun _ => ⟨hst.2.2.1, rto, hrto_c, hst.2.2.2.1, hst.2.2.2.2⟩, fun hgt => by omega⟩
    · rename_i hcwnd_gt
      have hcwnd_gtv : c.incarnation.congestion.mss.val < c.incarnation.congestion.cwnd.val := by
        have : ¬ (c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val) := hcwnd_gt; omega
      obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, ch, cb_out⟩, halgo, h⟩ := bind_ok_inv h
      obtain ⟨m, hm⟩ := refresh_cold_mask_eq iR iM eR eM _ _ h
      rw [hm]
      refine ⟨rfl, rfl, fun hle => by omega, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · cases hca : c.settings.algorithm <;> rw [hca] at halgo
        · obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
          obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
          obtain ⟨th, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i8, -, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hcw : ci = nc := (Prod.mk.inj heq).1.symm
          have hi6v := (div_ok c.incarnation.congestion.cwnd 2#u64 i6 hi6).2
          have hncv := TcpEffect.max64_val hnc
          rw [hcw, hncv, hi6v]
          exact Nat.max_le.mpr ⟨Nat.div_le_self _ _, by omega⟩
        · obtain ⟨⟨c1, cb⟩, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, -, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hcw : ci = i6 := (Prod.mk.inj heq).1.symm
          have hi6v := TcpEffect.min64_val hi6
          rw [hcw, hi6v]; exact Nat.min_le_left _ _
      · cases hca : c.settings.algorithm <;> rw [hca] at halgo
        · obtain ⟨i6, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨nc, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨th, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i8, hi8, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hss : ci1 = i8 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          have hi7v := TcpEffect.min64_val hi7
          have hi8v := TcpEffect.min64_val hi8
          rw [hss, hi8v, hi7v]
          exact le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
        · obtain ⟨⟨c1, cb⟩, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i6, -, halgo⟩ := bind_ok_inv halgo
          obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
          have heq := ok_inj halgo
          have hss : ci1 = i7 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          have hi7v := TcpEffect.min64_val hi7
          rw [hss, hi7v]; exact Nat.min_le_left _ _
      · intro hreno
        rw [hreno] at halgo
        obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
        have hi6v := (div_ok c.incarnation.congestion.cwnd 2#u64 i6 hi6).2
        obtain ⟨nc, hnc, halgo⟩ := bind_ok_inv halgo
        have hncv := TcpEffect.max64_val hnc
        obtain ⟨th, hth, halgo⟩ := bind_ok_inv halgo
        have hthv := loss_threshold_val flight c.incarnation.congestion.mss th hth
        obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
        have hi7v := TcpEffect.min64_val hi7
        obtain ⟨i8, hi8, halgo⟩ := bind_ok_inv halgo
        have hi8v := TcpEffect.min64_val hi8
        have heq := ok_inj halgo
        have hcw : ci = nc := (Prod.mk.inj heq).1.symm
        have hss : ci1 = i8 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        dsimp only
        rw [hcw, hss, hi8v, hi7v, hncv, hi6v, hthv, hfv]
        exact ⟨rfl, rfl⟩
      · intro hcubic
        rw [hcubic] at halgo
        obtain ⟨⟨c1, cb⟩, hc1, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i6, hi6, halgo⟩ := bind_ok_inv halgo
        obtain ⟨i7, hi7, halgo⟩ := bind_ok_inv halgo
        have hi6v := TcpEffect.min64_val hi6
        have hi7v := TcpEffect.min64_val hi7
        have heq := ok_inj halgo
        have hcw : ci = i6 := (Prod.mk.inj heq).1.symm
        have hss : ci1 = i7 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        have hcb : cb_out.cubic = cb := by
          simp only [Prod.mk.injEq] at heq
          exact congrArg conn.Cc.cubic heq.2.2.2.2.2.2.2.2.2.symm
        have hece := TcpLayerCubic.cubic_on_ece_rfc c.incarnation.congestion c1 c.incarnation.cc.cubic cb flight hc1
        rw [hfv] at hece
        obtain ⟨s_rfc, h1, h2, h3, h4, _, h6, _, h8, _, _, h11⟩ := hece
        refine ⟨s_rfc, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hcb] using h2
        · simpa [hcb] using h3
        · simpa [hcb] using h4
        · have hle : ci.val ≤ c1.cwnd.val := by rw [hcw, hi6v]; exact Nat.min_le_right _ _
          exact le_trans (by exact_mod_cast hle) h6
        · have hle : ci1.val ≤ c1.ssthresh.val := by rw [hss, hi7v]; exact Nat.min_le_right _ _
          exact le_trans (by exact_mod_cast hle) h8
        · simpa [hcb] using h11

end TcpLayerSackEcn
