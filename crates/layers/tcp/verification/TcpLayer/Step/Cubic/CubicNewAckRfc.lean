import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicNewAckNonfast
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpProtoSpec.HyStart

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerCubic

local notation "cb⟦" c ", " cb "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd c).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh c).val : ℝ),
     smss := ((congestion.Congestion.mss c).val : ℝ),
     wMax := ((congestion.Cubic.w_max cb).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior cb).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch cb).val : ℝ),
     wEst := ((congestion.Cubic.w_est cb).val : ℝ),
     k := ((congestion.Cubic.k_ms cb).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch cb).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active cb,
     fastConvergence := congestion.Cubic.fast_convergence cb,
     inTimeout := match congestion.Congestion.recovery c with
       | .Timeout => true
       | _ => false } : TcpProtoSpec.Cubic.State)

/-- When the application-limited period `limited_since` keeps began, in seconds. -/
local notation "since⟦" cb "⟧" =>
  (if (congestion.Cubic.limited_since cb).val = 2 ^ 64 - 1 then none
   else some (((congestion.Cubic.limited_since cb).val : ℝ) / 1000) : Option ℝ)

/-- The first application-limited ACK begins the period, a later one keeps its beginning, and it
stays within the stage. -/
private theorem limited_ack (te now : ℕ) (ls ls' : U64) (known : now < 2 ^ 64 - 1)
    (kept : ls'.val = min ls.val now) :
    (if ls'.val = 2 ^ 64 - 1 then none else some ((ls'.val : ℝ) / 1000) : Option ℝ) =
      TcpProtoSpec.Cubic.limitedSinceAfter
        (if ls.val = 2 ^ 64 - 1 then none else some ((ls.val : ℝ) / 1000)) ((now : ℝ) / 1000)
        true ∧
    (TcpProtoSpec.Cubic.LimitedInStage ((te : ℝ) / 1000) ((now : ℝ) / 1000)
        (if ls.val = 2 ^ 64 - 1 then none else some ((ls.val : ℝ) / 1000)) →
      TcpProtoSpec.Cubic.LimitedInStage ((te : ℝ) / 1000) ((now : ℝ) / 1000)
        (if ls'.val = 2 ^ 64 - 1 then none else some ((ls'.val : ℝ) / 1000))) := by
  have open_ : ls'.val ≠ 2 ^ 64 - 1 := by omega
  have value : (if ls'.val = 2 ^ 64 - 1 then none else some ((ls'.val : ℝ) / 1000) : Option ℝ) =
      TcpProtoSpec.Cubic.limitedSinceAfter
        (if ls.val = 2 ^ 64 - 1 then none else some ((ls.val : ℝ) / 1000)) ((now : ℝ) / 1000)
        true := by
    unfold TcpProtoSpec.Cubic.limitedSinceAfter
    rw [ite_eq_right open_, ite_eq_left rfl, kept]
    by_cases far : ls.val = 2 ^ 64 - 1
    · rw [ite_eq_left far, show min ls.val now = now by omega]
      rfl
    · rw [ite_eq_right far, Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 1000)]
      rfl
  refine ⟨value, fun inStage => ⟨inStage.1, fun s at_ => ?_⟩⟩
  rw [value] at at_
  unfold TcpProtoSpec.Cubic.limitedSinceAfter at at_
  rw [ite_eq_left rfl] at at_
  by_cases far : ls.val = 2 ^ 64 - 1
  · rw [ite_eq_left far] at at_
    cases at_
    exact ⟨inStage.1, le_refl _⟩
  · rw [ite_eq_right far] at at_
    cases at_
    exact ⟨le_min (inStage.2 _ (ite_eq_right far)).1 inStage.1, min_le_right _ _⟩

/-- `t` leaves the open application-limited period out when `t_epoch` moves on by it. -/
private theorem elapsed (te te' now : ℕ) (ls : U64) (fits : now ≤ 2 ^ 64 - 1)
    (moved : te' = min (te + (now - ls.val)) (2 ^ 64 - 1))
    (inStage : TcpProtoSpec.Cubic.LimitedInStage ((te : ℝ) / 1000) ((now : ℝ) / 1000)
      (if ls.val = 2 ^ 64 - 1 then none else some ((ls.val : ℝ) / 1000))) :
    TcpProtoSpec.Cubic.ElapsedOk ((te : ℝ) / 1000) ((now : ℝ) / 1000)
      (if ls.val = 2 ^ 64 - 1 then none else some ((ls.val : ℝ) / 1000))
      (((now - te' : ℕ) : ℝ) / 1000) ∧ te' ≤ now := by
  have below {a b : ℕ} (le : (a : ℝ) / 1000 ≤ (b : ℝ) / 1000) : a ≤ b := by
    rw [div_le_div_iff_of_pos_right (by norm_num)] at le
    exact_mod_cast le
  have began := below inStage.1
  unfold TcpProtoSpec.Cubic.ElapsedOk
  by_cases far : ls.val = 2 ^ 64 - 1
  · have same : te' = te := by omega
    rw [ite_eq_left far, same, Nat.cast_sub began]
    exact ⟨by simp only [Option.elim]; ring, began⟩
  · obtain ⟨after, before⟩ := inStage.2 _ (ite_eq_right far)
    have after := below after
    have before := below before
    have left_ : now - te' = ls.val - te := by omega
    rw [ite_eq_right far, left_, Nat.cast_sub after]
    exact ⟨by simp only [Option.elim]; ring, by omega⟩

/-- RFC 9438 §§4.2–4.5, 4.10, and 5.8: `congestion.cubic_new_ack` refines the
real-arithmetic RFC 9438 specification across all phases:
- fast recovery exit (`cwnd := ssthresh`, `epoch_active := false`);
- application-limited ACKs (`AppLimitedCwndOk` and `AppLimitedOk`; the stage, `W_est` and the
  rest of its state stay, and `limited_since` keeps the time of the first such ACK,
  `limitedSinceAfter`);
- slow start (`SlowStartOk` on the non-saturating range, with HyStart++'s Conservative Slow
  Start increase `TcpProtoSpec.HyStart.cssIncrease` within one octet of its real value,
  `epoch_active := false`);
- congestion avoidance: in a running stage `t` leaves the application-limited period out
  (`ElapsedOk`; `t_epoch` moves on by it); epoch initialization (exact `K = 0` when `W_max ≤ cwnd`, 1 ms error bound against `cubicK` when `cwnd < W_max`), `W_est` update
  (zero-drift conservation & `< 1` byte bound against `wEstStep`), Reno-friendly
  region (`RenoFriendlyOk`), and concave/convex region (strict `< 1` byte
  `targetWindow` refinement and zero-drift `caIncrement` accumulator).

RFC 9438 section 4.2: "The elapsed time _t_ in Figure 1 MUST NOT include periods during which
_cwnd_ has not been updated due to application-limited behavior". It does not say when such a
period begins. That it begins at the first application-limited ACK is our reading, not the
RFC's. Linux 6.12 (`cubictcp_cwnd_event`, `net/ipv4/tcp_cubic.c`) leaves out only idle time,
from the last send to the restart, so it counts more in `t` than this.

This is about the ACKs that come here. An ACK with ECN-Echo in a window already reduced does
not; if it is the last one before an idle time, that time counts in `t`, which section 4.2
forbids (`rfc/tcp/DEVIATIONS.md`). -/
theorem cubic_new_ack_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb'))
    (hcwnd : c.cwnd.val ≤ 65535 * 2 ^ 14)
    (hmss : c.mss.val ≤ 65535 * 2 ^ 14)
    (hacked : acked.val ≤ 65535 * 2 ^ 14)
    (ht : now.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    ((c.recovery ≠ congestion.Recovery.Fast ∨ c.recover.val < ack.val) →
      c'.recovery = congestion.Recovery.None) ∧
    c'.duplicate_acks.val = 0 ∧
    (c.recovery = congestion.Recovery.Fast →
      (c.recover.val < ack.val → c'.cwnd = c.ssthresh) ∧ cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = true →
      TcpProtoSpec.Cubic.AppLimitedCwndOk c.cwnd.val c'.cwnd.val ∧
      TcpProtoSpec.Cubic.AppLimitedOk c.cwnd.val ((cb.t_epoch.val : ℝ) / 1000) 0
        cb.epoch_active c'.cwnd.val ((cb'.t_epoch.val : ℝ) / 1000) cb'.epoch_active ∧
      cb'.epoch_active = cb.epoch_active ∧
      cb'.w_est = cb.w_est ∧ cb'.est_rem = cb.est_rem ∧ cb'.cwnd_cnt = cb.cwnd_cnt ∧
      cb'.cwnd_prior = cb.cwnd_prior ∧ cb'.w_max = cb.w_max ∧ cb'.k_ms = cb.k_ms ∧
      cb'.cwnd_epoch = cb.cwnd_epoch ∧
      cb'.limited_since.val = min cb.limited_since.val now.val ∧
      (now.val < 2 ^ 64 - 1 →
        since⟦cb'⟧ = TcpProtoSpec.Cubic.limitedSinceAfter since⟦cb⟧ ((now.val : ℝ) / 1000) true ∧
        (TcpProtoSpec.Cubic.LimitedInStage ((cb.t_epoch.val : ℝ) / 1000) ((now.val : ℝ) / 1000)
            since⟦cb⟧ →
          TcpProtoSpec.Cubic.LimitedInStage ((cb'.t_epoch.val : ℝ) / 1000)
            ((now.val : ℝ) / 1000) since⟦cb'⟧))) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val ≤ c.ssthresh.val →
      c'.cwnd.val = min (c.cwnd.val +
        (if c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615
          then TcpProtoSpec.HyStart.cssIncrease acked.val c.mss.val
          else min acked.val c.mss.val)) (65535 * 2 ^ 14) ∧
      (c.cwnd.val + min acked.val c.mss.val ≤ 65535 * 2 ^ 14 →
        (¬ (c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615) →
          TcpProtoSpec.Cubic.SlowStartOk false c.cwnd.val c.ssthresh.val c.mss.val acked.val
            c'.cwnd.val) ∧
        (c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615 →
          (c'.cwnd.val : ℝ) ≤ c.cwnd.val + min (acked.val : ℝ) (c.mss.val : ℝ) / 4 ∧
          (c.cwnd.val : ℝ) + min (acked.val : ℝ) (c.mss.val : ℝ) / 4 < c'.cwnd.val + 1)) ∧
      cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val > c.ssthresh.val →
      let wEst0 : Nat := if cb.epoch_active then cb.w_est.val else c.cwnd.val
      let rem0 : Nat := if cb.epoch_active then cb.est_rem.val else 0
      let cnt0 : Nat := if cb.epoch_active then cb.cwnd_cnt.val else 0
      let tMs : Nat := now.val - cb'.t_epoch.val
      let tR : ℝ := (tMs : ℝ) / 1000
      let kR : ℝ := (cb'.k_ms.val : ℝ) / 1000
      let rttR : ℝ := (rtt_ms.val : ℝ) / 1000
      let exactEst : ℝ :=
        TcpProtoSpec.Cubic.wEstStep wEst0 cb.cwnd_prior.val c.cwnd.val c.mss.val acked.val +
          (rem0 : ℝ) / (17 * (c.cwnd.val : ℝ))
      cb'.epoch_active = true ∧
      (cb.epoch_active = true →
        cb'.t_epoch.val =
          min (cb.t_epoch.val + (now.val - cb.limited_since.val)) (2 ^ 64 - 1)) ∧
      cb'.limited_since.val = 2 ^ 64 - 1 ∧
      since⟦cb'⟧ = TcpProtoSpec.Cubic.limitedSinceAfter since⟦cb⟧ ((now.val : ℝ) / 1000) false ∧
      (cb.epoch_active = true →
        TcpProtoSpec.Cubic.LimitedInStage ((cb.t_epoch.val : ℝ) / 1000) ((now.val : ℝ) / 1000)
          since⟦cb⟧ →
        TcpProtoSpec.Cubic.ElapsedOk ((cb.t_epoch.val : ℝ) / 1000) ((now.val : ℝ) / 1000)
          since⟦cb⟧ tR ∧
        TcpProtoSpec.Cubic.LimitedInStage ((cb'.t_epoch.val : ℝ) / 1000) ((now.val : ℝ) / 1000)
          since⟦cb'⟧) ∧
      (cb.epoch_active = false →
        cb'.t_epoch = now ∧
        cb'.cwnd_epoch = c.cwnd ∧
        (cb.w_max.val ≤ c.cwnd.val → cb'.w_max = c.cwnd ∧ cb'.k_ms.val = 0) ∧
        (c.cwnd.val < cb.w_max.val →
          cb'.w_max = cb.w_max ∧
          (0 < c.mss.val →
            kR ≤ TcpProtoSpec.Cubic.cubicK cb'.w_max.val cb'.cwnd_epoch.val c.mss.val ∧
            ((2500000000 * (cb'.w_max.val - cb'.cwnd_epoch.val)) / c.mss.val ≤ 2 ^ 64 - 1 →
              TcpProtoSpec.Cubic.cubicK cb'.w_max.val cb'.cwnd_epoch.val c.mss.val <
                kR + 1 / 1000)))) ∧
      cb'.est_rem.val < 17 * c.cwnd.val ∧
      min exactEst (65535 * 2 ^ 14 : ℝ) - 1 < (cb'.w_est.val : ℝ) ∧
      (cb'.w_est.val : ℝ) ≤ min exactEst (65535 * 2 ^ 14 : ℝ) ∧
      (exactEst ≤ (65535 * 2 ^ 14 : ℝ) →
        (cb'.w_est.val : ℝ) + (cb'.est_rem.val : ℝ) / (17 * (c.cwnd.val : ℝ)) = exactEst) ∧
      ∃ w_now,
        congestion.cubic_w cb'.w_max cb'.k_ms c.mss
          (core.num.U64.saturating_sub now cb'.t_epoch) = ok w_now ∧
        (w_now.val < cb'.w_est.val →
          (c'.cwnd.val : ℝ) = max (c.cwnd.val : ℝ) (cb'.w_est.val : ℝ) ∧
          cb'.cwnd_cnt.val = cnt0 ∧
          (TcpProtoSpec.Cubic.wCubic cb'.w_max.val kR c.mss.val tR < cb'.w_est.val →
            TcpProtoSpec.Cubic.RenoFriendlyOk c.cwnd.val cb'.w_max.val kR c.mss.val tR
              cb'.w_est.val c'.cwnd.val)) ∧
        (¬ (w_now.val < cb'.w_est.val) →
          ∃ target,
            congestion.cubic_target c.cwnd cb'.w_max cb'.k_ms c.mss
              (core.num.U64.saturating_sub now cb'.t_epoch) rtt_ms = ok target ∧
            (c.cwnd.val : ℝ) ≤ (target.val : ℝ) ∧
            (target.val : ℝ) ≤ (3 / 2 : ℝ) * (c.cwnd.val : ℝ) ∧
            (cb'.w_max.val ≤ 65535 * 2 ^ 14 →
              tMs + rtt_ms.val ≤ cb'.k_ms.val + 2000000 →
              cb'.k_ms.val ≤ tMs + rtt_ms.val + 2000000 →
              min (TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb'.w_max.val kR c.mss.val tR rttR)
                  (65535 * 2 ^ 14 : ℝ) - 1 < (target.val : ℝ) ∧
              (target.val : ℝ) <
                min (TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb'.w_max.val kR c.mss.val tR rttR)
                  (65535 * 2 ^ 14 : ℝ) + 1) ∧
            (cnt0 < c.cwnd.val →
              (c.cwnd.val : ℝ) +
                  TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
                  (cnt0 : ℝ) / (c.cwnd.val : ℝ) ≤ (65535 * 2 ^ 14 : ℝ) →
              (c'.cwnd.val : ℝ) + (cb'.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) =
                (c.cwnd.val : ℝ) +
                  TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
                  (cnt0 : ℝ) / (c.cwnd.val : ℝ) ∧
              cb'.cwnd_cnt.val < c.cwnd.val) ∧
            c.cwnd.val ≤ c'.cwnd.val ∧
            c'.cwnd.val ≤ min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14))) := by
  by_cases hfast : c.recovery = congestion.Recovery.Fast
  · cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt_ms now app_limited
        (c', cb')).mp h with
    | fast _ hc2 =>
      cases (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mp hc2 with
      | full _ =>
        exact ⟨fun _ => rfl, rfl, fun _ => ⟨fun _ => rfl, rfl⟩,
          fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
      | partialSack notFull =>
        have hng' : ¬ c.recover.val < ack.val := Nat.not_lt.mpr notFull
        refine ⟨fun hor => ?_, rfl, fun _ => ⟨fun hl => absurd hl hng', rfl⟩,
          fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
        rcases hor with hnf | hl
        · exact absurd hfast hnf
        · exact absurd hl hng'
      | partialNewReno notFull =>
        have hng' : ¬ c.recover.val < ack.val := Nat.not_lt.mpr notFull
        refine ⟨fun hor => ?_, rfl, fun _ => ⟨fun hl => absurd hl hng', rfl⟩,
          fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
        rcases hor with hnf | hl
        · exact absurd hfast hnf
        · exact absurd hl hng'
    | nothing notFast => exact absurd hfast notFast
    | appLimited notFast => exact absurd hfast notFast
    | slow notFast => exact absurd hfast notFast
    | friendly notFast => exact absurd hfast notFast
    | concave notFast => exact absurd hfast notFast
    | flat notFast => exact absurd hfast notFast
  · obtain ⟨r1, r2, -, limited, slow, avoid⟩ := cubic_new_ack_nonfast c c' cb cb' acked ack rtt_ms
      now app_limited h hfast hcwnd hmss hacked ht
    refine ⟨fun _ => r1, r2, fun hf => absurd hf hfast, fun nf some_ app => ?_, slow,
      fun nf some_ app above => ?_⟩
    · obtain ⟨window, stage, active, est, rem, cnt, prior, wMax, k, epoch, kept⟩ :=
        limited nf some_ app
      have same : cb'.t_epoch.val = cb.t_epoch.val := by
        subst app
        cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt_ms now true
            (c', cb')).mp h with
        | fast inFast => exact absurd inFast hfast
        | nothing => rfl
        | appLimited => rfl
        | slow _ _ no => cases no
        | friendly _ _ no => cases no
        | concave _ _ no => cases no
        | flat _ _ no => cases no
      refine ⟨window, stage, active, est, rem, cnt, prior, wMax, k, epoch, kept, fun known => ?_⟩
      rw [same]
      exact limited_ack _ _ _ _ known kept
    · obtain ⟨active, moved, ended, rest⟩ := avoid nf some_ app above
      refine ⟨active, moved, ended, ite_eq_left ended, fun running inStage => ?_, rest⟩
      obtain ⟨leftOut, le⟩ := elapsed _ _ _ _ (by omega) (moved running) inStage
      refine ⟨leftOut, div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by norm_num),
        fun s at_ => ?_⟩
      rw [ite_eq_left ended] at at_
      cases at_

end TcpLayerCubic
