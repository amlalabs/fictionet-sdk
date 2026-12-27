import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::cubic_target`, the one place proofs read it

`cubic_target` evaluates `W_cubic(t_ms + rtt_ms)` (saturating addition) and
clamps it to `[cwnd, min(cwnd + cwnd / 2, LARGEST_WINDOW)]` (RFC 9438 section
4.2).

`cubic_target_effect` states a run as `CubicTargetRun`. It is the only proof
that unfolds `congestion.cubic_target`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- `cwnd + cwnd / 2` (saturating at `U64.max`), the unclamped upper target bound. -/
def targetCeilingRaw (cwnd : U64) : U64 :=
  core.num.U64.saturating_add cwnd
    (UScalar.ofNatCore (cwnd.val / 2) (by
      have := cwnd.hBounds
      simp at *
      omega))

/-- Numeric value of `targetCeilingRaw`. -/
theorem targetCeilingRaw_val (cwnd : U64) :
    (targetCeilingRaw cwnd).val = min U64.max (cwnd.val + cwnd.val / 2) := by
  unfold targetCeilingRaw
  rw [Library.u64_saturating_add_val]
  rfl

/-- What a run of `congestion::cubic_target` answered. -/
inductive CubicTargetRun (cwnd w_max k_ms mss t_ms rtt_ms : U64) : U64 → Prop
  /-- Next-RTT cubic curve is below `cwnd`: clamped up to `cwnd`. -/
  | floor {w_next upper : U64}
      (next : congestion.cubic_w w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) = ok w_next)
      (cap : seq.min64 (targetCeilingRaw cwnd) 1073725440#u64 = ok upper)
      (below : w_next.val < cwnd.val) :
      CubicTargetRun cwnd w_max k_ms mss t_ms rtt_ms cwnd
  /-- Next-RTT cubic curve is above `upper`: clamped down to `upper`. -/
  | ceiling {w_next upper : U64}
      (next : congestion.cubic_w w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) = ok w_next)
      (cap : seq.min64 (targetCeilingRaw cwnd) 1073725440#u64 = ok upper)
      (aboveFloor : cwnd.val ≤ w_next.val)
      (aboveCap : upper.val < w_next.val) :
      CubicTargetRun cwnd w_max k_ms mss t_ms rtt_ms upper
  /-- Next-RTT cubic curve lies within `[cwnd, upper]`: kept as `w_next`. -/
  | within {w_next upper : U64}
      (next : congestion.cubic_w w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) = ok w_next)
      (cap : seq.min64 (targetCeilingRaw cwnd) 1073725440#u64 = ok upper)
      (aboveFloor : cwnd.val ≤ w_next.val)
      (belowCap : w_next.val ≤ upper.val) :
      CubicTargetRun cwnd w_max k_ms mss t_ms rtt_ms w_next

/-- The effect lemma of `congestion::cubic_target`, the only proof that unfolds it. -/
theorem cubic_target_effect (cwnd w_max k_ms mss t_ms rtt_ms out : U64) :
    congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok out ↔
      CubicTargetRun cwnd w_max k_ms mss t_ms rtt_ms out := by
  unfold congestion.cubic_target
  simp only [lift, bind_ok]
  obtain ⟨half, hhalf, hhalfv⟩ := UScalar.div_spec cwnd (y := 2#u64) (by decide)
  have hraw : core.num.U64.saturating_add cwnd half = targetCeilingRaw cwnd := by
    unfold targetCeilingRaw
    congr 1
    exact UScalar.eq_of_val_eq (by simpa using hhalfv)
  constructor
  · intro h
    obtain ⟨w_next, hnext, h1⟩ := Library.bind_ok_inv h
    rw [hhalf, bind_ok] at h1
    rw [hraw, congestion.LARGEST_WINDOW_eq, bind_ok] at h1
    obtain ⟨upper, hcap, h2⟩ := Library.bind_ok_inv h1
    by_cases hlt : w_next.val < cwnd.val
    · have hlt' : w_next < cwnd := hlt
      simp only [hlt', ↓reduceIte] at h2
      cases Library.ok_inj h2
      exact .floor hnext hcap hlt
    · have hlt' : ¬ (w_next < cwnd) := hlt
      simp only [hlt', ↓reduceIte] at h2
      by_cases hgt : upper.val < w_next.val
      · have hgt' : w_next > upper := hgt
        simp only [hgt', ↓reduceIte] at h2
        cases Library.ok_inj h2
        exact .ceiling hnext hcap (by omega) hgt
      · have hgt' : ¬ (w_next > upper) := hgt
        simp only [hgt', ↓reduceIte] at h2
        cases Library.ok_inj h2
        exact .within hnext hcap (by omega) (by omega)
  · intro run
    cases run with
    | floor next cap below =>
      rw [next, bind_ok, hhalf, bind_ok]
      rw [hraw, congestion.LARGEST_WINDOW_eq, bind_ok, cap, bind_ok]
      have hlt' : _ < cwnd := below
      simp only [hlt', ↓reduceIte]
    | @ceiling w_next _ next cap aboveFloor aboveCap =>
      rw [next, bind_ok, hhalf, bind_ok]
      rw [hraw, congestion.LARGEST_WINDOW_eq, bind_ok, cap, bind_ok]
      have hlt' : ¬ (w_next < cwnd) := by show ¬ (w_next.val < cwnd.val); omega
      have hgt' : w_next > out := aboveCap
      simp only [hlt', hgt', ↓reduceIte]
    | @within _ upper next cap aboveFloor belowCap =>
      rw [next, bind_ok, hhalf, bind_ok]
      rw [hraw, congestion.LARGEST_WINDOW_eq, bind_ok, cap, bind_ok]
      have hlt' : ¬ (out < cwnd) := by show ¬ (out.val < cwnd.val); omega
      have hgt' : ¬ (out > upper) := by show ¬ (upper.val < out.val); omega
      simp only [hlt', hgt', ↓reduceIte]

end TcpEffect.Congestion
