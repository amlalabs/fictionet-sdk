import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.HyStartConstants
import TcpLayer.Effect.Seq.Min64

/-! # `congestion::slow_start_step`, the one place proofs read it

Slow start's increase of cwnd for an ACK of `bytes` new octets: RFC 5681
equation (2), `min(N, SMSS)`, and in HyStart++'s Conservative Slow Start
(`inCss`: ssthresh at `LARGEST_WINDOW` and a CSS baseline set) a quarter of
it (RFC 9406 section 4.2). `slow_start_step_eq` is the only proof that
unfolds `congestion.slow_start_step`; `slowStartStep_val` is the increase as
a number and `slowStartStep_le` its bound by one SMSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- In HyStart++'s Conservative Slow Start. -/
def inCss (c : congestion.Congestion) : Bool :=
  (c.ssthresh = 1073725440#u64) && (c.hystart.css_baseline_min_rtt != congestion.NO_RTT)

/-- The increase of cwnd for an ACK of `bytes` octets in slow start. -/
def slowStartStep (c : congestion.Congestion) (bytes : U64) : U64 :=
  if inCss c then
    UScalar.ofNatCore ((TcpEffect.lesser bytes c.mss).val / 4) (by
      have := (TcpEffect.lesser bytes c.mss).hBounds
      simp at *
      omega)
  else TcpEffect.lesser bytes c.mss

/-- The effect lemma of `congestion::slow_start_step`. -/
theorem slow_start_step_eq (c : congestion.Congestion) (bytes : U64) :
    congestion.slow_start_step c bytes = ok (slowStartStep c bytes) := by
  unfold congestion.slow_start_step slowStartStep inCss
  rw [TcpEffect.min64_eq, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok]
  split
  · obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (TcpEffect.lesser bytes c.mss)
      (y := congestion.CSS_GROWTH_DIVISOR) (by rw [congestion.CSS_GROWTH_DIVISOR_val]; decide)
    rw [hq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hqv, congestion.CSS_GROWTH_DIVISOR_val]
    rfl
  · rfl

/-- The increase as a number. -/
theorem slowStartStep_val (c : congestion.Congestion) (bytes : U64) :
    (slowStartStep c bytes).val =
      if inCss c then min bytes.val c.mss.val / 4 else min bytes.val c.mss.val := by
  unfold slowStartStep
  split
  · show (TcpEffect.lesser bytes c.mss).val / 4 = _
    rw [TcpEffect.lesser_val]
  · exact TcpEffect.lesser_val bytes c.mss

/-- The increase is at most `min(bytes, SMSS)`. -/
theorem slowStartStep_le (c : congestion.Congestion) (bytes : U64) :
    (slowStartStep c bytes).val ≤ min bytes.val c.mss.val := by
  rw [slowStartStep_val]
  split <;> omega

/-- Outside CSS the increase is RFC 5681 equation (2)'s `min(bytes, SMSS)`. -/
theorem slowStartStep_of_not_css (c : congestion.Congestion) (bytes : U64)
    (notCss : inCss c = false) : (slowStartStep c bytes).val = min bytes.val c.mss.val := by
  rw [slowStartStep_val, notCss]
  rfl

/-- `inCss` as numbers. -/
theorem inCss_true (c : congestion.Congestion) :
    inCss c = true ↔
      c.ssthresh.val = 1073725440 ∧ c.hystart.css_baseline_min_rtt.val ≠ congestion.NO_RTT.val := by
  unfold inCss
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; rfl, fun hv => h2 (UScalar.eq_of_val_eq hv)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨UScalar.eq_of_val_eq (by rw [h1]; rfl), fun he => h2 (by rw [he])⟩

end TcpEffect.Congestion
