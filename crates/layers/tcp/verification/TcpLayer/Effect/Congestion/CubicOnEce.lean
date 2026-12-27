import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.CubicSsthresh

/-! # `congestion::cubic_on_ece`, the one place proofs read it

`cubic_on_ece` performs CUBIC's multiplicative decrease on ECN-Echo (RFC 9438
section 4.6 Figure 5): updates `W_max` via `cubic_w_max_update`, records
`cwnd_prior := c.cwnd`, sets `cwnd := max(floor(flight * 7 / 10), mss)` and
`ssthresh := max(floor(flight * 7 / 10), 2 * mss)`, and clears `epoch_active`,
`cwnd_cnt` and `est_rem`.

`cubic_on_ece_effect` states a run as `CubicOnEceRun`. It is the only proof
that unfolds `congestion.cubic_on_ece`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::cubic_on_ece` answered. -/
inductive CubicOnEceRun (c : congestion.Congestion) (cb : congestion.Cubic) (flight : U64) :
    congestion.Congestion × congestion.Cubic → Prop
  /-- The one outcome: `W_max` updated, `cwnd` and `ssthresh` set from the scaled flight. -/
  | run {w_max' twoMss cwnd' ssthresh' : U64}
      (wMax : congestion.cubic_w_max_update c.cwnd cb.w_max cb.fast_convergence = ok w_max')
      (double : twoMss.val = 2 * c.mss.val)
      (cwndCall : seq.max64 (scaledBeta flight) c.mss = ok cwnd')
      (ssthreshCall : seq.max64 (scaledBeta flight) twoMss = ok ssthresh') :
      CubicOnEceRun c cb flight
        ({ c with cwnd := cwnd', ssthresh := ssthresh' },
         { cb with
           w_max := w_max',
           cwnd_prior := c.cwnd,
           epoch_active := false,
           cwnd_cnt := 0#u64,
           est_rem := 0#u64 })

/-- The effect lemma of `congestion::cubic_on_ece`, the only proof that unfolds it. -/
theorem cubic_on_ece_effect (c : congestion.Congestion) (cb : congestion.Cubic) (flight : U64)
    (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_on_ece c cb flight = ok out ↔
      CubicOnEceRun c cb flight out := by
  unfold congestion.cubic_on_ece
  have hcast : (UScalar.cast .U128 flight).val = flight.val := by
    rw [UScalar.cast_val_eq]
    have := flight.hBounds
    simp at *
    omega
  have hmax128 : UScalar.max .U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]
    simp [UScalarTy.numBits]
  have hprod_le : (UScalar.cast .U128 flight).val * (7#u128 : U128).val ≤ UScalar.max .U128 := by
    rw [hcast, hmax128]
    have := flight.hBounds
    simp at *
    omega
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) hprod_le)
  obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec i2 (y := 10#u128) (by decide)
  have hsc : UScalar.cast .U64 i3 = scaledBeta flight := by
    apply UScalar.eq_of_val_eq
    have hi3_val : i3.val = flight.val * 7 / 10 := by rw [hi3v, hi2v, hcast]; rfl
    rw [UScalar.cast_val_eq, hi3_val, scaledBeta_val]
    have := flight.hBounds
    simp at *
    omega
  constructor
  · intro h
    obtain ⟨w_max', hw, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    rw [hi2, bind_ok, hi3, bind_ok] at h1
    simp only [hsc] at h1
    obtain ⟨cwnd', hcwnd, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨twoMss, hmul, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨ssthresh', hss, hok⟩ := Library.bind_ok_inv h3
    cases Library.ok_inj hok
    exact .run hw ((Library.mul_iff 2#u64 c.mss twoMss).mp hmul) hcwnd hss
  · rintro ⟨wMax, double, cwndCall, ssthreshCall⟩
    rw [wMax, bind_ok]
    simp only [lift, bind_ok]
    rw [hi2, bind_ok, hi3, bind_ok]
    simp only [hsc]
    rw [cwndCall, bind_ok, (Library.mul_iff 2#u64 c.mss _).mpr double,
      bind_ok, ssthreshCall, bind_ok]

end TcpEffect.Congestion
