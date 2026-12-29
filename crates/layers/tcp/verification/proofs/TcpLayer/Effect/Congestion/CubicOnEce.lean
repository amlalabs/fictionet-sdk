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
  constructor
  · intro h
    obtain ⟨w_max', hw, h1⟩ := Library.bind_ok_inv h
    rw [CubicShare.run_then (num := 7#u64) (den := 10#u64) _ (by decide) (by decide) (by scalar_tac) (scaledBeta_val flight)] at h1
    obtain ⟨cwnd', hcwnd, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨twoMss, hmul, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨ssthresh', hss, hok⟩ := Library.bind_ok_inv h3
    cases Library.ok_inj hok
    exact .run hw ((Library.mul_iff 2#u64 c.mss twoMss).mp hmul) hcwnd hss
  · rintro ⟨wMax, double, cwndCall, ssthreshCall⟩
    rw [wMax, bind_ok, CubicShare.run_then (num := 7#u64) (den := 10#u64) _ (by decide) (by decide) (by scalar_tac)
      (scaledBeta_val flight), cwndCall, bind_ok, (Library.mul_iff 2#u64 c.mss _).mpr double,
      bind_ok, ssthreshCall, bind_ok]

end TcpEffect.Congestion
