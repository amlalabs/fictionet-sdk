import FictionetLayerTcp
import Library

/-! # `congestion::cubic_on_loss`, the one place proofs read it

`cubic_on_loss` performs CUBIC's multiplicative decrease on packet loss (RFC
9438 sections 4.6 and 4.7): updates `W_max` via `cubic_w_max_update`, records
`cwnd_prior := c.cwnd`, sets both `cwnd` and `ssthresh` to `cubic_ssthresh`,
and clears `epoch_active`, `cwnd_cnt` and `est_rem`.

`cubic_on_loss_effect` states a run from `cubic_w_max_update` and
`cubic_ssthresh`. It is the only proof that unfolds `congestion.cubic_on_loss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The effect lemma of `congestion::cubic_on_loss`, the only proof that unfolds it. -/
theorem cubic_on_loss_effect (c : congestion.Congestion) (cb : congestion.Cubic) (flight : U64)
    (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_on_loss c cb flight = ok out ↔
      ∃ w_max' threshold : U64,
        congestion.cubic_w_max_update c.cwnd cb.w_max cb.fast_convergence = ok w_max' ∧
        congestion.cubic_ssthresh flight c.mss = ok threshold ∧
        out =
          ({ c with cwnd := threshold, ssthresh := threshold },
           { cb with
             w_max := w_max',
             cwnd_prior := c.cwnd,
             epoch_active := false,
             cwnd_cnt := 0#u64,
             est_rem := 0#u64 }) := by
  unfold congestion.cubic_on_loss
  constructor
  · intro h
    obtain ⟨w_max', hw, h1⟩ := Library.bind_ok_inv h
    obtain ⟨th, hth, hok⟩ := Library.bind_ok_inv h1
    exact ⟨w_max', th, hw, hth, (Library.ok_inj hok).symm⟩
  · rintro ⟨w_max', th, hw, hth, rfl⟩
    rw [hw, bind_ok, hth, bind_ok]

end TcpEffect.Congestion
