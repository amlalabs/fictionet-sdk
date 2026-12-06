import FictionetLayerTcp

/-! # `congestion::cubic_hystart_exit`, the one place proofs read it

`cubic_hystart_exit` exits slow start without packet loss (RFC 9438 section
4.10): sets `ssthresh := cwnd`, seeds `W_max`, `cwnd_prior`, `cwnd_epoch` and
`W_est` to `cwnd`, resets `k_ms`, `cwnd_cnt` and `est_rem` to `0`, sets
`t_epoch := now`, and marks `epoch_active := true`.

`cubic_hystart_exit_eq` states it as `hystartExited`. It is the only proof that
unfolds `congestion.cubic_hystart_exit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The state produced by `cubic_hystart_exit`. -/
def hystartExited (c : congestion.Congestion) (cb : congestion.Cubic) (now : U64) :
    congestion.Congestion × congestion.Cubic :=
  ({ c with ssthresh := c.cwnd },
   { cb with
     w_max := c.cwnd,
     cwnd_prior := c.cwnd,
     cwnd_epoch := c.cwnd,
     w_est := c.cwnd,
     k_ms := 0#u64,
     t_epoch := now,
     epoch_active := true,
     cwnd_cnt := 0#u64,
     est_rem := 0#u64 })

/-- The effect lemma of `congestion::cubic_hystart_exit`, the only proof that unfolds it. -/
theorem cubic_hystart_exit_eq (c : congestion.Congestion) (cb : congestion.Cubic) (now : U64) :
    congestion.cubic_hystart_exit c cb now = ok (hystartExited c cb now) := by
  unfold congestion.cubic_hystart_exit hystartExited
  rfl

end TcpEffect.Congestion
