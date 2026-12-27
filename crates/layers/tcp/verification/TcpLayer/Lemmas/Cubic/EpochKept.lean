import FictionetLayerTcp

/-! # A CUBIC stage that goes on

An ACK that is application-limited does not end the congestion avoidance
stage (RFC 9438 section 4.3): the epoch and what its next ACK reads of
`W_est` and of the cwnd increase stay. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCubic

/-- `cb'` has the epoch, `W_est` and both remainders of `cb`. -/
structure EpochKept (cb cb' : congestion.Cubic) : Prop where
  epoch_active : cb'.epoch_active = cb.epoch_active
  w_est : cb'.w_est = cb.w_est
  est_rem : cb'.est_rem = cb.est_rem
  cwnd_cnt : cb'.cwnd_cnt = cb.cwnd_cnt

theorem EpochKept.of_eq {cb cb' : congestion.Cubic} (same : cb' = cb) : EpochKept cb cb' := by
  subst same; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Starting an application-limited interval keeps the current epoch. -/
theorem EpochKept.of_pause {cb cb' : congestion.Cubic} {began : U64}
    (same : cb' = { cb with limited_since := began }) : EpochKept cb cb' := by
  subst same
  exact ⟨rfl, rfl, rfl, rfl⟩

end TcpLayerCubic
