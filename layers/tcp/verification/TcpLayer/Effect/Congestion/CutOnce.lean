import FictionetLayerTcp
import Library

/-! # `congestion::cut_once`, the one place proofs read it

A loss in a window of data that was reduced before keeps `W_max` and
`cwnd_prior` as that reduction set them (RFC 3168 section 6.1.2, RFC 9438
section 4.1.2); the rest is from the new cut.

`cut_once_eq` states every run as `cutOnce`; it is the only proof that unfolds
`congestion.cut_once`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- `cut`, with `W_max` and `cwnd_prior` of `was` when the window of data is
`reduced` before and `cwnd` is no more than the window of that reduction. -/
def cutOnce (was cut : congestion.Cubic) (cwnd : U64) (reduced : Bool) : congestion.Cubic :=
  { cut with
    w_max := if reduced && decide (cwnd ≤ was.cwnd_prior) then was.w_max else cut.w_max
    cwnd_prior :=
      if reduced && decide (cwnd ≤ was.cwnd_prior) then was.cwnd_prior else cut.cwnd_prior }

theorem cut_once_eq (was cut : congestion.Cubic) (cwnd : U64) (reduced : Bool) :
    congestion.cut_once was cut cwnd reduced = ok (cutOnce was cut cwnd reduced) := by
  unfold congestion.cut_once cutOnce
  cases h : (reduced && decide (cwnd ≤ was.cwnd_prior)) <;> simp

/-- A step that kept the CUBIC state cuts nothing. -/
theorem cutOnce_self (cb : congestion.Cubic) (cwnd : U64) (reduced : Bool) :
    cutOnce cb cb cwnd reduced = cb := by
  simp [cutOnce]

end TcpEffect.Congestion
