module

public import FictionetLayerTcp.Groups.output_Conn_fin_fits
public import Library
import all FictionetLayerTcp.Groups.output_Conn_fin_fits

@[expose] public section

/-! # `Conn::fin_fits`, the one place proofs read it

`fin_fits` answers whether the peer's window has a place for the FIN at a
sequence position: before SND.UNA + SND.WND, or at SND.UNA, where a FIN into
a zero window is the probe (RFC 9293 sections 3.4, 3.8.6.1 and 4).

`finFits` is that answer and `fin_fits_eq` states the run. This is the only
file that unfolds `output.Conn.fin_fits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- The peer's window has a place for the FIN at `at_`. -/
def finFits (self : conn.Conn B E) (at_ : U64) : Bool :=
  decide (at_ < core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.window) ||
    decide (at_ = self.incarnation.send.una)

/-- The effect lemma of `fin_fits`, the only proof that unfolds it. -/
theorem fin_fits_eq (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (at_ : U64) :
    output.Conn.fin_fits iR iM eR eM self at_ = ok (finFits self at_) := by
  unfold output.Conn.fin_fits finFits
  simp only [lift, bind_ok]

/-- A place in the window: before its end, or at SND.UNA. -/
theorem finFits_place {self : conn.Conn B E} {at_ : U64} (fits : finFits self at_ = true) :
    at_.val < self.incarnation.send.una.val + self.incarnation.send.window.val ∨
      at_.val = self.incarnation.send.una.val := by
  unfold finFits at fits
  rcases Bool.or_eq_true_iff.mp fits with inside | same
  · left
    have below : at_.val < (core.num.U64.saturating_add self.incarnation.send.una
      self.incarnation.send.window).val := of_decide_eq_true inside
    rw [Library.u64_saturating_add_val] at below
    omega
  · exact .inr (congrArg UScalar.val (of_decide_eq_true same))

/-- SND.UNA itself always has one. -/
theorem finFits_una {self : conn.Conn B E} {at_ : U64} (same : at_ = self.incarnation.send.una) :
    finFits self at_ = true := by
  simp only [finFits, same, decide_true, Bool.or_true]

end TcpEffect
