import FictionetLayerTcp.Groups.output_Conn_fin_fits
import TcpLayer.Effect.Output.FinFits
import TcpLayer.Effect.Seq.Reached
import Library
import FictionetLayerTcp.Groups.output_Conn_fin_goes

/-! # `Conn::fin_goes`, the one place proofs read it

`fin_goes` decides whether a FIN rides on a segment at SND.NXT carrying `text`
octets out of `unsent`. It does when it is due, the text is the last, and the
window has a place for it after the text (`finFits`). A FIN queued by CLOSE is
due unless the window is zero and the persist timer still runs; a FIN sent at
`at` is due again while `send.next ≤ at`.

`fin_goes_eq` states this equation directly as `finGoesValue`. This is the
only file that unfolds `output.Conn.fin_goes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A first FIN may go now: the window is open, or the persist timer has run
out and the FIN is the probe. -/
def finDue (self : conn.Conn B E) : Bool :=
  (self.incarnation.send.window != 0#u64) ||
    decide (self.incarnation.timers.persist.val ≤ self.now.val ∧
      self.incarnation.timers.persist.val < seq.FAR.val)

/-- The Boolean `fin_goes` answers for `self`, `text`, and `unsent`. -/
def finGoesValue (self : conn.Conn B E) (text unsent : U64) : Bool :=
  (match self.incarnation.send.fin with
    | .None => false
    | .Queued => finDue self
    | .Sent finAt => decide (self.incarnation.send.next ≤ finAt)) &&
  decide (text = unsent) &&
  finFits self (core.num.U64.saturating_add self.incarnation.send.next text)

/-- The effect lemma of `fin_goes`, the only proof that unfolds it. -/
theorem fin_goes_eq (self : conn.Conn B E) (text unsent : U64) :
    output.Conn.fin_goes iR iM eR eM self text unsent = ok (finGoesValue self text unsent) := by
  unfold output.Conn.fin_goes finGoesValue
  cases self.incarnation.send.fin with
  | None => rfl
  | Queued =>
    simp only [TcpLayerTier1.seq_reached_eq, bind_ok, lift, fin_fits_eq, finDue]
  | Sent finAt => simp only [lift, bind_ok, fin_fits_eq]

/-- When `fin_goes` answers `true` on a previously sent FIN at `at0`,
`SND.NXT ≤ at0`. -/
theorem fin_goes_sent_le (c : conn.Conn B E) (text unsent at0 : U64)
    (h : output.Conn.fin_goes iR iM eR eM c text unsent = ok true)
    (hs : c.incarnation.send.fin = conn.Fin.Sent at0) :
    c.incarnation.send.next.val ≤ at0.val := by
  rw [fin_goes_eq] at h
  have hval := Library.ok_inj h
  unfold finGoesValue at hval
  rw [hs] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  exact hval.1.1

/-- A FIN that goes has a place in the window after the last text. -/
theorem fin_goes_place {c : conn.Conn B E} {text unsent : U64}
    (h : output.Conn.fin_goes iR iM eR eM c text unsent = ok true) :
    text = unsent ∧
      finFits c (core.num.U64.saturating_add c.incarnation.send.next text) = true := by
  rw [fin_goes_eq] at h
  have hval := Library.ok_inj h
  unfold finGoesValue at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  exact ⟨hval.1.2, hval.2⟩

end TcpEffect
