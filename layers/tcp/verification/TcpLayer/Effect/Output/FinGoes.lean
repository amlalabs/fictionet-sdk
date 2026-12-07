import FictionetLayerTcp.Groups.output_Conn_fin_goes
import Library

/-! # `Conn::fin_goes`, the one place proofs read it

`fin_goes` decides whether a FIN rides on a segment carrying `text` bytes out
of `unsent`: false when no FIN is queued or sent, `text = unsent` when queued,
and `send.next ≤ at ∧ text = unsent` when already sent at `at`.

`fin_goes_eq` states this equation directly as `finGoesValue`. This is the
only file that unfolds `output.Conn.fin_goes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The Boolean `fin_goes` answers for `self`, `text`, and `unsent`. -/
def finGoesValue (self : conn.Conn B E) (text unsent : U64) : Bool :=
  match self.incarnation.send.fin with
  | .None => false
  | .Queued => true && decide (text = unsent)
  | .Sent finAt => decide (self.incarnation.send.next ≤ finAt) && decide (text = unsent)

/-- The effect lemma of `fin_goes`, the only proof that unfolds it. -/
theorem fin_goes_eq (self : conn.Conn B E) (text unsent : U64) :
    output.Conn.fin_goes iR iM eR eM self text unsent = ok (finGoesValue self text unsent) := by
  unfold output.Conn.fin_goes finGoesValue
  cases self.incarnation.send.fin <;> rfl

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
  exact hval.1

end TcpEffect
