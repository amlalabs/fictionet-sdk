import FictionetLayerTcp.Groups.output_Conn_fin_fits
import TcpLayer.Effect.Output.FinFits
import TcpLayer.Effect.Seq.Reached
import Library
import FictionetLayerTcp.Groups.output_Conn_fin_goes

/-! # `Conn::fin_goes`, the one place proofs read it

`fin_goes` decides whether a FIN rides on a segment at SND.NXT carrying `text`
octets out of `unsent`, the last. A FIN queued by CLOSE goes where new data may go: before
SND.UNA + SND.WND and before the highest right edge offered, or at SND.UNA as the probe once the
persist timer has run out. A FIN sent at `at` goes again while `send.next ≤ at` and what is left of
the window has a place for it (`finFits`).

`fin_goes_eq` states this equation directly as `finGoesValue`. This is the
only file that unfolds `output.Conn.fin_goes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A first FIN may go at `at_` now: in SND.WND and before the highest edge offered (which counts
from the ACK of our SYN on), or the persist timer has run out and the FIN is the probe. -/
def finDue (self : conn.Conn B E) (at_ : U64) : Bool :=
  (decide (at_ < core.num.U64.saturating_add self.incarnation.send.una self.incarnation.send.taken) &&
      (decide (at_ < self.incarnation.send.edge) ||
        decide (self.incarnation.send.una = self.incarnation.send.iss))) ||
    (decide (at_ = self.incarnation.send.una) &&
      decide (self.incarnation.timers.persist.val ≤ self.now.val ∧
        self.incarnation.timers.persist.val < seq.FAR.val))

/-- The peer's window has a place for a FIN at the number `at_`: in what is left of the last window
taken, in SND.WND before the highest edge offered, or at SND.UNA, where it probes. -/
def FinRoom (send : conn.Sending) (at_ : Nat) : Prop :=
  at_ < send.una.val + send.window.val ∨
    (at_ < send.una.val + send.taken.val ∧ (at_ < send.edge.val ∨ send.una = send.iss)) ∨
    at_ = send.una.val

/-- The Boolean `fin_goes` answers for `self`, `text`, and `unsent`. -/
def finGoesValue (self : conn.Conn B E) (text unsent : U64) : Bool :=
  (match self.incarnation.send.fin with
    | .None => false
    | .Queued => finDue self (core.num.U64.saturating_add self.incarnation.send.next text)
    | .Sent finAt => decide (self.incarnation.send.next ≤ finAt) &&
        finFits self (core.num.U64.saturating_add self.incarnation.send.next text)) &&
  decide (text = unsent)

/-- The effect lemma of `fin_goes`, the only proof that unfolds it. -/
theorem fin_goes_eq (self : conn.Conn B E) (text unsent : U64) :
    output.Conn.fin_goes iR iM eR eM self text unsent = ok (finGoesValue self text unsent) := by
  unfold output.Conn.fin_goes finGoesValue
  cases self.incarnation.send.fin with
  | None => simp only [lift, bind_ok, Bool.false_and]
  | Queued => simp only [TcpLayerTier1.seq_reached_eq, bind_ok, lift, finDue]
  | Sent finAt => simp only [lift, bind_ok, fin_fits_eq]

/-- A FIN that goes is owed, and rides on the last text. -/
theorem finGoesValue_owed {self : conn.Conn B E} {text unsent : U64}
    (goes : finGoesValue self text unsent = true) :
    self.incarnation.send.fin ≠ conn.Fin.None ∧ text = unsent := by
  unfold finGoesValue at goes
  obtain ⟨place, last⟩ := Bool.and_eq_true_iff.mp goes
  refine ⟨fun none => ?_, of_decide_eq_true last⟩
  rw [none] at place
  cases place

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

/-- A FIN that goes has a place in the window after the last text: in what is left of the last window
taken, in SND.WND before the highest edge offered (before the ACK of our SYN there is only the window
of the peer's SYN), or at SND.UNA. -/
theorem fin_goes_place {c : conn.Conn B E} {text unsent : U64}
    (h : output.Conn.fin_goes iR iM eR eM c text unsent = ok true) :
    text = unsent ∧ FinRoom c.incarnation.send
      (core.num.U64.saturating_add c.incarnation.send.next text).val := by
  rw [fin_goes_eq] at h
  have hval := Library.ok_inj h
  unfold finGoesValue at hval
  obtain ⟨goes, last⟩ := Bool.and_eq_true_iff.mp hval
  refine ⟨of_decide_eq_true last, ?_⟩
  cases fin : c.incarnation.send.fin with
  | None => rw [fin] at goes; cases goes
  | Queued =>
    rw [fin] at goes
    simp only [finDue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at goes
    rcases goes with ⟨inside, before⟩ | ⟨same, _⟩
    · refine .inr (.inl ⟨?_, before⟩)
      have below : (core.num.U64.saturating_add c.incarnation.send.next text).val <
        (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.taken).val := inside
      rw [Library.u64_saturating_add_val c.incarnation.send.una] at below
      omega
    · exact .inr (.inr (congrArg UScalar.val same))
  | Sent finAt =>
    rw [fin] at goes
    rcases finFits_place (Bool.and_eq_true_iff.mp goes).2 with inside | same
    · exact .inl inside
    · exact .inr (.inr same)

end TcpEffect
