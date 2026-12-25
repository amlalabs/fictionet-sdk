import TcpLayer.Effect.Output.FinUnsent

/-! # What waits from SND.NXT on

A row has something to send when text past SND.NXT is in the send buffer, or
its FIN is still to go. The persist timer runs for either (RFC 9293 section
3.8.6.1): a FIN that the peer's window has no place for waits as text does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersWaits

variable {B E : Type}

/-- Text past SND.NXT, or the FIN, is still to go. -/
def Waits (row : conn.Conn B E) : Prop :=
  0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∨
    TcpEffect.finUnsent row = true

instance (row : conn.Conn B E) : Decidable (Waits row) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The native answer, when `unsent` has its value, is `Waits`. -/
theorem waitsWith_iff {row : conn.Conn B E} {unsent : U64}
    (value : unsent.val = row.send_buffer.len.val -
      (row.incarnation.send.next.val - row.incarnation.send.una.val)) :
    TcpEffect.waitsWith row unsent = true ↔ Waits row := by
  unfold TcpEffect.waitsWith Waits
  rw [Bool.or_eq_true, decide_eq_true_eq, ← value]
  rfl

theorem waitsWith_false_iff {row : conn.Conn B E} {unsent : U64}
    (value : unsent.val = row.send_buffer.len.val -
      (row.incarnation.send.next.val - row.incarnation.send.una.val)) :
    TcpEffect.waitsWith row unsent = false ↔ ¬ Waits row := by
  rw [← waitsWith_iff value, Bool.not_eq_true]

/-- Text past SND.NXT waits. -/
theorem Waits.of_text {row : conn.Conn B E}
    (text : 0 < row.send_buffer.len.val -
      (row.incarnation.send.next.val - row.incarnation.send.una.val)) : Waits row := .inl text

/-- A queued FIN waits. -/
theorem Waits.of_queued {row : conn.Conn B E} (queued : row.incarnation.send.fin = .Queued) :
    Waits row := .inr (TcpEffect.finUnsent_queued row queued)

/-- What waits still waits with more text, or when SND.NXT goes back. -/
theorem Waits.mono {before after : conn.Conn B E} (waits : Waits before)
    (len : before.send_buffer.len.val ≤ after.send_buffer.len.val)
    (flight : after.incarnation.send.next.val - after.incarnation.send.una.val ≤
      before.incarnation.send.next.val - before.incarnation.send.una.val)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (sent : ∀ at_, before.incarnation.send.fin = .Sent at_ → before.incarnation.send.next.val ≤ at_.val →
      after.incarnation.send.next.val ≤ at_.val) : Waits after := by
  unfold Waits TcpEffect.finUnsent at *
  rw [fin]
  refine waits.imp (by omega) fun unsent => ?_
  cases phase : before.incarnation.send.fin with
  | Sent at_ =>
    rw [phase] at unsent
    exact decide_eq_true (sent at_ phase (of_decide_eq_true unsent))
  | _ => simp_all

/-- An acknowledged FIN is not still to go. -/
theorem finUnsent_acked {row : conn.Conn B E} {at_ : U64}
    (sent : row.incarnation.send.fin = .Sent at_) (acked : at_.val < row.incarnation.send.una.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) :
    TcpEffect.finUnsent row = false := by
  unfold TcpEffect.finUnsent
  rw [sent]
  exact decide_eq_false fun before => by
    have : row.incarnation.send.next.val ≤ at_.val := before
    omega

/-- `Waits` reads the octets held, SND.UNA, SND.NXT and the FIN. -/
theorem Waits.of_frame {before after : conn.Conn B E} (waits : Waits before)
    (len : after.send_buffer.len = before.send_buffer.len)
    (una : after.incarnation.send.una = before.incarnation.send.una)
    (next : after.incarnation.send.next = before.incarnation.send.next)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin) : Waits after := by
  unfold Waits TcpEffect.finUnsent at *
  rw [len, una, next, fin]
  exact waits

end TcpLayerTopTimersWaits
