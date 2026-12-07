import FictionetLayerTcp

/-! # `Conn::release_nagle`, the one place proofs read it

Nagle turned off releases what the send queue holds: a row that may send
data (ESTABLISHED, FIN-WAIT-1, CLOSE-WAIT or CLOSING) with octets queued owes
a segment and is marked changed; any other row stays as it was.

`release_nagle_eq` states the row as `nagleReleased`. It is the only proof
that unfolds `user.Conn.release_nagle`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The states in which a row sends data. -/
def nagleCanSend : conn.State → Bool
  | .Established | .FinWait1 | .CloseWait | .Closing => true
  | _ => false

/-- The row after Nagle is released: owing a segment when it may send and holds data. -/
def nagleReleased (self : conn.Conn B E) : conn.Conn B E :=
  if nagleCanSend self.incarnation.state && (self.send_buffer.len > 0#usize) then
    { self with owes := true, changed := true }
  else self

theorem release_nagle_eq (self : conn.Conn B E) :
    user.Conn.release_nagle iR iM eR eM self = ok (nagleReleased self) := by
  unfold user.Conn.release_nagle nagleReleased
  have keep : ∀ st, self.incarnation.state = st →
      ({ self.incarnation with state := st } : conn.Incarnation) = self.incarnation := by
    intro st h; subst h; rfl
  cases hst : self.incarnation.state <;> by_cases held : self.send_buffer.len > 0#usize <;>
    simp [held, nagleCanSend, keep _ hst]

end TcpEffect
