import FictionetLayerTcp

/-! # `Conn::receive`, the one place proofs read it

What RECEIVE answers (RFC 9293 section 3.10.3): a closed row does not
exist; a row holding data is ready; a row with nothing held whose peer has
closed (its FIN taken, or the row in CLOSING, LAST-ACK or TIME-WAIT) is
closing; any other row is ready and waits for data.

`receive_eq` states the answer as `receiveAnswer`. It is the only proof that
unfolds `user.Conn.receive`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What RECEIVE answers on `self`. -/
def receiveAnswer (self : conn.Conn B E) : user.Receive :=
  match self.incarnation.state with
  | .Closed => .DoesNotExist
  | .Closing | .LastAck | .TimeWait =>
    if self.recv_buffer.len > 0#usize then .Ready else .Closing
  | _ =>
    if self.recv_buffer.len > 0#usize then .Ready
    else if self.incarnation.recv.fin then .Closing else .Ready

theorem receive_eq (self : conn.Conn B E) :
    user.Conn.receive iR iM eR eM self = ok (receiveAnswer self) := by
  unfold user.Conn.receive receiveAnswer
  cases self.incarnation.state <;> by_cases held : self.recv_buffer.len > 0#usize <;>
    cases self.incarnation.recv.fin <;> simp [held]

end TcpEffect
