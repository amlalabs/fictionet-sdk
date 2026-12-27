import FictionetLayerTcp.Groups.user_Conn_receive_end
import FictionetLayerTcp.Groups.user_Conn_receive_refusal

/-! # `Conn::receive_refusal` and `Conn::receive_end`, the one place proofs read them

What RECEIVE answers (RFC 9293 section 3.10.3). A row holding octets received
in order gives them in every state, CLOSED included. After the last one it
answers the end: the peer's close once its FIN was taken (or the row is in
CLOSING, LAST-ACK or TIME-WAIT), else in CLOSED why the connection ended, or
that there is none. Any other row waits for data.

`receive_end_eq` and `receive_refusal_eq` state the answers as `receiveEnd`
and `receiveRefusal`. They are the only proofs that unfold
`user.Conn.receive_end` and `user.Conn.receive_refusal`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The end a RECEIVE on `self` meets after the last octet; none while more
may come. -/
def receiveEnd (self : conn.Conn B E) : Option user.CallError :=
  if self.incarnation.recv.fin then some .ConnectionClosing
  else match self.incarnation.state with
    | .Closing | .LastAck | .TimeWait => some .ConnectionClosing
    | .Closed => some (self.incarnation.ended.getD .ConnectionDoesNotExist)
    | _ => none

/-- Why a RECEIVE on `self` is refused; none when octets are ready or the call
waits for them. -/
def receiveRefusal (self : conn.Conn B E) : Option user.CallError :=
  if self.recv_buffer.len > 0#usize then none else receiveEnd self

theorem receive_end_eq (self : conn.Conn B E) :
    user.Conn.receive_end iR iM eR eM self = ok (receiveEnd self) := by
  unfold user.Conn.receive_end receiveEnd
  cases self.incarnation.recv.fin <;> cases self.incarnation.state <;>
    cases self.incarnation.ended <;> simp

theorem receive_refusal_eq (self : conn.Conn B E) :
    user.Conn.receive_refusal iR iM eR eM self = ok (receiveRefusal self) := by
  unfold user.Conn.receive_refusal receiveRefusal
  rw [receive_end_eq]
  split <;> rfl

end TcpEffect
