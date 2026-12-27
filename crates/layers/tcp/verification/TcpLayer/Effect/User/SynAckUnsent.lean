import FictionetLayerTcp

/-! # `Conn::syn_ack_unsent`, the one place proofs read it

A row in SYN-RECEIVED with nothing sent or acknowledged past its ISS still
owes its SYN-ACK.

`syn_ack_unsent_eq` states the answer as `synAckUnsent`. It is the only
proof that unfolds `user.Conn.syn_ack_unsent`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row's SYN-ACK is still unsent. -/
def synAckUnsent (self : conn.Conn B E) : Bool :=
  match self.incarnation.state with
  | .SynReceived =>
    (self.incarnation.send.max = self.incarnation.send.iss) &&
      (self.incarnation.send.una = self.incarnation.send.iss)
  | _ => false

theorem syn_ack_unsent_eq (self : conn.Conn B E) :
    user.Conn.syn_ack_unsent iR iM eR eM self = ok (synAckUnsent self) := by
  unfold user.Conn.syn_ack_unsent synAckUnsent
  cases self.incarnation.state <;> simp

end TcpEffect
