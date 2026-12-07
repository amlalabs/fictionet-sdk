import FictionetLayerTcp

/-! # `Conn::close_refusal`, the one place proofs read it

CLOSE is refused once a FIN is queued or sent (`ConnectionClosing`), on a
closed row (`ConnectionDoesNotExist`), and in FIN-WAIT-1, FIN-WAIT-2,
CLOSING, LAST-ACK and TIME-WAIT (`ConnectionClosing`), RFC 9293 section
3.10.4. Every other state takes it.

`close_refusal_eq` states the answer as `closeRefusal`. It is the only proof
that unfolds `user.Conn.close_refusal`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The refusal CLOSE answers. -/
def closeRefusal (self : conn.Conn B E) : Option user.CallError :=
  match self.incarnation.send.fin with
  | .None =>
    match self.incarnation.state with
    | .Closed => some .ConnectionDoesNotExist
    | .Listen | .SynSent | .SynReceived | .Established | .CloseWait => none
    | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => some .ConnectionClosing
  | _ => some .ConnectionClosing

theorem close_refusal_eq (self : conn.Conn B E) :
    user.Conn.close_refusal self = ok (closeRefusal self) := by
  unfold user.Conn.close_refusal closeRefusal
  cases self.incarnation.send.fin <;> cases self.incarnation.state <;> simp

end TcpEffect
