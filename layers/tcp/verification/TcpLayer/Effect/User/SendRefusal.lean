import FictionetLayerTcp

/-! # `Conn::send_refusal`, the one place proofs read it

SEND is refused once a FIN is queued or sent (`ConnectionClosing`), on a
closed row (`ConnectionDoesNotExist`), on a listening row
(`RemoteSocketUnspecified`), and in FIN-WAIT-1, FIN-WAIT-2, CLOSING,
LAST-ACK and TIME-WAIT (`ConnectionClosing`), RFC 9293 section 3.10.2.
SYN-SENT, SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT take it.

`send_refusal_eq` states the answer as `sendRefusal`. It is the only proof
that unfolds `user.Conn.send_refusal`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The refusal SEND answers. -/
def sendRefusal (self : conn.Conn B E) : Option user.CallError :=
  match self.incarnation.send.fin with
  | .None =>
    match self.incarnation.state with
    | .Closed => some .ConnectionDoesNotExist
    | .Listen => some .RemoteSocketUnspecified
    | .SynSent | .SynReceived | .Established | .CloseWait => none
    | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => some .ConnectionClosing
  | _ => some .ConnectionClosing

theorem send_refusal_eq (self : conn.Conn B E) :
    user.Conn.send_refusal self = ok (sendRefusal self) := by
  unfold user.Conn.send_refusal sendRefusal
  cases self.incarnation.send.fin <;> cases self.incarnation.state <;> simp

end TcpEffect
