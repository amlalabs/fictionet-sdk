import FictionetLayerTcp

/-! # `Conn::abort_refusal`, the one place proofs read it

ABORT is refused only on a closed row (RFC 9293 section 3.10.7.1):
the answer is `ConnectionDoesNotExist` there and none in every other state.

`abort_refusal_eq` states the answer as `abortRefusal`. It is the only proof
that unfolds `user.Conn.abort_refusal`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The refusal ABORT answers: the connection does not exist on a closed row. -/
def abortRefusal (self : conn.Conn B E) : Option user.CallError :=
  match self.incarnation.state with
  | .Closed => some .ConnectionDoesNotExist
  | _ => none

theorem abort_refusal_eq (self : conn.Conn B E) :
    user.Conn.abort_refusal self = ok (abortRefusal self) := by
  unfold user.Conn.abort_refusal abortRefusal
  cases self.incarnation.state <;> rfl

end TcpEffect
