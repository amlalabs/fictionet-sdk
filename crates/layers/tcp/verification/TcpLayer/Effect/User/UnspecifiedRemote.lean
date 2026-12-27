import FictionetLayerTcp

/-! # `unspecified_remote`, the one place proofs read it

A remote address left unspecified: 0.0.0.0 or `::`.

`unspecified_remote_eq` states the answer as `unspecifiedRemote`. It is the
only proof that unfolds `user.unspecified_remote`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the remote address of `network` is unspecified. -/
def unspecifiedRemote (network : fictionet_proto_tcp.segment.Network) : Bool :=
  match network with
  | .V4 _ destination => destination = 0#u32
  | .V6 _ destination => destination = 0#u128

theorem unspecified_remote_eq (network : fictionet_proto_tcp.segment.Network) :
    user.unspecified_remote network = ok (unspecifiedRemote network) := by
  unfold user.unspecified_remote unspecifiedRemote
  cases network <;> rfl

end TcpEffect
