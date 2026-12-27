import FictionetLayerTcp

/-! # `invalid_remote`, the one place proofs read it

A remote address OPEN refuses: an IPv4 class D or E address (224.0.0.0 up
to 240.0.0.0) or the limited broadcast 255.255.255.255, or an IPv6
multicast address (ff00::/8).

`invalid_remote_eq` states the answer as `invalidRemote`. It is the only
proof that unfolds `user.invalid_remote`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether OPEN refuses the remote address of `network`. -/
def invalidRemote (network : fictionet_proto_tcp.segment.Network) : Bool :=
  match network with
  | .V4 _ destination =>
    ((3758096384#u32 <= destination) && (destination < 4026531840#u32)) ||
      (destination = 4294967295#u32)
  | .V6 _ destination => 338953138925153547590470800371487866880#u128 <= destination

theorem invalid_remote_eq (network : fictionet_proto_tcp.segment.Network) :
    user.invalid_remote network = ok (invalidRemote network) := by
  unfold user.invalid_remote invalidRemote
  cases network <;> rfl

end TcpEffect
