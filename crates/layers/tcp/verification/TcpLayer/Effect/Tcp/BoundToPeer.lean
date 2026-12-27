import FictionetLayerTcp.Groups.bound_to_peer

/-! # `bound_to_peer`, the one place proofs read it

Whether a listener bound to `bound` takes an arriving segment whose peer
network (peer as source, local as destination) is `network`.

`bound_to_peer_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.bound_to_peer`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `bound_to_peer` as the translation writes it. -/
theorem bound_to_peer_eq
    (bound : conn.Bound) (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.bound_to_peer bound network =
      ((do
      match bound with
      | conn.Bound.Any => ok true
      | conn.Bound.V4 a =>
        match network with
        | fictionet_proto_tcp.segment.Network.V4 _ destination =>
          ok (a = destination)
        | fictionet_proto_tcp.segment.Network.V6 _ _ => ok false
      | conn.Bound.V6 a =>
        match network with
        | fictionet_proto_tcp.segment.Network.V4 _ _ => ok false
        | fictionet_proto_tcp.segment.Network.V6 _ destination =>
          ok (a = destination)
      ) : Result Bool) := rfl

end TcpEffect
