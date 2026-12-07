import FictionetLayerTcp.Groups.bound_to

/-! # `bound_to`, the one place proofs read it

Whether a row in LISTEN bound to `bound` takes a segment whose ends, seen
from this host, are `network` (the local address the source).

`bound_to_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.bound_to`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `bound_to` as the translation writes it. -/
theorem bound_to_eq
    (bound : conn.Bound) (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.bound_to bound network =
      ((do
      match bound with
      | conn.Bound.Any => ok true
      | conn.Bound.V4 a =>
        match network with
        | fictionet_proto_tcp.segment.Network.V4 source _ => ok (a = source)
        | fictionet_proto_tcp.segment.Network.V6 _ _ => ok false
      | conn.Bound.V6 a =>
        match network with
        | fictionet_proto_tcp.segment.Network.V4 _ _ => ok false
        | fictionet_proto_tcp.segment.Network.V6 source _ => ok (a = source)
      ) : Result Bool) := rfl

end TcpEffect
