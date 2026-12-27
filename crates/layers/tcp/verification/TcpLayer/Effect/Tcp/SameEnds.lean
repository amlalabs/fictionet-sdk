import FictionetLayerTcp.Groups.same_ends

/-! # `same_ends`, the one place proofs read it

Whether two ends are the same pair of sockets.

`same_ends_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.same_ends`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `same_ends` as the translation writes it. -/
theorem same_ends_eq
    (a : conn.Ends) (b : conn.Ends) :
    fictionet_layer_tcp.same_ends a b =
      ((do
      if (a.local_port != b.local_port) || (a.remote_port != b.remote_port)
      then ok false
      else
        match a.network with
        | fictionet_proto_tcp.segment.Network.V4 s1 d1 =>
          match b.network with
          | fictionet_proto_tcp.segment.Network.V4 s2 d2 =>
            ok ((s1 = s2) && (d1 = d2))
          | fictionet_proto_tcp.segment.Network.V6 _ _ => ok false
        | fictionet_proto_tcp.segment.Network.V6 s1 d1 =>
          match b.network with
          | fictionet_proto_tcp.segment.Network.V4 _ _ => ok false
          | fictionet_proto_tcp.segment.Network.V6 s2 d2 =>
            ok ((s1 = s2) && (d1 = d2))
      ) : Result Bool) := rfl

end TcpEffect
