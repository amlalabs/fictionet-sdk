import FictionetLayerTcp.Groups.ends_of

/-! # `ends_of`, the one place proofs read it

The ends of a segment that arrived over `network` (remote source), with its
ports, seen from this host.

`ends_of_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.ends_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `ends_of` as the translation writes it. -/
theorem ends_of_eq
    (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16) :
    fictionet_layer_tcp.ends_of network source_port destination_port =
      ((do
      match network with
      | fictionet_proto_tcp.segment.Network.V4 source destination =>
        ok
          {
            network := (fictionet_proto_tcp.segment.Network.V4 destination source),
            local_port := destination_port,
            remote_port := source_port
          }
      | fictionet_proto_tcp.segment.Network.V6 source destination =>
        ok
          {
            network := (fictionet_proto_tcp.segment.Network.V6 destination source),
            local_port := destination_port,
            remote_port := source_port
          }
      ) : Result conn.Ends) := rfl

end TcpEffect
