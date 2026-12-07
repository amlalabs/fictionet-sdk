import FictionetLayerTcp.Groups.network_of

/-! # `network_of`, the one place proofs read it

The addresses of an IP header as TCP's pseudo-header reads them; `None` when
the two are of different families.

`network_of_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.network_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `network_of` as the translation writes it. -/
theorem network_of_eq
    (source : fictionet_core.addresses.Address) (destination : fictionet_core.addresses.Address) :
    fictionet_layer_tcp.network_of source destination =
      ((do
      match source with
      | fictionet_core.addresses.Address.V4 s =>
        match destination with
        | fictionet_core.addresses.Address.V4 d =>
          let i ← lift (core.num.U32.from_be_bytes s)
          let i1 ← lift (core.num.U32.from_be_bytes d)
          ok (some (fictionet_proto_tcp.segment.Network.V4 i i1))
        | fictionet_core.addresses.Address.V6 _ => ok none
      | fictionet_core.addresses.Address.V6 s =>
        match destination with
        | fictionet_core.addresses.Address.V4 _ => ok none
        | fictionet_core.addresses.Address.V6 d =>
          let i ← lift (core.num.U128.from_be_bytes s)
          let i1 ← lift (core.num.U128.from_be_bytes d)
          ok (some (fictionet_proto_tcp.segment.Network.V6 i i1))
      ) : Result (Option fictionet_proto_tcp.segment.Network)) := rfl

end TcpEffect
