import FictionetLayerTcp.Groups.addresses_of

/-! # `addresses_of`, the one place proofs read it

The local and remote addresses of `network`, a network as a segment this
host sends reads it (local source).

`addresses_of_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.addresses_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `addresses_of` as the translation writes it. -/
theorem addresses_of_eq
    (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.addresses_of network =
      ((do
      match network with
      | fictionet_proto_tcp.segment.Network.V4 source destination =>
        let a ← fictionet_core.addresses.Address.v4 source
        let a1 ← fictionet_core.addresses.Address.v4 destination
        ok (a, a1)
      | fictionet_proto_tcp.segment.Network.V6 source destination =>
        let a ← fictionet_core.addresses.Address.v6 source
        let a1 ← fictionet_core.addresses.Address.v6 destination
        ok (a, a1)
      ) : Result (fictionet_core.addresses.Address × fictionet_core.addresses.Address)) := rfl

/-- `addresses_of` builds the two addresses of the network. -/
theorem addresses_of_v4 (s d : U32) :
    addresses_of (.V4 s d) = ok (.V4 (core.num.U32.to_be_bytes s), .V4 (core.num.U32.to_be_bytes d)) := by
  simp [addresses_of_eq, fictionet_core.addresses.Address.v4, lift]

theorem addresses_of_v6 (s d : U128) :
    addresses_of (.V6 s d) =
      ok (.V6 (core.num.U128.to_be_bytes s), .V6 (core.num.U128.to_be_bytes d)) := by
  simp [addresses_of_eq, fictionet_core.addresses.Address.v6, lift]

end TcpEffect
