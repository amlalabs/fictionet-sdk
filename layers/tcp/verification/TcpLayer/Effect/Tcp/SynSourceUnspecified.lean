import FictionetLayerTcp.Groups.syn_source_unspecified

/-! # `syn_source_unspecified`, the one place proofs read it

`syn_source_unspecified_eq` states the call as the translation writes it. It
is the only proof that unfolds `fictionet_layer_tcp.syn_source_unspecified`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `syn_source_unspecified` as the translation writes it. -/
theorem syn_source_unspecified_eq
    (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.syn_source_unspecified network =
      ((do
      match network with
      | fictionet_proto_tcp.segment.Network.V4 source _ =>
        let i ← source >>> 24#i32
        ok (i = 0#u32)
      | fictionet_proto_tcp.segment.Network.V6 source _ => ok (source = 0#u128)
      ) : Result Bool) := rfl

end TcpEffect
