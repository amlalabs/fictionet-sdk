import FictionetLayerUdp.Groups.connected_ConnectedUdp_apply_outer_limit

/-! # `ConnectedUdp::apply_outer_limit`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `apply_outer_limit` replaces the limit and nothing else. -/
theorem apply_outer_limit_effect (binding : connected.ConnectedUdp) (limit : U32) :
    connected.ConnectedUdp.apply_outer_limit binding limit =
      ok { binding with outer_limit := limit } := rfl

end UdpEffect
