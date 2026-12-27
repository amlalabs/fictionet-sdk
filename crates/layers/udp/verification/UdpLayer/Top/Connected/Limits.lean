import UdpLayer.Effect.Connected.ApplyOuterLimit

/-! # The limit the carrying service gives `ConnectedUdp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected

set_option autoImplicit false

namespace UdpLayerRfc

/-- `apply_outer_limit` always returns. The binding then has `limit` as the most
octets of a UDP datagram, header included, which `Forwards` reads; nothing else
of it changes. -/
theorem connected_limit (binding : ConnectedUdp) (limit : U32) :
    ∃ after, ConnectedUdp.apply_outer_limit binding limit = ok after ∧
      after = { binding with outer_limit := limit } :=
  ⟨_, UdpEffect.apply_outer_limit_effect binding limit, rfl⟩

end UdpLayerRfc
