import LinkLayer.Effect.Discovery.Install
import LinkLayer.Step.Called

/-! # What a request for an IPv6 address leaves of the rows of a link that calls lead to -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReady

set_option autoImplicit false

namespace LinkLayerTop

/-- The call returns at every clock, and leaves the rows `Requested` says. -/
theorem LinkCalled.requested {places : Usize} {defers : Prop} {s : ArrayLink}
    (called : LinkCalled places defers s) (t : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    ∃ s', discovery.Link.request Mem s t request = ok s' ∧ Requested s request s' :=
  LinkStationSend.ok_of_spec (request_rows called.ready.1 t request)

end LinkLayerTop
