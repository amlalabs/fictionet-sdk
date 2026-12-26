import LinkLayer.Effect.Discovery.Install
import LinkLayer.Step.Called

/-! # What a request for an IPv6 address leaves of the rows of a link that calls lead to -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReady

set_option autoImplicit false

namespace LinkLayerTop

/-- The call returns at every clock, and leaves the rows `Requested` says. -/
theorem LinkCalled.requested {config : memory.Config} {defers : Prop} {s : ArrayLink}
    (called : LinkCalled config defers s) (t : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    ∃ s', discovery.Link.request Mem s t request = ok s' ∧ Requested s request s' :=
  LinkStationSend.ok_of_spec (request_rows called.ready.1 t request)

/-- It leaves the link's MTU alone. -/
theorem LinkCalled.request_device_mtu {config : memory.Config} {defers : Prop} {s s' : ArrayLink}
    (called : LinkCalled config defers s) {t : U64} {request : fictionet_interface_packets.AddressRequest}
    (ran : discovery.Link.request Mem s t request = ok s') : s'.device_mtu = s.device_mtu := by
  obtain ⟨_, again, left⟩ := called.requested t request
  obtain rfl := Library.ok_inj (ran.symm.trans again)
  rcases request with ⟨_, _, _ | _, _ | _⟩ | _
  case Install.none.none | Withdraw => exact left.device_mtu
  all_goals exact congrArg Link.device_mtu left

#print axioms LinkCalled.request_device_mtu

end LinkLayerTop
