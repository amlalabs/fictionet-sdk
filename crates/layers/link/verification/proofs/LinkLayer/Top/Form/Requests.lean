import LinkLayer.Lemmas.Octets
import LayerRfc

/-! # The address requests of a caller as the rules have them -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerState

/-- `Address4Request` to `StackBoundary.Address4Request`. -/
def readAddress4Request : fictionet_interface_packets.Address4Request → StackBoundary.Address4Request
  | .Install a => .install (bytes4 a)
  | .Withdraw a => .withdraw (bytes4 a)

/-- `AddressRequest` to `StackBoundary.AddressRequest`. -/
def readAddressRequest : fictionet_interface_packets.AddressRequest → StackBoundary.AddressRequest
  | .Install a anycast pref val =>
      .install (bytes16 a) anycast (pref.map (·.val)) (val.map (·.val))
  | .Withdraw a => .withdraw (bytes16 a)

end LinkLayerState
