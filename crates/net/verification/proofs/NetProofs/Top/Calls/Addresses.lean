import FictionetNet
import NetProofs.Lemmas.Calls.Endpoints

/-! # The addresses of a datagram, as the program names and reads them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- A datagram's addresses named by an endpoint: it goes there, and the source is left to the network. -/
theorem to_endpoint_eq (endpoint : addresses.Endpoint) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromEndpoint.from endpoint =
      ok { remote := endpoint, «local» := none } := rfl

/-- The same named by an address and a port. -/
theorem to_pair_eq {T : Type} (into : core.convert.Into T addresses.Address) (address : T) (port : U16) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromPairTU16.from into (address, port) = (do
      let address ← into.into address
      ok { remote := { address, port }, «local» := none }) := by
  simp only [fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromPairTU16.from, endpoint_of_pair_eq,
    Std.bind_assoc, Std.bind_ok]
  rfl

/-- Addresses named in full are taken as they are. -/
theorem to_udp_to_eq (to_ : sockets.udp.UdpTo) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromUdpTo.from to_ = ok to_ := rfl

/-- `UdpMetadata::new` gives the stack the two addresses the program names. -/
theorem metadata_new_eq (endpoint : addresses.Endpoint) («local» : Option addresses.Address) :
    fictionet_net.net.view.UdpMetadata.new endpoint «local» = ok { remote := endpoint, «local» } := rfl

/-- `UdpMetadata::endpoint` shows the remote endpoint the stack tells. -/
theorem metadata_endpoint_eq (metadata : fictionet_net.net.view.UdpMetadata) :
    fictionet_net.net.view.UdpMetadata.endpoint metadata = ok metadata.remote := rfl

/-- `UdpMetadata::local_address` shows the local address the stack tells, if any. -/
theorem metadata_local_address_eq (metadata : fictionet_net.net.view.UdpMetadata) :
    fictionet_net.net.view.UdpMetadata.local_address metadata = ok metadata.local := rfl

end NetCalls
