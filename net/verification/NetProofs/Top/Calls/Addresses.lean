import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.ShownList

/-! # The addresses of a datagram, as the program names and reads them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- A datagram's addresses named by an endpoint: it goes there, and the source is left to the network. -/
theorem to_endpoint_eq (endpoint : fictionet_net.wire.IpEndpoint) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromIpEndpoint.from endpoint =
      ok { remote := stackEndpoint endpoint, «local» := none } := by
  simp only [fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromIpEndpoint.from,
    fictionet_net.fictionet_stack.sockets.udp.UdpTo.Insts.CoreConvertFromIpEndpoint.from, endpoint_into_eq, Std.bind_ok]

/-- The same named by an address and a port. -/
theorem to_pair_eq {T : Type} (into : core.convert.Into T fictionet_net.wire.IpAddress) (address : T) (port : U16) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromPairTU16.from into (address, port) = (do
      let addr ← into.into address
      ok { remote := stackEndpoint { addr, port }, «local» := none }) := by
  simp only [fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromPairTU16.from, fictionet_net.wire.IpEndpoint.new,
    core.convert.IntoFrom.into, to_endpoint_eq, Std.bind_ok]
  rfl

/-- Addresses named in full are taken as they are. -/
theorem to_udp_to_eq (to_ : sockets.udp.UdpTo) :
    fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromUdpTo.from to_ = ok to_ := by
  simp only [fictionet_net.net.view.UdpMetadata.Insts.CoreConvertFromUdpTo.from]

/-- `UdpMetadata::new` gives the stack the two addresses the program names. -/
theorem metadata_new_eq (endpoint : fictionet_net.wire.IpEndpoint) («local» : Option fictionet_net.wire.IpAddress) :
    fictionet_net.net.view.UdpMetadata.new endpoint «local» =
      ok { remote := stackEndpoint endpoint, «local» := «local».map givenAddress } := by
  simp only [fictionet_net.net.view.UdpMetadata.new, endpoint_into_eq, Std.bind_ok]
  cases «local» <;> simp [core.option.Option.map,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleIpAddressAddress.call_once, address_of_eq]

/-- `UdpMetadata::endpoint` shows the remote endpoint the stack tells. -/
theorem metadata_endpoint_eq (metadata : fictionet_net.net.view.UdpMetadata) :
    fictionet_net.net.view.UdpMetadata.endpoint metadata =
      ok { addr := shownAddress metadata.remote.address, port := metadata.remote.port } := by
  simp [fictionet_net.net.view.UdpMetadata.endpoint, core.convert.IntoFrom.into,
    fictionet_net.wire.IpEndpoint.Insts.CoreConvertFromEndpoint.from,
    fictionet_net.wire.IpEndpoint.new, ip_of_eq]

/-- `UdpMetadata::local_address` shows the local address the stack tells, if any. -/
theorem metadata_local_address_eq (metadata : fictionet_net.net.view.UdpMetadata) :
    fictionet_net.net.view.UdpMetadata.local_address metadata = ok (metadata.local.map shownAddress) := by
  simp only [fictionet_net.net.view.UdpMetadata.local_address]
  cases metadata.local <;> simp [core.option.Option.map,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleAddressIpAddress.call_once, ip_of_eq]

end NetCalls
