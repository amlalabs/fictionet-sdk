import NetProofs.Lemmas.Calls.GivenList

/-! # The endpoints a user names, for the stack

`listen`, `connect` and `bind_udp` take a port, an endpoint, or an address and
a port. These are the conversions, for every input. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- The stack's endpoint of the user's: the same address and port. -/
def stackEndpoint (e : fictionet_net.wire.IpEndpoint) : sockets.Endpoint :=
  { address := givenAddress e.addr, port := e.port }

/-- The stack's local endpoint of the user's: the same port, and the same address or none. -/
def stackListenEndpoint (e : fictionet_net.wire.IpListenEndpoint) : sockets.ListenEndpoint :=
  { address := e.addr.map givenAddress, port := e.port }

/-- Net's conversion of a remote endpoint is `stackEndpoint`. -/
theorem endpoint_into_eq (e : fictionet_net.wire.IpEndpoint) :
    core.convert.IntoFrom.into
      fictionet_net.fictionet_stack.sockets.Endpoint.Insts.CoreConvertFromIpEndpoint e = ok (stackEndpoint e) := by
  simp [core.convert.IntoFrom.into, fictionet_net.fictionet_stack.sockets.Endpoint.Insts.CoreConvertFromIpEndpoint.from,
    address_of_eq, stackEndpoint]

/-- Net's conversion of a local endpoint is `stackListenEndpoint`. -/
theorem listen_endpoint_into_eq (e : fictionet_net.wire.IpListenEndpoint) :
    core.convert.IntoFrom.into
      fictionet_net.fictionet_stack.sockets.ListenEndpoint.Insts.CoreConvertFromIpListenEndpoint e =
        ok (stackListenEndpoint e) := by
  obtain ⟨addr, port⟩ := e
  cases addr <;>
    simp [core.convert.IntoFrom.into, core.option.Option.map,
      fictionet_net.fictionet_stack.sockets.ListenEndpoint.Insts.CoreConvertFromIpListenEndpoint.from,
      fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleIpAddressAddress.call_once, address_of_eq, stackListenEndpoint]

/-- A port names no address: the user's socket is on every one. -/
theorem port_into_eq (port : U16) :
    core.convert.IntoFrom.into fictionet_net.wire.IpListenEndpoint.Insts.CoreConvertFromU16 port =
      ok { addr := none, port } := rfl

/-- An endpoint named as the local one keeps its address and port. -/
theorem listen_endpoint_of_endpoint_eq (e : fictionet_net.wire.IpEndpoint) :
    core.convert.IntoFrom.into fictionet_net.wire.IpListenEndpoint.Insts.CoreConvertFromIpEndpoint e =
      ok { addr := some e.addr, port := e.port } := rfl

/-- `(address, port)` named as the local endpoint keeps both. -/
theorem listen_endpoint_of_pair_eq {T : Type} (into : core.convert.Into T fictionet_net.wire.IpAddress) (address : T)
    (port : U16) :
    core.convert.IntoFrom.into (fictionet_net.wire.IpListenEndpoint.Insts.CoreConvertFromPairTU16 into)
      (address, port) = (do let a ← into.into address; ok { addr := some a, port }) := rfl

/-- `(address, port)` named as the remote endpoint keeps both. -/
theorem endpoint_of_pair_eq {T : Type} (into : core.convert.Into T fictionet_net.wire.IpAddress) (address : T)
    (port : U16) :
    core.convert.IntoFrom.into (fictionet_net.wire.IpEndpoint.Insts.CoreConvertFromPairTU16 into) (address, port) =
      (do let a ← into.into address; ok { addr := a, port }) := rfl

end NetCalls
