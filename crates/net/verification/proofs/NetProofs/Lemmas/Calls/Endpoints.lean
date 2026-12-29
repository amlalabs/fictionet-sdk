import FictionetCore
import FictionetStack

/-! # The endpoints a program names

`listen`, `connect` and `bind_udp` take a port, an endpoint, or an address and
a port. These are the conversions, for every input. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- A port names no address: the user's socket is on every one. -/
theorem port_into_eq (port : U16) :
    sockets.ListenEndpoint.Insts.CoreConvertFromU16.from port =
      ok { address := none, port } := rfl

/-- An endpoint named as the local one keeps its address and port. -/
theorem listen_endpoint_of_endpoint_eq (e : addresses.Endpoint) :
    sockets.ListenEndpoint.Insts.CoreConvertFromEndpoint.from e =
      ok { address := some e.address, port := e.port } := rfl

/-- `(address, port)` named as the local endpoint keeps both. -/
theorem listen_endpoint_of_pair_eq {T : Type} (into : core.convert.Into T addresses.Address) (address : T)
    (port : U16) :
    sockets.ListenEndpoint.Insts.CoreConvertFromPairTU16.from into (address, port) =
      (do let a ← into.into address; ok { address := some a, port }) := rfl

/-- `(address, port)` named as the remote endpoint keeps both. -/
theorem endpoint_of_pair_eq {T : Type} (into : core.convert.Into T addresses.Address) (address : T)
    (port : U16) :
    addresses.Endpoint.Insts.CoreConvertFromPairTU16.from into (address, port) =
      (do let a ← into.into address; ok { address := a, port }) := rfl

end NetCalls
