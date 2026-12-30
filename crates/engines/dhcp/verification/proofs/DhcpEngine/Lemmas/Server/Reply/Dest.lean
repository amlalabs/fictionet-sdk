import FictionetEngineDhcp

/-! # The fields of a reply's destination

`DestIs`: the fields of a `server.Dest` the code made, read by name. Nothing
here names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

/-- The fields of a destination. -/
structure DestIs (d : server.Dest) (source destination : core.net.ip_addr.Ipv4Addr) (port : U16)
    (link : server.Link) : Prop where
  source : d.source = source
  destination : d.destination = destination
  port : d.port = port
  link : d.link = link

end DhcpServerRoute
