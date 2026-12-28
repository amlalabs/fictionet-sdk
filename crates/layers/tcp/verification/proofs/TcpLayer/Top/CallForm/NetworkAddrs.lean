import FictionetProtoTcp.Groups.segment_Network
import AddressesRoutes

/-! # The two addresses of a segment's network part -/

set_option autoImplicit false

namespace TcpLayerTop

def localAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 l _ => .v4 l.bv
  | .V6 l _ => .v6 l.bv

def remoteAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 _ r => .v4 r.bv
  | .V6 _ r => .v6 r.bv

end TcpLayerTop
