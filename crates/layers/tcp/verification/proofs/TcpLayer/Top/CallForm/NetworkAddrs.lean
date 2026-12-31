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

/-- Two networks with the same two addresses are one. -/
theorem network_ext {a b : fictionet_proto_tcp.segment.Network} (local_ : localAddrOf a = localAddrOf b)
    (remote : remoteAddrOf a = remoteAddrOf b) : a = b := by
  cases a <;> cases b <;> simp_all [localAddrOf, remoteAddrOf, Aeneas.Std.UScalar.eq_equiv_bv_eq]

end TcpLayerTop
