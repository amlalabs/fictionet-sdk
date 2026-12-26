import FictionetLayerIp.Groups.v6_HEADER
import Ipv6Walk.Constants

/-! # Fixed IPv6 header length

An IPv6 base header has 40 octets (RFC 8200 section 3). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

theorem v6_header_eq : v6.HEADER = 40#usize := by
  unfold v6.HEADER
  exact ProtoIp.ipv6_HEADER_eq

#print axioms v6_header_eq

end IpLayerTop
