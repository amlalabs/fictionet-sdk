import Ipv6Walk

/-! # The error a host without IPsec finds in a packet -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerV6

/-- The error at a host without IPsec of a packet the decoder refuses, or reads as far as an AH
or ESP: that header, whole or malformed, is a Next Header value the host does not recognize, at the
field that names it (RFC 8200 section 4); every other refusal is what it is for the decoder. A packet
refused for a receive option limit has no error of the RFC. -/
def hostError6 : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error → Option Ipv6Error
  | .Ok header => some (.nextHeaderUnrecognized header.field.val)
  | .Err (.IpsecMalformed _ field) => some (.nextHeaderUnrecognized field.val)
  | .Err refusal => Ipv6Walk.spec6 refusal

end IpLayerV6
