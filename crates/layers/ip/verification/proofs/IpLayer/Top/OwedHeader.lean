import RfcFormIpHost

/-! # The headers of the messages a host owes -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

/-- The header of an ICMPv4 message that the host owes has no options: its first octet is 0x45. A fragment that is not the
last holds no fewer than the 48 octets of data that every path takes (RFC 791 3.2). -/
def OwedHeader4 (b : List UInt8) : Prop :=
  v4Protocol b = 1 → byteAt b 0 = 69 ∧ (v4MF b = true → 48 ≤ (payload4 b).length)

/-- The header of a message that the host owes. ICMPv6 comes right after an IPv6 header, except in a report of MLD, which
goes to a group. A fragment of a message has a Fragment header there. -/
structure OwedHeader (b : List UInt8) : Prop where
  four : byteAt b 0 / 16 = 4 → OwedHeader4 b
  six : byteAt b 0 / 16 = 6 → v6NextHeader b = nhIcmpv6 ∨ v6NextHeader b = nhFragment ∨ multicast6 (destination6 b) = true

end IpLayerSend
