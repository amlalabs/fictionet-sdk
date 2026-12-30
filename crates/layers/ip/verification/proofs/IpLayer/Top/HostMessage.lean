import RfcFormIpHost.State

/-! # The messages a host makes of its own: ICMP to one host, and IGMP or MLD to a group -/

open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The octets `b` are the datagram `d`, with no options, no Type of Service and Don't Fragment clear, and no fragment. -/
structure Written4 (d : Ipv4Datagram) (b : List UInt8) : Prop where
  encodes : Ipv4Encodes d b
  first : byteAt b 0 = 69
  df : d.header.df = false
  whole : Ipv4Whole d
  tos : d.header.tos = 0

/-- An ICMPv4 message that the host may send: no Redirect, no Echo Request, and no Fragmentation Needed. -/
def OwnMessage4 (message : List UInt8) : Prop :=
  byteAt message 0 ≠ 5 ∧ byteAt message 0 ≠ 8 ∧ (byteAt message 0 = 3 → byteAt message 1 ≠ 4)

/-- An ICMPv6 message that the host may send: an Echo Reply, or an error but Packet Too Big, which is for routers. -/
def OwnMessage6 : Icmp6Message → Prop
  | .echoReply .. | .destinationUnreachable .. | .timeExceeded .. | .parameterProblem .. => True
  | _ => False

/-- The octets `b` are the packet `p` with the ICMPv6 message `x`, which comes right after a header without flow label. -/
structure Written6 (p : Ipv6Packet) (x : Icmp6Message) (b : List UInt8) : Prop where
  encodes : ∀ cfg, Ipv6Encodes cfg p b
  next : v6NextHeader b = nhIcmpv6
  flow_label : p.header.flowLabel = 0
  exts : p.exts = []
  tail : p.tail = .upper nhIcmpv6 40
  message : icmp6Meaning p.body = some x

/-- A message of the host's own, as it writes it. One to a single host is ICMP: no Echo Request, and it tells no MTU. -/
inductive HostMessage (b : List UInt8) : Prop
  | icmp4 {d} (written : Written4 d b) (icmp : d.header.protocol.toNat = 1) (some_ : 0 < d.payload.length)
      (own : OwnMessage4 d.payload)
  | igmp (version : byteAt b 0 / 16 = 4) (long : 20 ≤ b.length) (first : v4FragmentOffset b = 0) (group : v4Dst b / 2 ^ 28 = 14)
      (igmp : v4Protocol b = 2)
  | icmp6 {p x} (written : Written6 p x b) (own : OwnMessage6 x)
  | mld (version : byteAt b 0 / 16 = 6) (long : 40 ≤ b.length) (whole : v6NextHeader b ≠ 44) (group : byteAt b 24 = 255)

end IpLayerTop
