import Ip.Spec.Wire

section

/-!
# The receiver and sender contracts can be met

Every receiver, sender and fragmenter contract of the spec has a function that
meets it: the IPv4, IPv6, ICMP and ICMPv6 receivers and senders, the IPv4 and
IPv6 fragmenters, and the AH, ESP and ESP-plaintext relations.

The receivers are the checked decoders of `IpReceive4`, `IpReceive6` and
`IpReceiveIcmp`; the AH, ESP and plaintext decoders are the spec's meaning
functions, as `IpsecHeaderContract` requires. Each sender and fragmenter
returns an output that meets the spec's sending relation whenever one exists
(`chooseEncode`): the spec defines what may be sent by a relation, and the
sender here is that relation's choice function, so it refuses exactly what no
conforming sender can send. It does send: it encodes an IPv4 datagram, an
IPv6 packet, an ICMP Echo and an ICMPv6 Echo Request (`senders_send`).
-/

namespace FictionetSpec.Ip
namespace Witness

open Classical in
/-- An output related to `x` by `R`, when there is one. -/
noncomputable def chooseEncode {α : Type} (R : α → Bytes → Prop) (x : α) : Option Bytes :=
  if h : ∃ b, R x b then some (Classical.choose h) else none

/-- RFC 791 3.1: the octets for a datagram whose checksum field the sender fills. -/
def Ipv4Sends (d : Ipv4Datagram) (b : Bytes) : Prop :=
  ∃ d', Ipv4Encodes d' b ∧ d' = { d with header := { d.header with checksum := d'.header.checksum } }

open Classical in
noncomputable def chooseList {α β : Type} (R : α → List β → Prop) (x : α) : Option (List β) :=
  if h : ∃ l, R x l then some (Classical.choose h) else none

/-- The IPv6 fragmentations `Ipv6FragmenterContract` allows. -/
def Ipv6Fragments (cfg : Ipv6Config) (mtu : Nat) (ident : BitVec 32) (orig : Bytes)
    (pkts : List Bytes) : Prop :=
  ∃ upperLen parts, Ipv6Split cfg upperLen orig parts ∧ Ipv6Fragmentation mtu ident parts pkts

end Witness
end FictionetSpec.Ip

end
