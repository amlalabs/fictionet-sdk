import IpProtoSpec

/-!
What every captured IPv4 packet of a host must satisfy, stated with the IP
protocol spec (`FictionetSpec.Ip`). The tap sits on the host's only interface,
so a packet is either one the host sent to the network or one it received
from the network and processed.

* Sent: the octets are exactly what a sender puts on the wire for the
  datagram they mean (`Ipv4Encodes`, RFC 791 3.1: version, IHL, total length,
  checksum, reserved flag, options, nothing beyond Total Length), and the host
  was allowed to send that datagram (`Ipv4HostMaySend`, RFC 1122 3.2.1.3,
  3.2.1.7: own unicast source, TTL not zero, no loopback or "this network"
  addresses on the network).
* Received: the octets break no IPv4 receive rule (`Ipv4Valid`), they have a
  meaning, and the host may deliver that datagram (`Ipv4HostAccepts`, RFC 1122
  3.2.1.3: destined for the host, valid source, no incomplete source route).

IPv6 packets and IPv4 headers with options are outside the decision procedure
in `IpTrace.Decide`; it reports them rather than deciding them.
-/

namespace IpTrace
open FictionetSpec.Ip

structure Packet where
  bytes : Bytes
  /-- The host sent this packet (the tap saw it leave). -/
  outgoing : Bool

structure Capture where
  /-- The host's address on the tapped interface. -/
  host : BitVec 32
  /-- The directed broadcast addresses of the host's connected network. -/
  broadcasts : List (BitVec 32)
  packets : List Packet

/-- Packets as the capture tools record them: (sent by the host, IP octets). -/
def ofCaptured (packets : List (Bool × List UInt8)) : List Packet :=
  packets.map fun (o, b) => { bytes := b, outgoing := o }

/-- The capturing host: one address, the broadcasts of its network, no
multicast groups. -/
def hostConfig (c : Capture) : Ipv4HostConfig where
  ownAddress a := a = c.host
  directedBroadcast a := a ∈ c.broadcasts
  memberOf _ := False

def PacketOk (c : Capture) (p : Packet) : Prop :=
  if p.outgoing then
    ∃ d, Ipv4Encodes d p.bytes ∧ Ipv4HostMaySend (hostConfig c) false true false d
  else
    Ipv4Valid p.bytes ∧ ∃ d, ipv4Meaning p.bytes = some d ∧ Ipv4HostAccepts (hostConfig c) true d

def Conforms (c : Capture) : Prop := ∀ p ∈ c.packets, PacketOk c p

end IpTrace
