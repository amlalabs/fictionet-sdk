import Link.Spec.Satisfiable

section

/-
# Link layer: each protocol reads what the one below gives

Proofs about `LinkProtoSpec` and `LinkHostRules` by themselves. ARP, IPv4 and Neighbor Discovery sit on Ethernet; Neighbor
Discovery also sits on IPv6, through the binding `Nd.Ipv6PacketMatches`;


| Layer on layer | What is proved | Theorem |
| --- | --- | --- |
| A frame on Ethernet and its station (IEEE 802.3 4.2.4.1.1) | A frame sent to a station's address, broadcast or an active group is delivered and recognized; one sent to another station's individual address is delivered and not recognized, so nothing goes to IP | `Link.Eth.Recognition.recognizes_sent`, `Link.Eth.Recognition.ignores_sent` |
| ARP on Ethernet (RFC 826, RFC 894) | A packet sent in a frame is the packet ARP reads from the frame Ethernet decodes, from the sender, broadcast or to the asker | `Link.Arp.ofFrame_of_ethFrameFor`, `Link.Arp.EthRequestEncodes.delivers`, `Link.Arp.EthReplyEncodes.delivers` |
| IPv4 on Ethernet (RFC 894) | A datagram sent in a frame is delivered as type 0x0800 with zero pad after it | `Link.Eth.Ipv4Encodes.delivers` |
| ND on IPv6 on Ethernet (RFC 4861, RFC 2464, RFC 8200) | A message sent in a frame is received from that frame by every receiver it is addressed to, and may be acted on | `Link.Nd.EncodesInEthernet.receives`, witness `Link.rs_in_ethernet` |
-/

namespace Link
/-- The premise of `Nd.EncodesInEthernet.receives` holds: the Router
Solicitation of `Examples` in an IPv6 packet with no extension header, in an
Ethernet frame to the all-routers group's address, is a frame the host may
send; a router receives it from that frame and acts on it. -/
def rsHeader : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 58, 255] ++ (Vector.replicate 16 (0 : UInt8)).toList ++ Nd.allRouters.toList
def rsPacket : Bytes := rsHeader ++ Examples.rsWire
def rsFrame : Eth.Request := ⟨Nd.multicastMac Nd.allRouters, Examples.xMac, none, .typed Eth.etherTypeIPv6 rsPacket⟩

end Link

end
