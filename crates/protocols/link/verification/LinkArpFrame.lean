import LinkEthEncode

/-! # The Ethernet frame that carries an ARP packet (RFC 826)

`arp::ethernet_request` addresses the frame: from the station's own
address, to the broadcast address for a request, to the requester's address
for a reply, of type 0x0806, carrying the packet's octets. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link LinkEthEncode LinkEthDecode

namespace LinkArpFrame

theorem broadcast_mac : mac arp.BROADCAST = Link.Eth.broadcast := by
  unfold arp.BROADCAST
  decide

theorem ether_type : arp.ETHER_TYPE.val = Link.Eth.etherTypeArp := by
  unfold arp.ETHER_TYPE
  rfl

/-- `ethernet_request`, for every station address, destination and packet:
the frame `Link.Arp.EthFrameFor` asks for, of no tag, for every ARP packet
whose octets it carries. -/
theorem ethernet_request_refines (sender : Array U8 6#usize) (toHw : Option (Array U8 6#usize))
    (packet : Slice U8) :
    ∃ r, arp.ethernet_request sender toHw packet = ok r ∧ r.tag = none ∧
      ∀ p : Link.Arp.Packet, Link.Arp.bytes p = packet.val.map Link.ofWire →
        Link.Arp.EthFrameFor (sender.val.map Link.ofWire) p (toHw.map fun h => h.val.map Link.ofWire)
          (requestOf r) := by
  cases toHw with
  | none =>
    refine ⟨_, rfl, rfl, fun p hp => ⟨mac_list sender, ?_, broadcast_mac, rfl⟩⟩
    simp only [requestOf, ether_type, hp]
  | some hw =>
    refine ⟨_, rfl, rfl, fun p hp => ⟨mac_list sender, ?_, mac_list hw, rfl⟩⟩
    simp only [requestOf, ether_type, hp]

end LinkArpFrame
