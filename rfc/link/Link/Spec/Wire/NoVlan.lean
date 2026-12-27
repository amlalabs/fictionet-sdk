import Link.Spec.Wire

/-! # Frames that belong to no particular VLAN, and the ARP packet in one -/

namespace Link

namespace Eth

/--
WHAT THIS IS
  The frame belongs to no particular VLAN. Either it has no VLAN tag, or its tag has
  VLAN number 0. A VLAN is one of several separate networks that share one cable.

WHY A TAG WITH NUMBER 0 COUNTS AS NO VLAN
  Such a tag says only how urgent the frame is. IEEE 802.1Q table 9-2 on VID 0: "The null
  VID. Indicates that the tag header contains only priority information; no VID is present
  in the frame." The standard calls the frame priority-tagged. Some switches and network
  cards send all their traffic this way.

WHO NEEDS IT
  Our station is one interface without VLANs. It takes these frames and no other tagged
  ones: `Eth.HandsUp` (IPv4 and IPv6), `Arp.ofFrame` (ARP) and `Nd.ReceivesInEthernet`
  (Neighbor Discovery). What we send never has a tag.

EXAMPLES
  No tag: yes. A tag with priority 5 and VLAN number 0: yes. VLAN number 42: no.

WHERE IT COMES FROM
  IEEE 802.1Q says what the number 0 means. That a host without VLANs then takes the
  frame is LINUX. RFC 894, RFC 826 and RFC 2464 do not speak about tags.

LINUX (v7.4)
  `__netif_receive_skb_core` (`net/core/dev.c`) takes the tag off (`skb_vlan_untag`),
  and when the number is 0 it forgets the tag and hands the frame on by the type number
  behind it. For a number that has no VLAN interface it marks the frame as meant for
  another host. Linux also takes off several number-0 tags in a row, and tags of type
  88A8. This specification reads one tag of type 8100 and nothing more
  (`Eth.decodeLeast`): what is behind it is the frame's type and data.
-/
def Frame.NoVlan (f : Frame) : Prop := ∀ t, f.tag = some t → t.vid = 0

/- This can be computed, so the rules below can use it in an "if". -/
instance (f : Frame) : Decidable f.NoVlan := by
  unfold Frame.NoVlan
  cases f.tag with
  | none => exact isTrue (by simp)
  | some t => exact decidable_of_iff (t.vid = 0) (by simp)

/--
WHAT THIS IS
  What a frame carries for a station without VLANs: the type number and the packet behind
  it. This is the one place that says where in a frame they are. Every text that reads a
  received frame by its octets reads it here.

THE THREE CASES
  No VLAN tag: the type and the data of the frame (RFC 894).
  A tag with VLAN number 0: the type and the data behind the tag (`Eth.Frame.NoVlan`).
  Anything else: `none`. That is a tag with another VLAN number, a second tag behind the
  first, a frame too short for its header, or a length in place of a type (RFC 1042).

WHAT IT DOES NOT SAY
  It does not ask whom the frame is for (`Eth.HandsUp` does). The packet still has the pad
  of a short frame at its end. What we send never has a tag.

WHERE IT COMES FROM
  The places are those of `Eth.decodeLeast`. That number 0 counts as no VLAN is LINUX,
  see `Eth.Frame.NoVlan`.
-/
def carried (b : Bytes) : Option (Nat × Bytes) :=
  match decodeLeast (headerSize b) .envelope false b with
  | .error _ => none
  | .ok f =>
    match f.payload with
    | .llc _ => none
    | .typed type data => if f.NoVlan ∧ type ≠ tpidCTag then some (type, data) else none

end Eth

namespace Arp

/--
WHAT THIS IS
  Finds the ARP packet in a received frame. There are three possible answers:
  `none`: this frame is not ARP for this station.
  `some` error: it is, but the bytes are too short to be a packet.
  `some` packet: here it is.

WHAT COUNTS AS ARP
  The type number is 0x0806, in either of the two ways to fill a frame: RFC 894 or RFC
  1042 (`Eth.Frame.client`; RFC 1122 section 2.3.3). Padding after the packet is ignored.

FRAMES WITH A VLAN TAG
  A tag with VLAN number 0 changes nothing: it says only how urgent the frame is, so the
  ARP packet behind it is read as always. A frame on any other VLAN is never ARP for this
  station, which is one interface without VLANs (`Eth.Frame.NoVlan`). RFC 826 says nothing
  about VLAN tags; both halves are LINUX.

LINUX (v7.4)
  `__netif_receive_skb_core` in net/core/dev.c removes a tag with number 0 and hands the
  frame on by its inner type number, so ARP in it is received. For another VLAN number
  without a matching VLAN interface it marks the frame as meant for another host, and
  `arp_rcv` in net/ipv4/arp.c ignores those.
-/
def ofFrame (f : Eth.Frame) : Option (Except Error Packet) :=
  if f.NoVlan then
    match f.client with
    | some (et, d) => if et = Eth.etherTypeArp then some (decode d) else none
    | none => none
  else none

end Arp

end Link
