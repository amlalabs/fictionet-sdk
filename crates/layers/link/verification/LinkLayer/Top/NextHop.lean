import LinkLayer.Effect.Header
import LinkLayer.Lemmas.StationSend.DestinationSlot

/-! # The link address of an IPv4 next hop, for the link's users

What `Link::destination_slot` answers for a next hop that the hint holds, which names no row of the ARP table, and
where `Link::send_to` sends a frame to 255.255.255.255. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkNextHop

/-- 169.254.255.255, which goes to all stations, as a number. -/
theorem link_local_broadcast_eq : LINK_LOCAL_BROADCAST = 2852061183#u32 := LinkEffect.link_local_broadcast_eq

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  (s : Link M A N O N6 R6 D6 Ow OU) (hop : Std.Array U8 4#usize)

/-- A next hop that the hint holds at the link's time is answered from it, unless it is 169.254.255.255. -/
theorem hinted {mac : Std.Array U8 6#usize} (other : core.num.U32.from_be_bytes hop ≠ LINK_LOCAL_BROADCAST)
    (held : Link.cached_link mem s (core.num.U32.from_be_bytes hop) s.now = ok (some mac)) :
    Link.destination_slot mem s (.V4 hop) = ok (some mac, core.num.Usize.MAX) :=
  LinkEffect.destination_slot_v4_cached mem s hop mac other held

variable {mem s hop} in
/-- On Ethernet a frame to 255.255.255.255 goes to all stations and leaves the link as it was, unless the hint holds
that hop. -/
theorem broadcast_sent {next : Link M A N O N6 R6 D6 Ow OU} {frame : fictionet_interface_packets.Frame U32}
    {mac : Std.Array U8 6#usize} (eth : s.medium = .Ethernet) (hopEq : frame.next_hop = .V4 hop)
    (all : core.num.U32.from_be_bytes hop = core.num.U32.MAX)
    (cold : Link.cached_link mem s core.num.U32.MAX s.now = ok none)
    (sent : Link.send_to mem s frame = ok (.Now mac, next)) : mac = BROADCAST ∧ next = s :=
  LinkEffect.send_to_unplaced mem eth (hopEq ▸ LinkEffect.destination_slot_broadcast mem s hop all cold) sent

#print axioms hinted
#print axioms broadcast_sent

end LinkNextHop
