import LinkLayer.Lemmas.StationSend.DestinationSlot

/-! # The link address of an IPv4 next hop, for the link's users

What `Link::destination_slot` answers for a next hop that the hint holds and for 255.255.255.255. Neither answer
names a row of the ARP table. -/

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

/-- 255.255.255.255 is answered as broadcast unless the hint holds it. -/
theorem broadcast (all : core.num.U32.from_be_bytes hop = core.num.U32.MAX)
    (cold : Link.cached_link mem s core.num.U32.MAX s.now = ok none) :
    Link.destination_slot mem s (.V4 hop) = ok (some BROADCAST, core.num.Usize.MAX) :=
  LinkEffect.destination_slot_broadcast mem s hop all cold

#print axioms hinted
#print axioms broadcast

end LinkNextHop
