import RfcFormLinkCalls.Memory

/-! # What the examples build a link from

The arenas of a host's link, with 8 places for IPv4 neighbours, 8 for IPv6 neighbours and 32
for notices, and the address and the sources of station X. -/

open Aeneas Aeneas.Std fictionet_layer_link
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkLayerAcceptance

/-- Arenas of `memory::OwnedLink`. -/
def ownedArenas : LinkMemory.owned.Arenas where
  addresses := Std.Array.repeat 4#usize 0#u32
  broadcasts := Std.Array.repeat 4#usize 0#u32
  neighbours := ⟨Slice.from (List.replicate 8 NO_NEIGHBOUR) (by simp; scalar_tac)⟩
  own := Std.Array.repeat 4#usize nd.NO_OWN
  neighbours6 := ⟨Slice.from (List.replicate 8 nd.NO_NEIGHBOUR6) (by simp; scalar_tac)⟩
  routers6 := Std.Array.repeat 2#usize nd.NO_ROUTER6
  destinations6 := Std.Array.repeat 8#usize nd.NO_DEST6
  owed := Std.Array.repeat 8#usize NOTHING_OWED
  owed_up := ⟨Slice.from (List.replicate 32 NOTHING_UP) (by simp; scalar_tac)⟩

/-- Station X's Ethernet address (`02:00:00:00:00:01`). -/
def defaultMac : Std.Array U8 6#usize :=
  Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

/-- An ND source of 32 zero octets. -/
def defaultSource : fictionet_core.entropy.NdSource := ⟨Std.Array.repeat 32#usize 0#u8⟩

/-- Separate ND and DAD entropy sources for `Link.new`. -/
def defaultSources : Sources := ⟨defaultSource, ⟨Std.Array.repeat 32#usize 0#u8⟩⟩

end LinkLayerAcceptance
