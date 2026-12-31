import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.Sample

/-! # A link that starts, on the memory of a host

So `owned_link_meets_rfc` is about some link. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Calls (LinkMemory placesOf)

set_option autoImplicit false

namespace LinkLayerAcceptance

/-- `Link::new` builds a link on `ownedArenas`. -/
theorem starts :
    ∃ s₀, Link.new LinkMemory.owned.mem memory.Config.DEFAULT ownedArenas .Ethernet defaultMac defaultSources MTU = ok (some s₀) := by
  have sizes : memory.Config.DEFAULT.neighbours = 8#usize ∧ memory.Config.DEFAULT.neighbours6 = 8#usize ∧
      memory.Config.DEFAULT.upward_notices = 16#usize := by
    simp [LinkEffect.default_config_eq, LinkEffect.neighbours_eq, LinkEffect.neighbours6_eq, LinkEffect.owed_up_eq]
  have four : (placesOf LinkMemory.owned.neighboursRef ownedArenas.neighbours).length = 8 := rfl
  have six : (placesOf LinkMemory.owned.neighbours6Ref ownedArenas.neighbours6).length = 8 := rfl
  have notices : (placesOf LinkMemory.owned.noticesRef ownedArenas.owed_up).length = 32 := rfl
  exact (LinkInUse.meets_shipped .owned).1 memory.Config.DEFAULT.neighbours memory.Config.DEFAULT.neighbours6 ownedArenas .Ethernet
    defaultMac defaultSources MTU (by simp [sizes, four]) (by simp [sizes]) (by simp [sizes, six])
    (by simp [sizes, nd.ROUTERS6])
    (by simp [sizes, notices]) (by simp [MTU]) (by simp [MTU]) (by decide)

/-- `Link::new` builds a link on `ownedArenas`, whatever the allocator. -/
theorem owned_link_starts (A : Type) :
    ∃ s₀, Link.new
      (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A)
      memory.Config.DEFAULT ownedArenas .Ethernet defaultMac defaultSources MTU = ok (some s₀) :=
  LinkMemory.owned_is_translated A ▸ starts

end LinkLayerAcceptance
