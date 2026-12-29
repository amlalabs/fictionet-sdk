import StackProofs.Acceptance.OnMemory
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.BareIp.Def

/-! # The link's notice limit in every reachable state

The link's state invariant (`LinkLayerState.StateInv`, Ethernet) and its
bare-IP invariant (`LinkLayerBareIp.BareIpInv`) both hold the ordinary
notice limit to at most sixteen (`upward_notices_le`): `Link::new` sets it
from the configuration and no step changes it. The drain's router retry
writes one place past a full ring of `upward_notices` notices, which fits
the ring under that limit. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDifftest

/-- The link's invariant, on Ethernet or on a bare IP link. -/
def LinkInvOf (s : lm.State) : Prop :=
  (∃ c q, LinkLayerState.StateInv c s q) ∨ (∃ c q, LinkLayerBareIp.BareIpInv c s q)

/-- Every state the link's invariant holds of keeps the notice limit the
drain's router retry needs. -/
theorem upward_notices_le_of_inv {s : lm.State} (h : LinkInvOf s) :
    s.upward_notices.val ≤ s.owed_up.val.length := by
  rcases h with ⟨_, _, inv⟩ | ⟨_, _, inv⟩
  · exact inv.notice_places.room.notices
  · exact inv.enough_places.notices

/-- Every state the link's invariant holds of starts its search for a
router in turn at a place of the two-place Default Router List
(`router_next`; on a bare IP link it stays at zero), as the drain's router
retry needs. -/
theorem router_next_lt_of_inv {s : lm.State} (h : LinkInvOf s) :
    s.nd.router_next.val < 2 := by
  rcases h with ⟨_, _, inv⟩ | ⟨_, _, inv⟩
  · exact inv.router_next.2
  · rw [inv.router_next_zero]; decide

end StackDifftest
