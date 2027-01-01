import StackProofs.Acceptance.OnMemory
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.BareIp.Def

/-! # The link's state invariant, on either medium -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDifftest

/-- The link's invariant, on Ethernet or on a bare IP link. -/
def LinkInvOf (s : lm.State) : Prop :=
  (∃ c q, LinkLayerState.StateInv c s q) ∨ (∃ c q, LinkLayerBareIp.BareIpInv c s q)

end StackDifftest
