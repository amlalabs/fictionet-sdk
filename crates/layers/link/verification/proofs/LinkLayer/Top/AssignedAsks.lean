import LinkLayer.Inv.State.Awaits
import LinkLayer.Top.CacheSteps
import LinkLayer.Top.EthernetAt
import LinkLayer.Top.StateReads

/-! # Link can ask for a neighbor from an assigned address -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerNdCore LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **A host with an assigned unicast IPv6 address has one to ask from.** -/
theorem EthernetAt.assigned_asks {link : lm.State} (eth : EthernetAt link) {own : nd.Own}
    (given : own ∈ LinkLayerForm.givenOwn link) (assigned : own.state = .Assigned)
    (unicast : own.anycast = false) : ¬ NoneAsks link.nd := by
  intro none_
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have source := Library.ok_inj ((assigned_source_eq link.nd inv.own_len_le).symm.trans none_.source)
  have := (sourceIn_eq_zero inv.own_used).mp source own given
  simp [isAssigned, assigned, unicast] at this

end LinkLayerTop
