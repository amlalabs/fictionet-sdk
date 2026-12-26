import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Top.Broadcasts.Idle
import Library

/-! # Link's IPv6 resolution query leaves the link alone and ignores the ARP table -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- Querying an in-progress IPv6 resolution leaves the link unchanged. -/
theorem resolving_v6_same {s s' : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {answer : Option U128}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
      ok (answer, s')) :
    s' = s := by
  obtain ⟨_, read, _⟩ := LinkEffect.resolving_v6_read s request
  exact (Library.ok_pair_inj (run.symm.trans read)).2

/-- Two links differing only in their ARP table answer `resolving_v6` alike and stay unchanged. -/
theorem resolving_v6_same_but_neighbours {a b a' : ArrayLink}
    {request : fictionet_interface_packets.Frame U32} {answer : Option U128}
    (same : SameButNeighbours a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem a request =
      ok (answer, a')) :
    a' = a ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem b request =
        ok (answer, b) := by
  have stay : a' = a := resolving_v6_same ran
  subst stay
  exact ⟨rfl, LinkEffect.resolving_v6_of_nd_eq (congrArg (·.nd) same) request ran⟩

#print axioms resolving_v6_same
#print axioms resolving_v6_same_but_neighbours

end LinkLayerTop
