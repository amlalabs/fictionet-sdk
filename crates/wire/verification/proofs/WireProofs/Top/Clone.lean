module

public import CoreProofs.Lemmas.Copies
public import FictionetWire
import all FictionetWire.Groups.Network_Insts_CoreCloneClone_clone
import all FictionetWire.Groups.lookup_Routing
import all FictionetWire.Groups.lookup_Routing_Insts_CoreCloneClone

public section

/-! # `clone` of the network

A clone of the network is the network itself: the same links and routes, the
same packets with their due times, the same clock and counts. So the same
calls give the same results on both. This is proved for a memory whose own
`Clone` copies.

Not proved: that any memory in use is one. A link keeps its rows as
`Option`s, and the clone of an `Option` is the standard library's, which the
translation has no body for.
-/

open Aeneas Aeneas.Std Result
open fictionet_wire Machines.Storage

namespace RouterClone

theorem routing_copies {R V4 V6 : Type} {r : core.clone.Clone R} {v4 : core.clone.Clone V4}
    {v6 : core.clone.Clone V6} (hr : Copies r) (h4 : Copies v4) (h6 : Copies v6) :
    Copies (lookup.Routing.Insts.CoreCloneClone r v4 v6) := by
  intro x
  have hr := hr x.routes
  have h4 := h4 x.v4
  have h6 := h6 x.v6
  simp [lookup.Routing.Insts.CoreCloneClone.clone, hr, h4, h6, lift]

/-- A clone of the network is the network, on any memory whose own `Clone`
copies. -/
theorem network_copies {M Packet Rows Links Routes V4 V6 : Type}
    (memory : Memory M Packet Rows Links Routes V4 V6) {l : core.clone.Clone Links}
    {r : core.clone.Clone Routes} {v4 : core.clone.Clone V4} {v6 : core.clone.Clone V6}
    (hl : Copies l) (hr : Copies r) (h4 : Copies v4) (h6 : Copies v6) :
    Copies (Network.Insts.CoreCloneClone memory l r v4 v6) := by
  intro x
  have hl := hl x.links
  have hrouting : lookup.Routing.Insts.CoreCloneClone.clone r v4 v6 x.routing = ok x.routing :=
    routing_copies hr h4 h6 x.routing
  simp [Network.Insts.CoreCloneClone.clone, hl, hrouting]

end RouterClone
