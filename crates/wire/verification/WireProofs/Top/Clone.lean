module

public import CoreProofs.Lemmas.Copies
public import FictionetNetwork
import all FictionetNetwork.Groups.heap_Ranked
import all FictionetNetwork.Groups.lookup_Routing
import all FictionetNetwork.Groups.lookup_Routing_Insts_CoreCloneClone_clone
import all FictionetNetwork.Groups.setup_Config_Insts_CoreCloneClone_clone

public section

/-! # `clone` of the network

A clone of the network is the network itself: the same configuration, the
same packets with their due times, the same clock and counts. So the same
calls give the same results on both. This is proved for a memory whose own
`Clone` copies.

Not proved: that any memory in use is one. `Memory` keeps its rows, its
places and its times as `Option`s, and the clone of an `Option` is the
standard library's, which the translation has no body for.
-/

open Aeneas Aeneas.Std Result
open fictionet_network Machines.Storage

namespace RouterClone

theorem ranked_copies {O R S : Type} {o : core.clone.Clone O} {r : core.clone.Clone R}
    {s : core.clone.Clone S} (ho : Copies o) (hr : Copies r) (hs : Copies s) :
    Copies (heap.Ranked.Insts.CoreCloneClone o r s) := by
  intro x
  have ho := ho x.order
  have hr := hr x.rows
  have hs := hs x.times
  simp [heap.Ranked.Insts.CoreCloneClone.clone, ho, hr, hs, lift]

theorem routing_copies {R N : Type} {r : core.clone.Clone R} {n : core.clone.Clone N}
    (hr : Copies r) (hn : Copies n) : Copies (lookup.Routing.Insts.CoreCloneClone r n) := by
  intro x
  have hr := hr x.routes
  have h4 := hn x.v4
  have h6 := hn x.v6
  simp [lookup.Routing.Insts.CoreCloneClone.clone, hr, h4, h6, lift]

variable {M Packet Links Gateways Routes Nodes Rows Lanes Order Places Times : Type}
  (memory : Memory M Packet Links Gateways Routes Nodes Rows Lanes Order Places Times)

theorem config_copies {m : core.clone.Clone M} {l : core.clone.Clone Links}
    {g : core.clone.Clone Gateways} {r : core.clone.Clone Routes} {n : core.clone.Clone Nodes}
    (hl : Copies l) (hg : Copies g) (hr : Copies r) (hn : Copies n) :
    Copies (setup.Config.Insts.CoreCloneClone m memory l g r n) := by
  intro x
  have hl := hl x.links
  have hg := hg x.gateways
  have hr : lookup.Routing.Insts.CoreCloneClone.clone r n x.routing = ok x.routing :=
    routing_copies hr hn x.routing
  simp [setup.Config.Insts.CoreCloneClone.clone, hl, hg, hr, lift]

/-- A clone of the network is the network, on any memory whose own `Clone`
copies. -/
theorem network_copies {m : core.clone.Clone M} {l : core.clone.Clone Links}
    {g : core.clone.Clone Gateways} {r : core.clone.Clone Routes} {n : core.clone.Clone Nodes}
    {lanes : core.clone.Clone Lanes} {o : core.clone.Clone Order} {p : core.clone.Clone Places}
    {t : core.clone.Clone Times}
    (hl : Copies l) (hg : Copies g) (hr : Copies r) (hn : Copies n) (hlanes : Copies lanes)
    (ho : Copies o) (hp : Copies p) (ht : Copies t) :
    Copies (Network.Insts.CoreCloneClone memory
      (setup.Config.Insts.CoreCloneClone m memory l g r n) lanes o p t) := by
  intro x
  have hc : setup.Config.Insts.CoreCloneClone.clone m memory l g r n x.config = ok x.config :=
    config_copies memory (m := m) hl hg hr hn x.config
  have hlanes := hlanes x.lanes
  have hf : heap.Ranked.Insts.CoreCloneClone.clone o p t x.firsts = ok x.firsts :=
    ranked_copies ho hp ht x.firsts
  simp [Network.Insts.CoreCloneClone.clone, hc, hlanes, hf]

end RouterClone
