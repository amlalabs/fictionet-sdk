import StackProofs.Top.Glue.PollBareIpArpTableBase

/-! # The small parts of the IPv6 calls read no ARP table

See `PollBareIpArpTableBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ArpTable

/-- `discovery.Link.claim_of` on the link: it reads no ARP table. -/
def claimOfN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U128) (solicit : nd.Solicit) : Result (nd.Claim) :=
  discovery.Link.claim_of mem self address solicit

/-- `discovery.Link.claim_of` reads no ARP table. -/
theorem claimOf_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (address : U128) (solicit : nd.Solicit) :
    discovery.Link.claim_of mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address solicit = claimOfN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address solicit := by
  unfold claimOfN
  table_free [discovery.Link.claim_of]

/-- `Link.schedule` with an empty ARP table in what it returns. -/
def scheduleN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) («at» : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.schedule mem self «at» >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `Link.schedule` does not read the ARP table and returns the one it got. -/
theorem schedule_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) («at» : U64) :
    Link.schedule mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) «at» = (scheduleN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) «at» >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold scheduleN
  table_free [Link.schedule]

/-- `discovery.Link.ns_ready_at` on the link: it reads no ARP table. -/
def nsReadyAtN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (ns_spaced_from : When) : Result (U64) :=
  discovery.Link.ns_ready_at mem self ns_spaced_from

/-- `discovery.Link.ns_ready_at` reads no ARP table. -/
theorem nsReadyAt_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (ns_spaced_from : When) :
    discovery.Link.ns_ready_at mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) ns_spaced_from = nsReadyAtN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) ns_spaced_from := by
  unfold nsReadyAtN
  table_free [discovery.Link.ns_ready_at]

/-- `Link.deferred_before` on the link: it reads no ARP table. -/
def deferredBeforeN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Bool) :=
  Link.deferred_before mem self now

/-- `Link.deferred_before` reads no ARP table. -/
theorem deferredBefore_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (now : U64) :
    Link.deferred_before mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = deferredBeforeN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold deferredBeforeN
  table_free [Link.deferred_before]

/-- `Link.up_capacity` on the link: it reads no ARP table. -/
def upCapacityN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)  : Result (Usize) :=
  Link.up_capacity mem self

/-- `Link.up_capacity` reads no ARP table. -/
theorem upCapacity_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When)  :
    Link.up_capacity mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  = upCapacityN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  := by
  unfold upCapacityN
  table_free [Link.up_capacity]

/-- `Link.queue_up` with an empty ARP table in what it returns. -/
def queueUpN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) (limit : Usize) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.queue_up mem self item limit >>= fun r => ok (tableSnd default 0#usize NeighbourHint.EMPTY r)

/-- `Link.queue_up` does not read the ARP table and returns the one it got. -/
theorem queueUp_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (item : OwedUp) (limit : Usize) :
    Link.queue_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) item limit = (queueUpN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) item limit >>= fun r => ok (tableSnd f9 f10 f11 r)) := by
  unfold queueUpN
  table_free [upCapacity_table, Link.queue_up]

/-- `Link.owe_up` with an empty ARP table in what it returns. -/
def oweUpN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.owe_up mem self item >>= fun r => ok (tableSnd default 0#usize NeighbourHint.EMPTY r)

/-- `Link.owe_up` does not read the ARP table and returns the one it got. -/
theorem oweUp_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (item : OwedUp) :
    Link.owe_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) item = (oweUpN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) item >>= fun r => ok (tableSnd f9 f10 f11 r)) := by
  unfold oweUpN
  table_free [queueUp_table, Link.owe_up]

/-- Router changes keep the receive limit, including when they queue
new parameters for the upper layer. -/
theorem routers_changed_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N]
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)
    (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (count : U64) :
    discovery.Link.routers_changed mem (withTable f9 f10 f11 self) count =
      (discovery.Link.routers_changed mem (withTable default 0#usize NeighbourHint.EMPTY self) count >>= fun r => ok (withTable f9 f10 f11 r)) := by
  cases self
  table_free [discovery.Link.routers_changed, discovery.Link.owe_parameters,
    discovery.Link.parameters, Link.owe_up, queueUp_table]

/-- `discovery.Link.remove_router` with an empty ARP table in what it returns. -/
def removeRouterN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (router : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.remove_router mem self router >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.remove_router` does not read the ARP table and returns the one it got. -/
theorem removeRouter_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (router : U128) :
    discovery.Link.remove_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) router = (removeRouterN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) router >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold removeRouterN
  table_free [discovery.Link.remove_router, discovery.Link.routers_changed,
    discovery.Link.owe_parameters, discovery.Link.parameters, Link.owe_up, queueUp_table]

/-- `discovery.Link.pass_router` with an empty ARP table in what it returns. -/
def passRouterN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (router : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.pass_router mem self router >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.pass_router` does not read the ARP table and returns the one it got. -/
theorem passRouter_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (router : U128) :
    discovery.Link.pass_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) router = (passRouterN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) router >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold passRouterN
  table_free [discovery.Link.pass_router, discovery.Link.router_place, discovery.Link.routers_changed,
    discovery.Link.owe_parameters, discovery.Link.parameters, Link.owe_up, queueUp_table]

/-- `discovery.Link.give_up_place` with an empty ARP table in what it returns. -/
def giveUpPlaceN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (evicted : nd.Neighbour6) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.give_up_place mem self evicted >>= fun r => ok (tableSnd default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.give_up_place` does not read the ARP table and returns the one it got. -/
theorem giveUpPlace_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (evicted : nd.Neighbour6) :
    discovery.Link.give_up_place mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) evicted = (giveUpPlaceN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) evicted >>= fun r => ok (tableSnd f9 f10 f11 r)) := by
  unfold giveUpPlaceN
  table_free [upCapacity_table, queueUp_table, discovery.Link.give_up_place]

/-- `discovery.Link.note_ns_evicted` with an empty ARP table in what it returns. -/
def noteNsEvictedN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (ns_spaced_from : When) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.note_ns_evicted mem self ns_spaced_from >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.note_ns_evicted` does not read the ARP table and returns the one it got. -/
theorem noteNsEvicted_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (ns_spaced_from : When) :
    discovery.Link.note_ns_evicted mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) ns_spaced_from = (noteNsEvictedN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) ns_spaced_from >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold noteNsEvictedN
  table_free [discovery.Link.note_ns_evicted]

end StackGlue.Poll.ArpTable
