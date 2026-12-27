import FictionetLayerLinkCounted.Link_rearm_arp
import LinkWork.Capacity
import LinkWork.NextArp

/-! # Work of setting the ARP timer anew: the table is read for the next request, and for the first place that frees -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

/-- The work of `Link::rearm_arp` on a table of `N` places. -/
noncomputable def Link.rearmWork (N : Nat) : Nat :=
  1 + ((1 + (Link.neighbours_len.cost + N * (2 + pending.cost + Link.ready_at.cost))) +
    ((1 + (1 + N * (1 + pending.cost + spaced_from.cost + Link.ready_at.cost))) + Link.ask_at.cost))

theorem Link.rearm_arp.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {N : Nat}
    (hN : ∀ count, fictionet_layer_link.Link.neighbours_len memoryMemoryInst self =
      ok count → count.val ≤ N) :
    Bounded (Link.rearm_arp memoryMemoryInst self) (Link.rearmWork N) := by
  unfold Link.rearm_arp Link.rearmWork
  apply Bounded.bind_tick
  apply Bounded.bind (Link.next_arp.work memoryMemoryInst self hN)
  intro next
  apply Bounded.bind (Link.freed_at.work memoryMemoryInst { self with arp_due := next } (N := N) fun rows read =>
    hN _ (by unfold fictionet_layer_link.Link.neighbours_len; rw [read, Std.bind_ok]))
  intro freed
  bound_ite
  · exact Link.ask_at.bounded memoryMemoryInst { self with arp_due := next } freed
  · exact Bounded.pure_le _ _

end fictionet_layer_link.Counted
