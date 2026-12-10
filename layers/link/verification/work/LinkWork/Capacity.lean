import LinkWork.Loops.SearchMore
import LinkWork.Loops.Select
import LinkWork.Loops.Finite
import LinkWork.Loops.CapacityFold

/-! # Work of scans bounded by configured storage sizes -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.first_free.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) {N : Nat}
    (hN : ∀ count, fictionet_layer_link.Link.neighbours_len memoryMemoryInst self =
      ok count → count.val ≤ N) :
    Bounded (Link.first_free memoryMemoryInst self now) (1 + (Link.neighbours_len.cost + N * (1 + Link.free.cost))) := by
  unfold Link.first_free
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.neighbours_len.bounded memoryMemoryInst self)
  intro count w hrun
  have native := (Link.neighbours_len.erase memoryMemoryInst self count).mpr ⟨w, hrun⟩
  have hcount := hN count native
  bound_done

theorem Link.next_arp.work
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
    Bounded (Link.next_arp memoryMemoryInst self) (1 + (Link.neighbours_len.cost + N * (2 + spaced_from.cost + Link.ready_at.cost))) := by
  unfold Link.next_arp
  apply Bounded.bind_tick
  split
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_dep (Link.neighbours_len.bounded memoryMemoryInst self)
    intro count w hrun
    have native := (Link.neighbours_len.erase memoryMemoryInst self count).mpr ⟨w, hrun⟩
    have hcount := hN count native
    bound_done

theorem Link.wanted.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) {N : Nat}
    (hN : ∀ count, fictionet_layer_link.Link.neighbours_len memoryMemoryInst self =
      ok count → count.val ≤ N) :
    Bounded (Link.wanted memoryMemoryInst self now) (1 + (Link.neighbours_len.cost + N * (2 + spaced.cost))) := by
  unfold Link.wanted
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.neighbours_len.bounded memoryMemoryInst self)
  intro count w hrun
  have native := (Link.neighbours_len.erase memoryMemoryInst self count).mpr ⟨w, hrun⟩
  have hcount := hN count native
  bound_done

theorem Link.oldest_of.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) (origin : Origin) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref
      self.neighbours = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (Link.oldest_of memoryMemoryInst self now origin) (1 + (1 + N * (1 + same_origin.cost + spaced.cost))) := by
  unfold Link.oldest_of
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hread
  have hlen := hN rows hread
  bound_done

theorem Link.freed_at.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref
      self.neighbours = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (Link.freed_at memoryMemoryInst self) (1 + (1 + N * (1 + spaced_from.cost + Link.ready_at.cost))) := by
  unfold Link.freed_at
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hread
  have hlen := hN rows hread
  bound_done

end fictionet_layer_link.Counted

counted_work fictionet_layer_link.Counted.Link.trim_neighbours
