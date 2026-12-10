import LinkWork.Loops.TableScans
import LinkWork.Loops.IndexScans

/-! # Work of table lookups

The storage laws bound the sizes of the slices returned by the caller's
arenas. The counted calls use those bounds. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_link.Counted.Link.broadcast4

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.first_empty.work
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
    Bounded (Link.first_empty memoryMemoryInst self) (1 + (1 + N)) := by
  unfold Link.first_empty
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hrows
  exact (Link.first_empty_loop_rounds_le rows 0#usize).mono (by have hn := hN rows hrows; scalar_tac)

theorem nd.Nd.first_empty.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref
      self.cache = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (nd.Nd.first_empty memoryMemoryInst self) (1 + (1 + N)) := by
  unfold nd.Nd.first_empty
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hrows
  exact (nd.Nd.first_empty_loop_rounds_le rows 0#usize).mono (by have hn := hN rows hrows; scalar_tac)

theorem nd.Nd.place.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (address : Std.U128) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref
      self.cache = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (nd.Nd.place memoryMemoryInst self address) (1 + (1 + N)) := by
  unfold nd.Nd.place
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hrows
  split
  · exact Bounded.pure_le _ _
  · exact (nd.Nd.place_loop_rounds_le address rows 0#usize).mono (by have hn := hN rows hrows; scalar_tac)

theorem nd.Nd.is_router.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (address : Std.U128) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref
      self.routers = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (nd.Nd.is_router memoryMemoryInst self address) (1 + (1 + N)) := by
  unfold nd.Nd.is_router
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hrows
  exact (nd.Nd.is_router_loop_rounds_le address rows 0#usize).mono (by have hn := hN rows hrows; scalar_tac)

end fictionet_layer_link.Counted
