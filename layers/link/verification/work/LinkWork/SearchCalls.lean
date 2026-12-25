import FictionetLayerLinkCounted.Link_failed4
import LinkWork.Loops.SearchMore
import LinkWork.Loops.TableScans
import LinkWork.Loops.NeighbourLookup

/-! # Work of further bounded table queries -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.failed4.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) (address : Std.U32) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref
      self.neighbours = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (Link.failed4 memoryMemoryInst self now address)
      (1 + ((1 + (1 + N)) + Link.neighbours_len.cost)) := by
  have place : Bounded (Link.failed4_place memoryMemoryInst self now address) (1 + (1 + N)) := by
    unfold Link.failed4_place
    apply Bounded.bind_tick
    apply Bounded.bind_storage
    intro rows read
    apply (Link.failed4_place_loop_rounds_le now address rows 0#usize).mono
    exact (Nat.sub_le _ _).trans (hN rows read)
  unfold Link.failed4
  apply Bounded.bind_tick
  apply Bounded.bind place
  intro index
  apply (Bounded.bind (K₂ := 0) (Link.neighbours_len.bounded memoryMemoryInst self))
  intro count
  exact Bounded.pure_le (decide (index < count)) 0

theorem nd.Nd.active_count.work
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
    Bounded (nd.Nd.active_count memoryMemoryInst self) (1 + (1 + N)) := by
  unfold nd.Nd.active_count
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hread
  have hlen := hN rows hread
  bound_done

theorem discovery.Link.router_place.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (router : Std.U128) {N : Nat}
    (hN : ∀ rows, memoryMemoryInst.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref
      self.nd.routers = ok rows → (Slice.len rows).val ≤ N) :
    Bounded (discovery.Link.router_place memoryMemoryInst self router) (1 + (1 + N)) := by
  unfold discovery.Link.router_place
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows hread
  have hlen := hN rows hread
  bound_done

theorem nd.Nd.assigned_source.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {N : Nat}
    (hN : ∀ rows, fictionet_layer_link.nd.Nd.owned memoryMemoryInst self =
      ok rows → (Slice.len rows).val ≤ N) :
    Bounded (nd.Nd.assigned_source memoryMemoryInst self) (1 + (nd.Nd.owned.cost + N)) := by
  unfold nd.Nd.assigned_source
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.owned.bounded memoryMemoryInst self)
  intro rows w hrun
  have native := (nd.Nd.owned.erase memoryMemoryInst self rows).mpr ⟨w, hrun⟩
  have hlen := hN rows native
  bound_done

theorem nd.Nd.listens.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (destination : Std.U128) {N : Nat}
    (hN : ∀ rows, fictionet_layer_link.nd.Nd.owned memoryMemoryInst self =
      ok rows → (Slice.len rows).val ≤ N) :
    Bounded (nd.Nd.listens memoryMemoryInst self destination) (1 + (nd.Nd.owned.cost + N * (1 + nd.solicited_node.cost))) := by
  unfold nd.Nd.listens
  apply Bounded.bind_tick
  split
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_dep (nd.Nd.owned.bounded memoryMemoryInst self)
    intro rows w hrun
    have native := (nd.Nd.owned.erase memoryMemoryInst self rows).mpr ⟨w, hrun⟩
    have hlen := hN rows native
    bound_done

end fictionet_layer_link.Counted
