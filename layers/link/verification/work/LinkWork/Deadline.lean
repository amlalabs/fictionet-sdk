import LinkWork.Loops.DueFold

/-! # Work of the deadline query

Each arena gives a bounded slice; the three folds read these lengths. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.next_due.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {O N R : Nat}
    (hO : ∀ owned, fictionet_layer_link.nd.Nd.owned memoryMemoryInst self.nd = ok owned →
      (Slice.len owned).val ≤ O)
    (hN : ∀ cache, memoryMemoryInst.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref
      self.nd.cache = ok cache → (Slice.len cache).val ≤ N)
    (hR : ∀ routers, memoryMemoryInst.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref
      self.nd.routers = ok routers → (Slice.len routers).val ≤ R) :
    Bounded (discovery.Link.next_due memoryMemoryInst self)
      (1 + (nd.Nd.owned.cost + (O + 2 +
        N * (1 + discovery.Link.ns_ready_at.cost + discovery.active_at.cost) + R))) := by
  unfold discovery.Link.next_due
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.owned.bounded memoryMemoryInst self.nd)
  intro owned c hrun
  have native := (nd.Nd.owned.erase memoryMemoryInst self.nd owned).mpr ⟨c, hrun⟩
  have hlen := hO owned native
  bound_done

end fictionet_layer_link.Counted
