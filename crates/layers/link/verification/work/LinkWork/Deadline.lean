import LinkWork.Loops.DueFold
import LinkWork.SearchCalls
import LinkWork.Loops.TableScans

/-! # Work of the deadline query

Each arena gives a bounded slice; the three folds read these lengths. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.has_tentative.work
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
    Bounded (nd.Nd.has_tentative memoryMemoryInst self) (1 + (nd.Nd.owned.cost + N)) := by
  unfold nd.Nd.has_tentative
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.owned.bounded memoryMemoryInst self)
  intro rows w hrun
  have native := (nd.Nd.owned.erase memoryMemoryInst self rows).mpr ⟨w, hrun⟩
  have hlen := hN rows native
  bound_done

theorem discovery.Link.unsendable_tentative_at.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (n : nd.Neighbour6) :
    Bounded (discovery.Link.unsendable_tentative_at memoryMemoryInst self n)
      (1 + discovery.unsendable_wait.cost + discovery.unsendable_base.cost +
        discovery.Link.ns_ready_at.cost) := by
  unfold discovery.Link.unsendable_tentative_at
  bound_done

theorem discovery.Link.ns_due.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (n : nd.Neighbour6) {O : Nat}
    (hO : ∀ owned, fictionet_layer_link.nd.Nd.owned memoryMemoryInst self.nd = ok owned →
      (Slice.len owned).val ≤ O) :
    Bounded (discovery.Link.ns_due memoryMemoryInst self n)
      (4 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
        discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
        discovery.active_at.cost) := by
  have src := nd.Nd.assigned_source.work memoryMemoryInst self.nd hO
  have tent := nd.Nd.has_tentative.work memoryMemoryInst self.nd hO
  have wait := discovery.Link.unsendable_tentative_at.work memoryMemoryInst self n
  unfold discovery.Link.ns_due
  bound_done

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
        N * (5 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
          discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
          discovery.active_at.cost) + R))) := by
  have nsDue : ∀ (l : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
      Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp) (n : nd.Neighbour6),
      l.nd = self.nd →
      Bounded (discovery.Link.ns_due memoryMemoryInst l n)
        (4 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
          discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
          discovery.active_at.cost) :=
    fun l n hnd => discovery.Link.ns_due.work memoryMemoryInst l n (by rw [hnd]; exact hO)
  unfold discovery.Link.next_due
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.owned.bounded memoryMemoryInst self.nd)
  intro owned c hrun
  have native := (nd.Nd.owned.erase memoryMemoryInst self.nd owned).mpr ⟨c, hrun⟩
  have hlen := hO owned native
  have loop1 := fun due cache (hc : memoryMemoryInst.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref
      self.nd.cache = ok cache) =>
    (discovery.Link.next_due_loop1_rounds_le memoryMemoryInst
      self.medium self.receive_limit self.device_mtu self.address self.addresses
      self.addresses_len self.ipv4_broadcasts self.broadcasts_capacity self.broadcasts_len
      self.neighbours self.neighbours_used self.neighbour_hint self.keep_ms self.unreachable_ms self.nd.own self.nd.own_len self.nd.cache self.nd.routers
      self.nd.base_reachable_ms self.nd.reachable_ms self.nd.retrans_ms self.nd.cur_hop_limit
      self.nd.link_mtu self.nd.dad_transmits self.nd.solicitations self.nd.solicit_at
      self.nd.random self.nd.nonces self.nd.generation self.nd.router_told self.nd.router_next
      self.nd.dests self.nd.enabled self.nd.enabled_at self.nd.rs_delay self.nd.last_rs
      self.nd.ns_unheld self.nd.dest_next self.owed self.owed_start self.owed_len self.owed_up
      self.owed_up_start self.owed_up_len self.upward_notices self.now self.due self.arp_due
      self.deferred self.last_deferral self.prior_deferral due cache 0#usize nsDue).mono
      (show ((Slice.len cache).val - (0#usize).val) *
          (1 + (4 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
            discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
            discovery.active_at.cost)) ≤
          N * (5 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
            discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
            discovery.active_at.cost) by
        rw [show 1 + (4 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
            discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
            discovery.active_at.cost) =
          5 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
            discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
            discovery.active_at.cost by omega]
        exact Nat.mul_le_mul_right _ (by have := hN cache hc; scalar_tac))
  have loop0 : Bounded (discovery.Link.next_due_loop0 self.nd.solicit_at owned 0#usize) O :=
    (discovery.Link.next_due_loop0_rounds_le self.nd.solicit_at owned 0#usize).mono (by scalar_tac)
  rw [show O + 2 +
      N * (5 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
        discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
        discovery.active_at.cost) + R =
      O + (1 + (N * (5 + 2 * nd.Nd.owned.cost + 2 * O + discovery.unsendable_wait.cost +
        discovery.unsendable_base.cost + discovery.Link.ns_ready_at.cost +
        discovery.active_at.cost) +
        (1 + R))) by omega]
  apply Bounded.bind loop0
  intro due
  apply Bounded.bind_storage
  intro cache hc
  apply Bounded.bind (loop1 due cache hc)
  intro due1
  apply Bounded.bind_storage
  intro routers hr
  exact (discovery.Link.next_due_loop2_rounds_le due1 routers 0#usize).mono (by have := hR routers hr; scalar_tac)

end fictionet_layer_link.Counted
