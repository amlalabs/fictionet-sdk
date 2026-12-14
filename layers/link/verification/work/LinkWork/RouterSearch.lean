import FictionetLayerLinkCounted.nd_Nd_place_loop
import FictionetLayerLinkCounted.nd_Nd_any_router_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of router and cache lookup traversals -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.place_loop_rounds_le (address : U128) (cache : Slice nd.Neighbour6) (at_ : Usize) :
    Bounded (nd.Nd.place_loop address cache at_) ((Slice.len cache).val - at_.val) := by
  generalize hk : (Slice.len cache).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.place_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len cache) (by scalar_tac)
      have IH : Bounded (nd.Nd.place_loop address cache nxt) ((Slice.len cache).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.any_router_loop_rounds_le (i : Usize) (routers : Slice nd.Router6) (count : Usize)
    (step : Usize) :
    Bounded (nd.Nd.any_router_loop i routers count step) (count.val - step.val) := by
  generalize hk : count.val - step.val = k
  induction k using Nat.strong_induction_on generalizing step with
  | _ k ih =>
    subst hk
    rw [nd.Nd.any_router_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next step count (by scalar_tac)
      have IH : Bounded (nd.Nd.any_router_loop i routers count nxt) (count.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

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

end fictionet_layer_link.Counted
