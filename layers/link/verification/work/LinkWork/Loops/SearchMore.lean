import FictionetLayerLinkCounted.discovery_Link_router_place_loop
import FictionetLayerLinkCounted.discovery_Link_router_victim_loop
import FictionetLayerLinkCounted.Link_failed4_place_loop
import FictionetLayerLinkCounted.nd_Nd_listens_loop
import FictionetLayerLinkCounted.Link_held
import CoreProofs.Lemmas.Loop.For
import FictionetLayerLinkCounted.Link_first_free_loop
import FictionetLayerLinkCounted.Link_free

/-! # Bounds of further finite table searches -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.router_place_loop_rounds_le
  (router : Std.U128) (routers : Slice nd.Router6) («at» : Std.Usize) :
    Bounded (discovery.Link.router_place_loop router routers «at») ((Slice.len routers).val - «at».val) := by
  generalize hk : (Slice.len routers).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [discovery.Link.router_place_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len routers) (by scalar_tac)
      have IH : Bounded (discovery.Link.router_place_loop router routers next)
          ((Slice.len routers).val - next.val) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.router_victim_loop_rounds_le
  (now : Std.U64) (routers : Slice nd.Router6) (r : Std.Usize) :
    Bounded (discovery.Link.router_victim_loop now routers r) (((Slice.len routers).val - r.val) * (1 + elapsed.cost)) := by
  generalize hk : (Slice.len routers).val - r.val = k
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    subst hk
    rw [discovery.Link.router_victim_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next r (Slice.len routers) (by scalar_tac)
      have IH : Bounded (discovery.Link.router_victim_loop now routers next)
          (((Slice.len routers).val - next.val) * (1 + elapsed.cost)) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.failed4_place_loop_rounds_le
  (now : Std.U64) (address : Std.U32) (neighbours : Slice Neighbour)
  («at» : Std.Usize) :
    Bounded (Link.failed4_place_loop now address neighbours «at») ((Slice.len neighbours).val - «at».val) := by
  generalize hk : (Slice.len neighbours).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [Link.failed4_place_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len neighbours) (by scalar_tac)
      have IH : Bounded (Link.failed4_place_loop now address neighbours next)
          ((Slice.len neighbours).val - next.val) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem nd.Nd.listens_loop_rounds_le
  (destination : Std.U128) (owned : Slice nd.Own) («at» : Std.Usize) :
    Bounded (nd.Nd.listens_loop destination owned «at») (((Slice.len owned).val - «at».val) * (1 + nd.solicited_node.cost)) := by
  generalize hk : (Slice.len owned).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [nd.Nd.listens_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len owned) (by scalar_tac)
      have IH : Bounded (nd.Nd.listens_loop destination owned next)
          (((Slice.len owned).val - next.val) * (1 + nd.solicited_node.cost)) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.first_free_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Link.first_free_loop memoryMemoryInst self now count «at») ((count.val - «at».val) * (1 + Link.free.cost)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [Link.first_free_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : Bounded (Link.first_free_loop memoryMemoryInst self now count next)
          ((count.val - next.val) * (1 + Link.free.cost)) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
