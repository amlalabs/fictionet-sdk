import FictionetLayerLinkCounted.nd_Nd_reachable_router_loop
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Composition of the router table query work -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.reachable_router_loop_work (self : ArrayNd) (limit at_ : Usize)
    (queryWork : Nat)
    (queryCost : ∀ address, Bounded (nd.Nd.resolved Mem self address) queryWork) :
    Bounded (nd.Nd.reachable_router_loop Mem self limit at_)
      ((limit.val - at_.val) * (2 + queryWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [nd.Nd.reachable_router_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : Bounded (nd.Nd.reachable_router_loop Mem self limit nxt)
          ((limit.val - nxt.val) * (2 + queryWork)) := ih _ (by scalar_tac) nxt rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

end fictionet_layer_link.Counted
