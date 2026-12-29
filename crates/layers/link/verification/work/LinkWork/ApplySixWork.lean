import RfcFormLinkCalls.Memory
import LinkWork.NeighbourCalls
import LinkWork.Loops.NeighbourWork
import LinkWork.Loops.UnheldSearch
import FictionetLayerLinkCounted.discovery_Link_remove_router_loop
import FictionetLayerLinkCounted.discovery_Link_apply6

/-! # Composition of IPv6 neighbour updates -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Sum of the charged calls in the counted update body with `P` places in the Neighbor Cache. The two remaining
    nonconstant subcalls are supplied separately. -/
noncomputable def apply6_bound (P F G : Nat) : Nat :=
  5 + (14 + routersChangedWork P) + F + (2 + P) + 4 + 5 + victimWork P +
    2 * discovery.Link.give_up_place.cost + 3 * noteWork + 2 * 10 +
    8 * discovery.active_at.cost + 4 * discovery.same_reach.cost + 4 * G

theorem discovery.Link.apply6_work (self : lm.State) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (P F G : Nat) (places : self.nd.cache.val.length = P)
    (failCost : ∀ (l : lm.State) a, l.nd.cache.val.length = P →
      Bounded (discovery.Link.fail_resolution6 lm.mem l now a) F)
    (finishCost : ∀ l at_ place, Bounded (discovery.Link.finish_apply6 lm.mem l now at_ place) G) :
    Bounded (discovery.Link.apply6 lm.mem self now address after actions confirmed) (apply6_bound P F G) := by
  have removeCost := discovery.Link.remove_router_configured_work self
  rw [places] at removeCost
  have removed : ∀ (b : Bool) (l : lm.State) c,
      (if b = true then discovery.Link.remove_router lm.mem self address else C.pure self).run = ok (l, c) →
      l.nd.cache.val.length = P := by
    intro b l c run
    split at run
    · exact (discovery.Link.remove_router_places run).trans places
    · rw [(Counted.run_pure_value_ok run).1]; exact places
  have cacheLength : ∀ (b : Bool) (l : lm.State) c,
      (if b = true then discovery.Link.remove_router lm.mem self address else C.pure self).run = ok (l, c) →
      ∀ rows, lm.mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref l.nd.cache = ok rows →
        (Slice.len rows).val ≤ P :=
    fun b l c run rows read => (cache_capacity l.nd rows read).trans_eq (removed b l c run)
  have lenCost := nd.Nd.cache_len_configured_work (lm := lm)
  have claimCost := discovery.Link.claim_of_configured_work (lm := lm)
  have victimCost : ∀ (n : lm.NdState) claim, n.cache.val.length = P → Bounded (nd.Nd.victim lm.mem n claim) (victimWork P) :=
    fun n claim places => places ▸ nd.Nd.victim_configured_work n claim
  have noteCost := discovery.Link.note_ns_evicted_work lm.mem
  have forgetCost := discovery.Link.forget6_configured_work (lm := lm)
  have askedCost := unheld.Unheld.asked_work
  unfold discovery.Link.apply6 apply6_bound
  bound_walk
  bound_prep
  all_goals omega

theorem discovery.Link.timers_loop1_composed_work (self : lm.State) (now : U64) (at_ : Usize)
    (P F G : Nat) (places : self.nd.cache.val.length = P)
    (failCost : ∀ (l : lm.State) a, l.nd.cache.val.length = P →
      Bounded (discovery.Link.fail_resolution6 lm.mem l now a) F)
    (finishCost : ∀ l at_ place, Bounded (discovery.Link.finish_apply6 lm.mem l now at_ place) G) :
    Bounded (discovery.Link.timers_loop1 lm.mem self now at_)
      (2 + (P - at_.val) *
        (4 + (1 + (elapsed.cost + nd.nud_step.cost + apply6_bound P F G)) +
          discovery.Link.configured_unsendable6_cost)) := by
  apply discovery.Link.timers_loop1_configured_source_work self now at_ P _ places
  · intro l address after actions places
    exact discovery.Link.apply6_work l now address after actions discovery.Confirmed.No P F G places failCost finishCost
  · unfold apply6_bound
    omega

end fictionet_layer_link.Counted
