import LinkWork.NeighbourCalls
import LinkWork.Loops.NeighbourWork
import LinkWork.Loops.UnheldSearch
import FictionetLayerLinkCounted.discovery_Link_remove_router_loop
import FictionetLayerLinkCounted.discovery_Link_apply6

/-! # Composition of IPv6 neighbour updates -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private noncomputable def victimWork : Nat :=
  1 + (2 + (10 + (1 + 8 * (3 + nd.place_rank.cost + nd.place_age.cost + nd.may_take.cost + 2))))

/-- Sum of the charged calls in the counted update body. The two remaining
    nonconstant subcalls are supplied separately. -/
noncomputable def apply6_bound (F G : Nat) : Nat :=
  5 + 98 + F + 10 + 4 + 5 + victimWork +
    2 * discovery.Link.give_up_place.cost + 3 * noteWork + 2 * 10 +
    8 * discovery.active_at.cost + 4 * discovery.same_reach.cost + 4 * G

theorem discovery.Link.apply6_work (self : ArrayLink) (now : U64) (address : U128)
    (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (F G : Nat)
    (failCost : ∀ l a, Bounded (discovery.Link.fail_resolution6 Mem l now a) F)
    (finishCost : ∀ l at_ place, Bounded (discovery.Link.finish_apply6 Mem l now at_ place) G) :
    Bounded (discovery.Link.apply6 Mem self now address after actions confirmed) (apply6_bound F G) := by
  have cacheLength : ∀ (a : Array nd.Neighbour6 8#usize) (rows : Slice nd.Neighbour6),
      Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref a = ok rows →
      (Slice.len rows).val ≤ 8 := by
    intro a rows run
    rw [mem_cache_ref] at run
    have e := Library.ok_inj run
    subst rows
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, a.property]
    scalar_tac
  have removeCost := discovery.Link.remove_router_configured_work
  have placeCost := nd.Nd.place_configured_work
  have lenCost := nd.Nd.cache_len_configured_work
  have claimCost := discovery.Link.claim_of_configured_work
  have victimCost : ∀ s claim, Bounded (nd.Nd.victim Mem s claim) victimWork :=
    nd.Nd.victim_configured_work
  have noteCost := discovery.Link.note_ns_evicted_work Mem
  have forgetCost := discovery.Link.forget6_configured_work
  have askedCost := unheld.Unheld.asked_work
  unfold discovery.Link.apply6 apply6_bound
  bound_walk
  bound_prep
  all_goals omega

theorem discovery.Link.timers_loop1_composed_work (self : ArrayLink) (now : U64) (at_ : Usize)
    (F G : Nat)
    (failCost : ∀ l a, Bounded (discovery.Link.fail_resolution6 Mem l now a) F)
    (finishCost : ∀ l at_ place, Bounded (discovery.Link.finish_apply6 Mem l now at_ place) G) :
    Bounded (discovery.Link.timers_loop1 Mem self now at_)
      (2 + (8 - at_.val) *
        (4 + (1 + (elapsed.cost + nd.nud_step.cost + apply6_bound F G)) +
          discovery.Link.configured_unsendable6_cost)) := by
  apply discovery.Link.timers_loop1_configured_source_work self now at_ _
  intro l address after actions
  exact discovery.Link.apply6_work l now address after actions discovery.Confirmed.No F G failCost finishCost

end fictionet_layer_link.Counted
