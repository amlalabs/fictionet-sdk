import LinkWork.Loops.TimerWork
import LinkWork.SearchCalls
import LinkWork.ReportQuery
import LinkWork.Deadline
import LinkWork.NeighbourCalls
import LinkWork.Loops.UnheldSearch

/-! # Work of configured neighbour maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.assigned_source_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.assigned_source Mem self) (1 + (nd.Nd.owned.cost + 4)) := by
  apply nd.Nd.assigned_source.work (N := 4)
  exact owned_success_len_le self

theorem discovery.Link.forget6_configured_work (self : ArrayLink) (at_ : Usize) :
    Bounded (discovery.Link.forget6 Mem self at_) (3 + noteWork) := by
  have noteCost := discovery.Link.note_ns_evicted_work Mem
  unfold discovery.Link.forget6
  bound_done

noncomputable def discovery.Link.configured_unsendable6_cost : Nat :=
  15 + 2 * nd.Nd.owned.cost + discovery.Link.ns_ready.cost +
    discovery.Link.give_up_place.cost + noteWork

theorem discovery.Link.unsendable6_configured_work (self : ArrayLink) (now : U64) (place : Usize) :
    Bounded (discovery.Link.unsendable6 Mem self now place) discovery.Link.configured_unsendable6_cost := by
  have src := nd.Nd.assigned_source_configured_work self.nd
  have tent := nd.Nd.has_tentative.work (N := 4) Mem self.nd (owned_success_len_le self.nd)
  have forget := discovery.Link.forget6_configured_work
  unfold discovery.Link.unsendable6 discovery.Link.configured_unsendable6_cost
  rw [show 15 + 2 * nd.Nd.owned.cost + discovery.Link.ns_ready.cost +
      discovery.Link.give_up_place.cost + noteWork =
      1 + (1 + ((1 + (nd.Nd.owned.cost + 4)) +
        ((1 + (nd.Nd.owned.cost + 4)) +
          (discovery.Link.ns_ready.cost +
            (discovery.Link.give_up_place.cost + (3 + noteWork)))))) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro s _
  apply Bounded.bind_lift
  intro n _
  cases n.want_ns <;> simp only [Counted.c_pure_bind_value]
  all_goals
    apply Bounded.bind src
    intro i
    apply Bounded.bind tent
    intro b1
    bound_done_split

theorem discovery.Link.neighbour_timer_work (self : ArrayLink) (now : U64)
    (entry : nd.Neighbour6) (A : Nat)
    (applyCost : ∀ self address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.No) A)
    (forgets : 15 + noteWork ≤ A) :
    Bounded (discovery.Link.neighbour_timer Mem self now entry)
      (1 + (elapsed.cost + nd.nud_step.cost + A)) := by
  have cacheLength := cache_capacity
  have placeCost := nd.Nd.place_configured_work
  have lenCost := nd.Nd.cache_len_configured_work
  have forgetCost := discovery.Link.forget6_configured_work
  unfold discovery.Link.neighbour_timer
  bound_walk
  bound_prep
  all_goals omega

theorem discovery.Link.timers_loop1_configured_source_work
    (self : ArrayLink) (now : U64) (at_ : Usize) (A : Nat)
    (applyCost : ∀ self address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.No) A)
    (forgets : 15 + noteWork ≤ A) :
    Bounded (discovery.Link.timers_loop1 Mem self now at_)
      (2 + (8 - at_.val) *
        (4 + (1 + (elapsed.cost + nd.nud_step.cost + A)) +
          discovery.Link.configured_unsendable6_cost)) := by
  apply discovery.Link.timers_loop1_work self now at_ _ _
  · intro next entry
    exact discovery.Link.neighbour_timer_work next now entry A applyCost forgets
  · intro next place
    exact discovery.Link.unsendable6_configured_work next now place

end fictionet_layer_link.Counted
