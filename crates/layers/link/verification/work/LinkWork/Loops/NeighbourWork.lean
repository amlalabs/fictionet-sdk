import RfcFormLinkCalls.Memory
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

variable {lm : _root_.Link.Calls.LinkMemory}

theorem nd.Nd.assigned_source_configured_work (self : lm.NdState) :
    Bounded (nd.Nd.assigned_source lm.mem self) (1 + (nd.Nd.owned.cost + 4)) := by
  apply nd.Nd.assigned_source.work (N := 4)
  exact owned_success_len_le self

theorem discovery.Link.forget6_configured_work (self : lm.State) (at_ : Usize) :
    Bounded (discovery.Link.forget6 lm.mem self at_) (3 + noteWork) := by
  have noteCost := discovery.Link.note_ns_evicted_work lm.mem
  unfold discovery.Link.forget6
  bound_done

noncomputable def discovery.Link.configured_unsendable6_cost : Nat :=
  15 + 2 * nd.Nd.owned.cost + discovery.unsendable_wait.cost + discovery.unsendable_base.cost +
    elapsed.cost + discovery.Link.ns_ready.cost + discovery.Link.no_source_place.cost + noteWork

theorem discovery.Link.unsendable6_configured_work (self : lm.State) (now : U64) (place : Usize) :
    Bounded (discovery.Link.unsendable6 lm.mem self now place) discovery.Link.configured_unsendable6_cost := by
  have src := nd.Nd.assigned_source_configured_work self.nd
  have tent := nd.Nd.has_tentative.work (N := 4) lm.mem self.nd (owned_success_len_le self.nd)
  have forget := discovery.Link.forget6_configured_work (lm := lm)
  unfold discovery.Link.unsendable6 discovery.Link.configured_unsendable6_cost
  rw [show 15 + 2 * nd.Nd.owned.cost + discovery.unsendable_wait.cost + discovery.unsendable_base.cost +
      elapsed.cost + discovery.Link.ns_ready.cost + discovery.Link.no_source_place.cost + noteWork =
      1 + (1 + (discovery.unsendable_wait.cost +
        ((1 + (nd.Nd.owned.cost + 4)) +
          ((discovery.unsendable_base.cost + elapsed.cost + discovery.Link.ns_ready.cost) +
            ((1 + (nd.Nd.owned.cost + 4)) +
              (discovery.Link.no_source_place.cost + (3 + noteWork))))))) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro s _
  apply Bounded.bind_lift
  intro n _
  apply Bounded.bind (discovery.unsendable_wait.bounded self.nd.retrans_ms)
  intro wait
  apply Bounded.bind tent
  intro b
  apply Bounded.bind (K₁ := discovery.unsendable_base.cost + (elapsed.cost + discovery.Link.ns_ready.cost))
    (by
      cases b with
      | true =>
        simp only [↓reduceIte]
        apply Bounded.bind (discovery.unsendable_base.bounded n)
        intro i
        apply Bounded.bind (elapsed.bounded now i wait)
        intro b1
        rw [← Nat.add_zero discovery.Link.ns_ready.cost]
        apply Bounded.bind (discovery.Link.ns_ready.bounded lm.mem self n.ns_spaced_from now)
        intro b2
        exact Bounded.pure _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (discovery.Link.ns_ready.bounded lm.mem self n.ns_spaced_from now).mono (by omega))
  intro due
  cases n.want_ns <;> simp only [Counted.c_pure_bind_value]
  all_goals
    apply Bounded.bind src
    intro i
    bound_done_split

theorem discovery.Link.neighbour_timer_work (self : lm.State) (now : U64)
    (entry : nd.Neighbour6) (P A : Nat) (places : self.nd.cache.val.length = P)
    (applyCost : ∀ (self : lm.State) address after actions, self.nd.cache.val.length = P → Bounded
      (discovery.Link.apply6 lm.mem self now address after actions discovery.Confirmed.No) A)
    (forgets : 7 + P + noteWork ≤ A) :
    Bounded (discovery.Link.neighbour_timer lm.mem self now entry)
      (1 + (elapsed.cost + nd.nud_step.cost + A)) := by
  have cacheLength := cache_capacity self.nd
  rw [places] at cacheLength
  have lenCost := nd.Nd.cache_len_configured_work (lm := lm)
  have forgetCost := discovery.Link.forget6_configured_work (lm := lm)
  unfold discovery.Link.neighbour_timer
  bound_walk
  bound_prep
  all_goals omega

theorem discovery.Link.timers_loop1_configured_source_work
    (self : lm.State) (now : U64) (at_ : Usize) (P A : Nat) (places : self.nd.cache.val.length = P)
    (applyCost : ∀ (self : lm.State) address after actions, self.nd.cache.val.length = P → Bounded
      (discovery.Link.apply6 lm.mem self now address after actions discovery.Confirmed.No) A)
    (forgets : 7 + P + noteWork ≤ A) :
    Bounded (discovery.Link.timers_loop1 lm.mem self now at_)
      (2 + (P - at_.val) *
        (4 + (1 + (elapsed.cost + nd.nud_step.cost + A)) +
          discovery.Link.configured_unsendable6_cost)) := by
  apply discovery.Link.timers_loop1_work self now at_ P _ _ places
  · intro next entry places
    exact discovery.Link.neighbour_timer_work next now entry P A places applyCost forgets
  · intro next place
    exact discovery.Link.unsendable6_configured_work next now place

end fictionet_layer_link.Counted
