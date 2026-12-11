import LinkWork.Loops.TimerWork
import LinkWork.SearchCalls
import LinkWork.ReportQuery

/-! # Work of configured neighbour maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.assigned_source_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.assigned_source Mem self) (1 + (nd.Nd.owned.cost + 4)) := by
  apply nd.Nd.assigned_source.work (N := 4)
  exact owned_success_len_le self

theorem discovery.Link.neighbour_timer_work (self : ArrayLink) (now : U64)
    (entry : nd.Neighbour6) (A : Nat)
    (applyCost : ∀ self address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.No) A) :
    Bounded (discovery.Link.neighbour_timer Mem self now entry)
      (1 + (elapsed.cost + nd.nud_step.cost + A)) := by
  unfold discovery.Link.neighbour_timer
  bound_done_split

theorem discovery.Link.timers_loop1_configured_source_work
    (self : ArrayLink) (now : U64) (at_ : Usize) (A : Nat)
    (applyCost : ∀ self address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.No) A) :
    Bounded (discovery.Link.timers_loop1 Mem self now at_)
      (2 + (8 - at_.val) *
        (6 + (1 + (nd.Nd.owned.cost + 4)) +
          (1 + (elapsed.cost + nd.nud_step.cost + A)) + discovery.active_at.cost)) := by
  apply discovery.Link.timers_loop1_work self now at_ _ _
    nd.Nd.assigned_source_configured_work
  intro next entry
  exact discovery.Link.neighbour_timer_work next now entry A applyCost

end fictionet_layer_link.Counted
