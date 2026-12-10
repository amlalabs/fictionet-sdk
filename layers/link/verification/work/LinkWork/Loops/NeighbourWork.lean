import LinkWork.Loops.TimerWork
import LinkWork.SearchCalls

/-! # Work of configured neighbour maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.assigned_source_configured_work (self : ArrayNd) :
    Bounded (nd.Nd.assigned_source Mem self) (1 + (nd.Nd.owned.cost + 4)) := by
  apply nd.Nd.assigned_source.work (N := 4)
  intro rows run
  by_cases hlen : self.own_len.val ≤ 4
  · obtain ⟨sl, read, _, len⟩ := LinkLayerNdCore.owned_spec self hlen
    rw [read] at run
    have e := Library.ok_inj run
    subst rows
    simpa only [Slice.len_val, len] using hlen
  · unfold fictionet_layer_link.nd.Nd.owned at run
    rw [mem_own_ref, bind_ok] at run
    change core.slice.index.SliceIndexRangeToUsizeSlice.index
      { «end» := self.own_len } self.own.to_slice = ok rows at run
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at run
    have outside : ¬ self.own_len.val ≤ self.own.to_slice.length := by
      simp only [Slice.length, Array.val_to_slice, self.own.property]
      scalar_tac
    rw [ite_eq_right outside] at run
    cases run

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
