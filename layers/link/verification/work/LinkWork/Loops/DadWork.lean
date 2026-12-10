import LinkWork.Loops.TimerWork
import LinkWork.Loops.ArpMaintenance

/-! # Configured address timer work and table length preservation -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.owe_up_configured_work (self : ArrayLink) (item : OwedUp) :
    Bounded (Link.owe_up Mem self item) 5 := by
  unfold Link.owe_up
  have queue := Link.queue_up_configured_work self item self.upward_notices
  bound_done

theorem discovery.Link.dad_timer_configured_work (self : ArrayLink) (now : U64) (at_ : Usize) :
    Bounded (discovery.Link.dad_timer Mem self now at_) (9 + nd.dad_done.cost) := by
  unfold discovery.Link.dad_timer
  have owe := Link.owe_up_configured_work
  bound_done_split

private theorem queueOwn (self : ArrayLink) (item : OwedUp) (limit : Usize)
    (b : Bool) (next : ArrayLink)
    (run : fictionet_layer_link.Link.queue_up Mem self item limit = ok (b, next)) :
    next.nd.own_len = self.nd.own_len := by
  unfold fictionet_layer_link.Link.queue_up at run
  split at run
  · iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have eq := (Library.ok_pair_inj run).2
    rw [← eq]
  · have eq := (Library.ok_pair_inj run).2
    rw [← eq]

theorem discovery.Link.dad_timer_own_len (self : ArrayLink) (now : U64) (at_ : Usize)
    (next : ArrayLink) (cost : Nat)
    (run : (discovery.Link.dad_timer Mem self now at_).run = ok (next, cost)) :
    next.nd.own_len = self.nd.own_len := by
  have native := (discovery.Link.dad_timer.erase Mem self now at_ next).mpr ⟨cost, run⟩
  unfold fictionet_layer_link.discovery.Link.dad_timer at native
  iterate 3 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  obtain ⟨verdict, _, native⟩ := Library.bind_ok_inv native
  cases verdict <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at native
  · have eq := Library.ok_inj native
    subst next
    rfl
  · have eq := Library.ok_inj native
    subst next
    rfl
  · iterate 4 obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
    obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
    obtain ⟨⟨accepted, after⟩, queued, native⟩ := Library.bind_ok_inv native
    unfold fictionet_layer_link.Link.owe_up at queued
    have same := queueOwn _ _ _ accepted after queued
    have eq := Library.ok_inj native
    subst next
    exact same

theorem discovery.Link.timers_loop0_configured_work (self : ArrayLink) (now : U64)
    (at_ : Usize) (N : Nat) (limit : self.nd.own_len.val ≤ N) :
    Bounded (discovery.Link.timers_loop0 Mem self now at_)
      ((N - at_.val) * (2 + (9 + nd.dad_done.cost))) := by
  apply discovery.Link.timers_loop0_work self now at_ N _ limit
    (fun self at_ => discovery.Link.dad_timer_configured_work self now at_)
  intro self at_ next cost holds run
  rw [discovery.Link.dad_timer_own_len self now at_ next cost run]
  exact holds

end fictionet_layer_link.Counted
