import LinkWork.Loops.TimerWork
import LinkWork.QueueUp
import LinkLayer.Effect.OweUp

/-! # Configured address timer work and table length preservation -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem discovery.Link.dad_timer_configured_work (self : lm.State) (now : U64) (at_ : Usize) :
    Bounded (discovery.Link.dad_timer lm.mem self now at_) (10 + nd.dad_done.cost) := by
  unfold discovery.Link.dad_timer
  have owe := Link.owe_up_configured_work (lm := lm)
  bound_done_split

theorem discovery.Link.dad_timer_own_len (self : lm.State) (now : U64) (at_ : Usize)
    (next : lm.State) (cost : Nat)
    (run : (discovery.Link.dad_timer lm.mem self now at_).run = ok (next, cost)) :
    next.nd.own_len = self.nd.own_len := by
  have native := (discovery.Link.dad_timer.erase lm.mem self now at_ next).mpr ⟨cost, run⟩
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
    have same := LinkEffect.queue_up_keeps_parts lm.mem ((LinkEffect.owe_up_run lm.mem).mp queued)
    have eq := Library.ok_inj native
    subst next
    exact congrArg (·.own_len) same.nd

theorem discovery.Link.timers_loop0_configured_work (self : lm.State) (now : U64)
    (at_ : Usize) (N : Nat) (limit : self.nd.own_len.val ≤ N) :
    Bounded (discovery.Link.timers_loop0 lm.mem self now at_)
      ((N - at_.val) * (2 + (10 + nd.dad_done.cost))) := by
  apply discovery.Link.timers_loop0_work self now at_ N _ limit
    (fun self at_ => discovery.Link.dad_timer_configured_work self now at_)
  intro self at_ next cost holds run
  rw [discovery.Link.dad_timer_own_len self now at_ next cost run]
  exact holds

end fictionet_layer_link.Counted
