import TcpEngineSpec.Guarded
import TcpEngineSpec.Capacity
import TcpEngineSpec.Progress
import TcpEngineSpec.Room
import TcpEngineSpec.ShellClock

/-!
# Facts about the guarded core's result that the trunk reads

`finalize_deferred`: the finalizer leaves the deferred segments as the
core left them. `guardedCore_deferred_le`: when the enqueued result of a
step fits the output capacities (`Engine.Fits`, which the machine checks
before it takes an input), the deferred segments the core leaves fit the IP
capacity (for the below wrapper, T0's request of 02:47, item 5).
-/

namespace TcpSpec

set_option autoImplicit false

/-- The finalizer changes no deferred segment. -/
theorem finalize_deferred (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).1.deferredSegments = after.deferredSegments := by
  unfold finalize
  dsimp only
  exact (finishEffects_deferred _ _ _).1

/-- If the enqueued result of a step fits the output capacities, the
deferred segments the guarded core leaves fit the IP capacity. -/
theorem guardedCore_deferred_le (E : Engine) (c : Choice) (time : Tick) (ev : Event)
    (clear : E.previousTimeWait = none) (fits : (enqueue E (step E.tcb c time ev)).Fits) :
    (guardedCore (advance E.tcb time) c ev).1.deferredSegments.length ≤ E.ipCapacity := by
  obtain ⟨ip, -⟩ := fits
  rw [enqueue_tcb_clear E _ clear, (enqueue_capacity E _).1, step_guarded] at ip
  dsimp only at ip
  rw [finalize_deferred] at ip
  omega

/-- The same at the engine's own clock, as `TakeAbove` and `TakeBelow` run
an event. -/
theorem guardedCore_deferred_le_now (E : Engine) (c : Choice) (ev : Event)
    (clear : E.previousTimeWait = none) (fits : (enqueue E (step E.tcb c E.tcb.now ev)).Fits) :
    (guardedCore E.tcb c ev).1.deferredSegments.length ≤ E.ipCapacity := by
  have h := guardedCore_deferred_le E c E.tcb.now ev clear fits
  rwa [advance_self] at h

#print axioms finalize_deferred
#print axioms guardedCore_deferred_le
#print axioms guardedCore_deferred_le_now

end TcpSpec
