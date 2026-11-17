import MptcpEngineSpec.ExecutionConforms
import MptcpEngineSpec.KeyOwnership

namespace MptcpEngine.Interface.Satisfiable.Lifecycle

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MptcpSpec MptcpEngine MptcpEngine.Interface
open Execution (config random events stateAfter afterFin closingPath)

noncomputable def timedOut : State :=
  finish (act random { stateAfter 5 with now := 120000 } .tick)

theorem timeout_run : Run random (Initial config [])
    [events 0, events 1, events 2, events 3, events 4, ⟨120000, .tick, timedOut⟩] := by
  exact ⟨Execution.steps 0, Execution.steps 1, Execution.steps 2,
    Execution.steps 3, Execution.steps 4,
    step_tick random (stateAfter 5) 120000 (by decide +kernel), True.intro⟩

theorem timeout_fields : timedOut.phase = .closed ∧
    getPath timedOut 0 = some Execution.oldPath ∧ timedOut.localKey = 7 := by
  decide +kernel

/-- The former admission rule looked only at a surviving subflow. -/
def retainedFastCloseAllowed (s : State) (id : Nat) : Prop :=
  s.phase ≠ .infinite ∧ s.phase ≠ .tcp ∧
    ∃ p, getPath s id = some p ∧ p.phase = .established

theorem retired_fast_close_rejected : retainedFastCloseAllowed timedOut 0 ∧
    (fastClose timedOut (.ack 0)).phase = .fastCloseWait ∧
    ¬ Allowed random timedOut (.fastClose (.ack 0)) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, Execution.oldPath, timeout_fields.2.1, rfl⟩,
    by decide +kernel, ?_⟩
  exact KeyOwnership.closed_fast_close_rejected random timedOut 0 timeout_fields.1

noncomputable def waiting : State :=
  finish (act random { afterFin with now := 240001 } .tick)

noncomputable def cleaned : State := finish (act random waiting (.pathClosed 0))

theorem waiting_fields : waiting.phase = .timeWait ∧ waiting.due = none ∧
    getPath waiting 0 = some closingPath ∧ waiting.now = 240001 ∧ waiting.localKey = 7 := by
  decide +kernel

theorem waiting_step : Step random afterFin 240001 .tick waiting :=
  step_tick random afterFin 240001 (by decide +kernel)

theorem cleanup_step : Step random waiting 240001 (.pathClosed 0) cleaned := by
  have admitted : Allowed random waiting (.pathClosed 0) :=
    ⟨closingPath, waiting_fields.2.2.1, rfl⟩
  exact MptcpEngine.Execution.step_at_same_time random waiting 240001 (.pathClosed 0)
    waiting_fields.2.2.2.1 admitted

theorem cleaned_fields : cleaned.phase = .closed ∧ cleaned.paths = [] ∧
    cleaned.due = none ∧ newOutputs waiting cleaned = [] ∧ cleaned.localKey = 7 := by
  decide +kernel

theorem cleanup_timer_ready :
    expired 240001 waiting.due = false ∧ expired 240001 waiting.dataFinDue = false ∧
    waiting.paths.any (fun p => expired 240001 p.due || expired 240001 p.removeDue) = false := by
  decide +kernel

theorem cleanup_timers_serviced : TimersServiced
    [⟨240001, .tick, waiting⟩, ⟨240001, .pathClosed 0, cleaned⟩] := by
  intro i before next hb hn due
  have bound := (List.getElem?_eq_some_iff.mp hn).1
  have index : i = 0 := by simp only [List.length_cons, List.length_nil] at bound; omega
  subst i
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hb hn
  subst before
  subst next
  rcases due with due | due | due
  · rw [cleanup_timer_ready.1] at due
    cases due
  · rw [cleanup_timer_ready.2.1] at due
    cases due
  · rw [cleanup_timer_ready.2.2] at due
    cases due

/-- TCP may finish after the connection's own TIME-WAIT deadline. The
timer is serviced once, and the final close retires the path without
reopening the connection or issuing another close notification. -/
theorem delayed_tcp_close_run : Run random (Initial config [])
    [events 0, events 1, events 2, events 3, events 4, events 5,
     events 6, events 7, events 8, events 9, events 10, events 11,
     ⟨240001, .tick, waiting⟩, ⟨240001, .pathClosed 0, cleaned⟩] := by
  refine ⟨Execution.steps 0, Execution.steps 1, Execution.steps 2, Execution.steps 3,
    Execution.steps 4, Execution.steps 5, Execution.steps 6, Execution.steps 7,
    Execution.steps 8, Execution.steps 9, Execution.steps 10, Execution.steps 11,
    ?_, cleanup_step, True.intro⟩
  have before : (events 11).state = afterFin := by
    change stateAfter 12 = afterFin
    exact Execution.fin_step
  rw [before]
  exact waiting_step

theorem expiry_keeps_live_path : waiting.phase ≠ .closed ∧ waiting.localKey = afterFin.localKey := by
  refine ⟨?_, ?_⟩
  · rw [waiting_fields.1]
    decide +kernel
  · decide +kernel

theorem local_interfaces_and_lifecycle_runs :
    MptcpSpec.Interface.Obligations decode encChoice crypto ∧
    Obligations config 1 (impl 1) ∧ ConformsExecution random config [] events ∧
    Run random (Initial config [])
      [events 0, events 1, events 2, events 3, events 4, ⟨120000, .tick, timedOut⟩] ∧
    Run random (Initial config [])
      [events 0, events 1, events 2, events 3, events 4, events 5,
       events 6, events 7, events 8, events 9, events 10, events 11,
       ⟨240001, .tick, waiting⟩, ⟨240001, .pathClosed 0, cleaned⟩] :=
  ⟨Execution.all_obligations.1, Execution.all_obligations.2.1,
    Execution.all_obligations.2.2, timeout_run, delayed_tcp_close_run⟩

#print axioms timeout_run
#print axioms timeout_fields
#print axioms retired_fast_close_rejected
#print axioms waiting_fields
#print axioms waiting_step
#print axioms cleanup_step
#print axioms cleaned_fields
#print axioms cleanup_timer_ready
#print axioms cleanup_timers_serviced
#print axioms delayed_tcp_close_run
#print axioms expiry_keeps_live_path
#print axioms local_interfaces_and_lifecycle_runs

end MptcpEngine.Interface.Satisfiable.Lifecycle
