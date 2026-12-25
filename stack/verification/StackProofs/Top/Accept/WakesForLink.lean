import StackProofs.Acceptance.LinkLeftOut
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Accept.WakesForDeadlines
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # `poll_at` and `poll_delay` answer before every deadline of Link's record

`WakesFor.link` of the whole-stack statement, for one call at a reached state: the deadlines under `linkRules` and
those under `linkDuties`, for the records with what the call added.

The model after the call has its Link log begin with the constructor's ticks (`StartsWithTicks`), which the records
leave out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {clock : U64}

/-- `WakesFor.link` as `PollSays` asks it of the step. -/
def WakeLink (s : Settings) (r : Records) (step : Step) : Prop :=
  match step.call with
  | .wakeAt asked due => ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
  | .wakeIn asked wait => ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + d.micros.val) t
  | _ => True

/-- A deadline of the record is one of the model's whole log. -/
theorem link_deadline_of_model {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : StartsWithTicks n clock m) {s : Settings} (settings : s.link = m.base.linkCfg) {log : List LinkEvent}
    (logs : log = (m.linkLog.drop n).map linkEventOf) {t : Nat}
    (due : Deadline (linkRules s) log t ∨ Deadline (linkDuties s) log t) :
    Deadline m.base.link.r₁ m.linkLog t := by
  obtain ⟨_, -, rel⟩ := reached.link_log_held
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have setters : BySetters (m.linkLog.drop n) := fun e there =>
    bySetters_of_kept (configured_kept rel) quiet e (List.mem_of_mem_drop there)
  have late := starts.late
  rw [logs, linkEventOf_eq setters] at due
  rw [m.base.linkRfc]
  rw [← settings] at rel late ⊢
  rw [← List.take_append_drop n m.linkLog] at rel ⊢
  exact deadline_left_out rel quiet starts.ticks late due

/-- The clause for one call, at the model and the records after it. -/
theorem WakeLink.of_call {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {next : PublicModel p} (there : PublicReached p after next) (table : TcpTableReady p.tcp after.sockets.tcp)
    (starts : StartsWithTicks n clock next) {r : Records} (settings : s.link = next.base.linkCfg)
    (logs : r.linkLog = (next.linkLog.drop n).map linkEventOf)
    {step : Step} (shown : StepOf call step) : WakeLink s r step := by
  unfold WakeLink
  rw [shown.said]
  cases call with
  | pollAt asked due nextIface ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeAt_in_time here table ran shown
    show ∀ t, _ → Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
    exact fun t deadline => inTime.link t (link_deadline_of_model here starts settings logs deadline)
  | pollDelay asked wait nextIface ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeIn_in_time here table ran shown
    show ∀ t, _ → Before (countsFrom step.now asked.micros.val)
      (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t
    exact fun t deadline => inTime.link t (link_deadline_of_model here starts settings logs deadline)
  | _ => exact True.intro

#print axioms WakeLink.of_call

end StackAcceptJoin
