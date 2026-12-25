import StackProofs.Acceptance.LinkLeftOut
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.FinalWakeArm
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

/-- **`WakesFor.link`**, for one call of a program. -/
theorem _root_.StackAccept.CallRan.wakeLink {o : Offsets} {s : Settings} {before after : p.State}
    {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
    {r : Records} {step : Step} (c : CallRan o s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ t, Deadline (linkRules s) (r.and (recordsSeen seen items)).linkLog t ∨
        Deadline (linkDuties s) (r.and (recordsSeen seen items)).linkLog t → Before from_ due t := by
  have table := (c.stood.with_.reached.tcpTableKept c.stood.with_.table call).ready
  have shown := c.ran.shown
  unfold WakeArm
  rw [shown.said]
  cases call with
  | pollAt _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    have here : PublicReached p before next := c.there
    have inTime := wakeAt_in_time here table ran shown
    exact fun t deadline => inTime.link t (link_deadline_of_model here c.starts c.holds.link c.records.linkLog deadline)
  | pollDelay _ _ _ ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    have here : PublicReached p before next := c.there
    have inTime := wakeIn_in_time here table ran shown
    exact fun t deadline => inTime.link t (link_deadline_of_model here c.starts c.holds.link c.records.linkLog deadline)
  | _ => exact True.intro

#print axioms StackAccept.CallRan.wakeLink

end StackAcceptJoin
