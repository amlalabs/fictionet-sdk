import StackProofs.Top.Accept.LinkLeftOut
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

/-- No call of the link's API that gives or takes an address is in the log of a reached state. -/
private theorem log_by_setters {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    BySetters m.linkLog :=
  let ⟨_, _, rel⟩ := reached.link_log_held
  bySetters_of_kept (configured_kept rel) (noAddressCall_of_linked reached.crossed.lower.linked)

/-- No event of the record is later than the last of the model's whole log. -/
theorem link_latest_of_model {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) {s : Settings}
    (settings : s.link = m.base.linkCfg) {log : List LinkEvent} (logs : log = (m.linkLog.drop n).map linkEventOf)
    {W : Type} {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties s.link duties) : duties.latest log ≤ m.base.link.r₁.latest m.linkLog := by
  rw [logs, linkEventOf_eq fun e there => log_by_setters reached e (List.mem_of_mem_drop there), duties_latest of_,
    settings, m.base.linkRfc]
  conv_rhs => rw [← List.take_append_drop n m.linkLog, latest_append]
  exact Nat.le_max_right _ _

/-- A deadline of the record is one of the model's whole log. -/
theorem link_deadline_of_model {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : StartsWithTicks n clock m) {s : Settings} (settings : s.link = m.base.linkCfg) {log : List LinkEvent}
    (logs : log = (m.linkLog.drop n).map linkEventOf) {t : Nat}
    (due : Deadline (linkRules s) log t ∨ Deadline (linkDuties s) log t) :
    Deadline m.base.link.r₁ m.linkLog t := by
  obtain ⟨_, -, rel⟩ := reached.link_log_held
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have setters : BySetters (m.linkLog.drop n) := fun e there => log_by_setters reached e (List.mem_of_mem_drop there)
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
