import StackProofs.Acceptance.LinkClock
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # What a call put on Link's record is on the clock

`CallShows.link` of the whole-stack statement, for one call at a reached state, once what the call added to the
model's Link log is on Link's clock (`Stamped`). The records leave out the constructor's ticks, with which that log
begins (`StartsWithTicks`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}

theorem link_onClock_of_call {s : Settings} {before after : p.State} {call : PublicCall p before after}
    (reached : PublicReached p before m) (there : PublicReached p after next) (follows : m.Follows seen next)
    (holds : HoldsSettings s m) {clock : U64} (starts : StartsWithTicks n clock m)
    (starts' : StartsWithTicks n after.ifaceState.stack.last_now next)
    {r : Records} (records : RecordsOf n m r) (items : List UdpItem) {step : Step} (shown : StepOf call step)
    {T : U64} (time : callTime T = msOf step.now) (stamped : Stamped m.base.link.r₁ m.linkLog T next.linkLog) :
    OnClock (linkRules s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) ∧
      OnClock (linkDuties s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) := by
  obtain ⟨_, -, rel⟩ := reached.link_log_held
  obtain ⟨_, -, rel'⟩ := there.link_log_held
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have quiet' := noAddressCall_of_linked there.crossed.lower.linked
  have late := starts'.late
  have begun := starts'.begun
  obtain ⟨_, grown, at_, onTime⟩ := stamped
  obtain rfl := List.append_cancel_left (grown.symm.trans follows.linkLog)
  rw [last_now_eq_msOf there.lower.maxTime there.lower.timeRead, ← shown.clock_after, follows.linkLog,
    List.take_append_of_le_length starts.within, follows.base, ← holds.link] at begun
  rw [grown, follows.base, List.drop_append_of_le_length starts.within, ← holds.link] at late
  rw [grown, follows.base, ← holds.link] at rel'
  rw [m.base.linkRfc, ← holds.link] at at_ onTime
  rw [← holds.link] at rel
  have setters : BySetters (m.linkLog ++ PublicObservation.linkSteps seen) :=
    bySetters_of_kept (configured_kept rel') quiet'
  rw [records.linkLog, linkEventOf_eq fun e at_ => setters e (List.mem_append_left _ (List.mem_of_mem_drop at_)),
    show (recordsSeen seen items).linkLog = (PublicObservation.linkSteps seen).map linkEventOf from rfl,
    linkEventOf_eq fun e at_ => setters e (List.mem_append_right _ at_)]
  simp only [Rfc.clock, time] at at_ onTime
  rw [← List.take_append_drop n m.linkLog] at rel rel' at_ onTime
  exact link_onClock rel quiet rel' quiet' starts.ticks late begun at_ onTime

#print axioms link_onClock_of_call

end StackAcceptJoin
