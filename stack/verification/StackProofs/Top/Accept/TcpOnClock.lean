import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # `OnClock` of TCP's events at the step a poll saw

`CallShows.tcp` asks of a poll `OnClock (tcpRules o s) r.tcpLog more.tcpLog (msOf step.now)`. Here it is
proved of every step `PublicCall.Saw` names for a poll, which is what `RunFrom` (RunRecords.lean) asks,
from records with the model's TCP log. `MadeAsAsked.tcpRules_base` gives the settings of a run.

NOT PROVED HERE: the clause at a call on the TCP table. `Saw.tcp` leaves the steps of TCP's log free
but for what its relation holds with, and says no time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- From TCP's events of a step on the stack's clock after it, the text's `OnClock` at the step's time. -/
theorem onClock_of_timed (o : Offsets) {s : Settings} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (settings : tcpRules o s = m.tcpRules)
    (valid : call.Valid p m next seen) (there : PublicReached p after next)
    (timed : PublicTcpTimed after.ifaceState.stack m next after.ifaceState.stack.last_now) {r : Records}
    (logs : r.tcpLog = m.tcpLog) (items : List UdpItem) {step : Step} (shown : StepOf call step) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  obtain ⟨es, grown, at_, onTime⟩ := timed.stamped
  obtain rfl : es = PublicObservation.tcpSteps seen :=
    List.append_cancel_left (grown.symm.trans valid.follows.tcpLog)
  have ms := last_now_eq_msOf there.lower.maxTime there.lower.timeRead
  have time : callTime after.ifaceState.stack.last_now = msOf step.now := by
    unfold callTime
    rw [shown.clock_after, ← ms]
    refine Nat.min_eq_left ?_
    rw [ms]
    unfold msOf
    exact Nat.min_le_right _ _
  constructor
  · show (tcpRules o s).At (max (msOf step.now) ((tcpRules o s).latest r.tcpLog)) (PublicObservation.tcpSteps seen)
    rw [logs, settings, ← time]
    exact at_
  · show OnTime (tcpRules o s) r.tcpLog (PublicObservation.tcpSteps seen)
      (max (msOf step.now) ((tcpRules o s).latest r.tcpLog)) (max (msOf step.now) ((tcpRules o s).latest r.tcpLog))
    rw [logs, settings, ← time]
    exact onTime

/-- **TCP's events of a poll are on its clock**, at every step the poll saw. -/
theorem tcp_onClock_poll (o : Offsets) {s : Settings} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (polled : call.isPoll = true) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem)
    {step : Step} (shown : StepOf call step) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  cases saw with
  | poll _ _ _ _ _ _ timed => exact onClock_of_timed o settings valid there timed logs items shown
  | nothing _ free _ => rw [PublicCall.layerFree_no_poll free] at polled; cases polled
  | receiveLimit _ _ _ _ => cases polled
  | tcp _ _ named _ _ _ => rw [named.no_poll] at polled; cases polled

/-- The settings of the network that was asked for are those of every model of its start. -/
theorem _root_.StackAccept.MadeAsAsked.tcpRules_base {initial : p.State} {start : PublicNetStart p initial}
    {s : Settings} {m : PublicModel p} (asked : MadeAsAsked codeOffsets start s) (made : p.InitialModel start m) :
    tcpRules codeOffsets s = m.tcpRules := by
  obtain ⟨tcp, tcpKey, cookieKey⟩ := asked.base_tcp made
  unfold PublicModel.tcpRules
  rw [tcpRules_code, tcp, tcpKey, cookieKey, asked.base_mtu made]

#print axioms onClock_of_timed
#print axioms tcp_onClock_poll
#print axioms StackAccept.MadeAsAsked.tcpRules_base

end StackAcceptJoin
