import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # `OnClock` of TCP's events at the step a call saw

`CallShows.tcp` asks at every call that TCP's events are on TCP's clock: the time of the step after a poll,
and the time TCP had before after any other call (`tcpNow` of the ledger, which is the clock of the native
TCP table, TcpClockRun.lean). Here it is proved of the steps `PublicCall.Saw` names, which is what `RunFrom`
(RunRecords.lean) asks, from records with the model's TCP log. `MadeAsAsked.tcpRules_base` gives the
settings of a run.

NOT PROVED HERE: the clause at a call on the TCP table that made a SEND or a RECEIVE. `tcp_onClock` has
`timed` for that, and nothing discharges it: a SEND or a RECEIVE made on a row by its place takes no time and
leaves TCP's own clock where it was, so its step is on record at TCP's clock, not at the table's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- From TCP's events of a step on the clock at `T`, the text's `OnClock` at that time. -/
theorem onClock_of_stamped (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (valid : call.Valid p m next seen) {T : U64} {time : Nat} (is : callTime T = time)
    (stamped : Stamped m.tcpRules m.tcpLog T next.tcpLog) {r : Records} (logs : r.tcpLog = m.tcpLog)
    (items : List UdpItem) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog time := by
  subst is
  obtain ⟨es, grown, at_, onTime⟩ := stamped
  obtain rfl : es = PublicObservation.tcpSteps seen :=
    List.append_cancel_left (grown.symm.trans valid.follows.tcpLog)
  constructor
  · show (tcpRules o s).At (max (callTime T) ((tcpRules o s).latest r.tcpLog)) (PublicObservation.tcpSteps seen)
    rw [logs, settings]
    exact at_
  · show OnTime (tcpRules o s) r.tcpLog (PublicObservation.tcpSteps seen)
      (max (callTime T) ((tcpRules o s).latest r.tcpLog)) (max (callTime T) ((tcpRules o s).latest r.tcpLog))
    rw [logs, settings]
    exact onTime

/-- The time a layer has a call at, once the stack's clock after it is the time of the step. -/
theorem callTime_after (there : PublicReached p after next) {step : Step} (shown : StepOf call step) :
    callTime after.ifaceState.stack.last_now = msOf step.now := by
  have ms := last_now_eq_msOf there.lower.maxTime there.lower.timeRead
  unfold callTime
  rw [shown.clock_after, ← ms]
  refine Nat.min_eq_left ?_
  rw [ms]
  unfold msOf
  exact Nat.min_le_right _ _

theorem polls_shownBy (call : PublicCall p before after) : polls (shownBy call) = call.isPoll := by
  cases call <;> rfl

/-- **TCP's events of a poll are on its clock**, at every step the poll saw. -/
theorem tcp_onClock_poll (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (polled : call.isPoll = true) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem)
    {step : Step} (shown : StepOf call step) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  cases saw with
  | poll _ _ _ _ _ _ timed =>
    exact onClock_of_stamped o settings valid (callTime_after there shown) timed.stamped logs items
  | nothing _ free _ => rw [PublicCall.layerFree_no_poll free] at polled; cases polled
  | receiveLimit _ _ _ _ => cases polled
  | tcp _ _ named _ _ _ _ => rw [named.no_poll] at polled; cases polled
  | udp _ _ _ named => rw [named.no_poll] at polled; cases polled
  | setting _ _ _ _ named => rw [named.no_poll] at polled; cases polled

/-- **TCP's events of any other call are on the clock of the TCP table**, at every step the call saw, but
for one that made a SEND or a RECEIVE (`timed`). -/
theorem tcp_onClock_other (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (other : call.isPoll = false) (valid : call.Valid p m next seen)
    (timed : ∀ calls, call.TcpCallsOf calls → ∀ one ∈ calls, TcpCallTimed one.1)
    {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem) {time : Nat}
    (clock : callTime before.sockets.tcp.now = time) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog time := by
  refine onClock_of_stamped o settings valid clock ?_ logs items
  cases saw with
  | poll _ polls => rw [other] at polls; cases polls
  | nothing | receiveLimit => exact .refl _ _
  | tcp _ calls named _ _ _ stamped => exact stamped (timed calls named)
  | udp _ _ record _ => cases record <;> exact .refl _ _
  | setting _ _ _ _ named => rw [named.tcpLog]; exact .refl _ _

/-- **`CallShows.tcp`** at every step a call saw, from a ledger whose TCP time is the clock of the native TCP
table, but for a call that made a SEND or a RECEIVE (`timed`). -/
theorem tcp_onClock (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (valid : call.Valid p m next seen) (there : PublicReached p after next)
    (timed : ∀ calls, call.TcpCallsOf calls → ∀ one ∈ calls, TcpCallTimed one.1)
    {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem) {step : Step} (shown : StepOf call step)
    {g : Program} (clock : callTime before.sockets.tcp.now = g.tcpNow) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog
      (if polls step.call then msOf step.now else g.tcpNow) := by
  rw [shown.said, polls_shownBy]
  cases kind : call.isPoll with
  | true => exact tcp_onClock_poll o settings saw kind valid there logs items shown
  | false => exact tcp_onClock_other o settings saw kind valid timed logs items clock

/-- The settings of the network that was asked for are those of every model of its start. -/
theorem _root_.StackAccept.MadeAsAsked.tcpRules_base {initial : p.State} {start : PublicNetStart p initial}
    {s : Settings} (asked : MadeAsAsked codeOffsets start s) (made : p.InitialModel start m) :
    tcpRules codeOffsets s = m.tcpRules := by
  obtain ⟨tcp, tcpKey, cookieKey⟩ := asked.base_tcp made
  unfold PublicModel.tcpRules
  rw [tcpRules_code, tcp, tcpKey, cookieKey, asked.base_mtu made]

#print axioms tcp_onClock_poll
#print axioms tcp_onClock
#print axioms StackAccept.MadeAsAsked.tcpRules_base

end StackAcceptJoin
