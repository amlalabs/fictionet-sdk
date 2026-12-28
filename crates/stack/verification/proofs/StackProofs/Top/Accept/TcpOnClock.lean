import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Glue.PollNetTraceHandsUp

/-! # `OnClock` of TCP's events at the step a call saw

`CallShows.tcp` asks at every call that TCP's events are on TCP's clock: the time of the step after a poll,
and the time TCP had before after any other call (`tcpNow` of the ledger). Here it is proved of the steps
`PublicCall.Saw` names, which is what `RunFrom`
(RunRecords.lean) asks, from records with the model's TCP log. `MadeAsAsked.tcpRules_base` gives the
settings of a run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- What a call at `T` added to a layer's log, stamped at the layer's clock there, is `OnClock` at that time. -/
theorem onClock_of_stamped {E B U W D : Type} {rules : Rfc E B U W D} {log more after : List E} {T : U64} {now : Nat}
    (is : callTime T = now) (stamped : Stamped rules log T after) (grown : after = log ++ more) :
    OnClock rules log more now := by
  subst is
  obtain ⟨_, same, at_, onTime⟩ := stamped
  obtain rfl := List.append_cancel_left (same.symm.trans grown)
  exact ⟨at_, onTime⟩

/-- The time a layer has a call at, at a reached state's clock. -/
theorem callTime_now {state : p.State} (reached : PublicReached p state m) :
    callTime state.ifaceState.stack.last_now = msOf state.ifaceState.now.micros.val := by
  have ms := last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  unfold callTime
  rw [← ms]
  refine Nat.min_eq_left ?_
  rw [ms]
  exact Nat.min_le_right _ _

/-- The same, once the stack's clock after it is the time of the step. -/
theorem callTime_after (there : PublicReached p after next) {step : Step} (shown : StepOf call step) :
    callTime after.ifaceState.stack.last_now = msOf step.now := by
  rw [callTime_now there, shown.clock_after]

/-- A call that is no poll leaves the clock where it was. -/
theorem callTime_before (reached : PublicReached p before m) (other : call.isPoll = false) {step : Step}
    (shown : StepOf call step) : callTime before.ifaceState.stack.last_now = msOf step.now := by
  have kept : after.ifaceState.now.micros.val = before.ifaceState.now.micros.val := by
    have now := now_after reached call
    cases call <;> first | exact now | cases other
  rw [callTime_now reached, shown.clock_after, kept]

theorem polls_shownBy (call : PublicCall p before after) : polls (shownBy call) = call.isPoll := by
  cases call <;> rfl

theorem setsTcpClock_shownBy (call : PublicCall p before after) : setsTcpClock (shownBy call) = call.handsUp := by
  cases call <;> rfl

/-- **TCP's events of a call that sets its clock are on that clock**, at every step the call saw. -/
theorem tcp_onClock_set (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (up : call.handsUp = true) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem)
    {step : Step} (shown : StepOf call step) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  rw [logs, settings]
  exact onClock_of_stamped (callTime_after there shown) (saw.handed_up up).2 valid.follows.tcpLog

/-- **TCP's events of any other call are on the clock of the TCP table**, at every step the call saw. -/
theorem tcp_onClock_other (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (other : call.handsUp = false) (valid : call.Valid p m next seen)
    {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem) {time : Nat}
    (clock : callTime before.sockets.tcp.now = time) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog time := by
  rw [logs, settings]
  refine onClock_of_stamped clock ?_ valid.follows.tcpLog
  cases saw with
  | poll _ polls => exact nomatch other.symm.trans (PublicCall.handsUp_of_poll polls)
  | taken => cases other
  | nothing | receiveLimit => exact .refl _ _
  | tcp _ _ _ _ _ _ _ stamped _ => exact stamped
  | udp _ _ record _ => cases record <;> exact .refl _ _
  | made _ _ _ _ named => rw [named.others.1]; exact .refl _ _
  | setting _ _ _ _ named => rw [named.quiet.tcpLog]; exact .refl _ _

/-- **`CallShows.tcp`** at every step a call saw, from a ledger whose TCP time is the clock of the native TCP
table. -/
theorem tcp_onClock (o : Offsets) {s : Settings} (settings : tcpRules o s = m.tcpRules)
    (saw : call.Saw m next seen) (valid : call.Valid p m next seen) (there : PublicReached p after next)
    {r : Records} (logs : r.tcpLog = m.tcpLog) (items : List UdpItem) {step : Step} (shown : StepOf call step)
    {g : Program} (clock : callTime before.sockets.tcp.now = g.tcpNow) :
    OnClock (tcpRules o s) r.tcpLog (recordsSeen seen items).tcpLog
      (if setsTcpClock step.call then msOf step.now else g.tcpNow) := by
  rw [shown.said, setsTcpClock_shownBy]
  cases kind : call.handsUp with
  | true => exact tcp_onClock_set o settings saw kind valid there logs items shown
  | false => exact tcp_onClock_other o settings saw kind valid logs items clock

/-- The settings of the network that was asked for are those of every model of its start. -/
theorem _root_.StackAccept.MadeAsAsked.tcpRules_base {initial : p.State} {start : PublicNetStart p initial}
    {s : Settings} (asked : MadeAsAsked codeOffsets start s) (made : p.InitialModel start m) :
    tcpRules codeOffsets s = m.tcpRules := by
  obtain ⟨tcp, tcpKey, cookieKey⟩ := asked.base_tcp made
  unfold PublicModel.tcpRules
  rw [tcpRules_code, tcp, tcpKey, cookieKey, asked.base_mtu made]

#print axioms tcp_onClock_set
#print axioms tcp_onClock
#print axioms StackAccept.MadeAsAsked.tcpRules_base

end StackAcceptJoin
