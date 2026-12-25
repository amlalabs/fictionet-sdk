import StackProofs.Top.Accept.AllDoneWake
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Accept.TcpRulesOfCode

/-! TCP has nothing due after a sending poll whose frames the device took. The native poll's
answered loop and final sweep leave its wake after the poll clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.CallRan

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The clock the program knew is not later than the call's. -/
theorem later (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    msOf g.now ≤ msOf step.now :=
  msOf_mono (clocked_of_stands c.stood.with_.standsAt call c.ran.shown).after

/-- TCP has nothing due at the clock of the poll after that poll has sent. -/
theorem allDoneTcp (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  have polled : call.isPoll = true := by
    rw [c.ran.shown.said] at sending
    cases call <;> first | rfl | cases sending
  have priorRules : tcpRules codeOffsets s = m.tcpRules := by
    unfold PublicModel.tcpRules
    have h := c.stood.with_.holds
    rw [tcpRules_code, h.tcp, h.mtu, h.tcpKey, h.cookieKey]
  have nextRules : tcpRules codeOffsets s = next.tcpRules := by
    unfold PublicModel.tcpRules
    have h := c.holds
    rw [tcpRules_code, h.tcp, h.mtu, h.tcpKey, h.cookieKey]
  have onClock := tcp_onClock_poll codeOffsets priorRules c.saw polled c.ordered.valid c.there
    c.stood.with_.records.tcpLog items c.ran.shown
  refine tcp_allDone_of_wake codeOffsets c.there nextRules c.records.tcpLog onClock fun wake read => ?_
  have until_ := c.stood.tcp.inTime.record.trans (c.stood.tcp.inTime.clock.trans c.later)
  rw [Nat.max_eq_left until_, c.ran.shown.clock_after, ← last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead]
  exact tcp_wake_after_sending_poll c.stood.tcpDue c.stood.with_.reached c.there c.ran sending took read

#print axioms allDoneTcp

end StackAccept.CallRan
