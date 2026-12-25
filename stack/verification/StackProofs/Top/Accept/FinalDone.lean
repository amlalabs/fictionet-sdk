import StackProofs.Top.Accept.AllDoneWake
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.WakesForIpDuties
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Accept.TcpRulesOfCode

/-! TCP and IP have nothing due after a sending poll whose frames the device took. The native poll's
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

/-- No event in the prior IP record is later than the call. -/
theorem ipUntil (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    (ipRules s).latest r.ipLog ≤ msOf step.now := by
  obtain ⟨rel, early⟩ := c.stood.with_.reached.ipRel
  obtain ⟨_, read, knew⟩ := c.stood.with_.program.now
  obtain rfl := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans read)
  have clock := rel.clock early
  rw [callTime_now c.stood.with_.reached, ← knew] at clock
  rw [c.ipRules_eq, c.stood.with_.records.ipLog]
  exact ((Nat.le_max_right _ _).trans clock.le).trans c.later

private theorem ip_wake_after_sending_poll
    (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = [])
    {wake : U64} (read : (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake after.ifaceState.stack.ip = ok wake) :
    after.ifaceState.stack.last_now.val < wake.val := by
  rw [c.ran.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, entry, loop, answered, _, same⟩ := answered_loop_after_poll c.ran took
    have iface := congrArg (·.ifaceState) same
    rw [← iface] at read ⊢
    exact egress_loop_ip_later (public_poll_step_laws p) answered rfl
      (c.stood.tcpDue.at_loop c.stood.with_.reached c.there ran entry loop same).1 read
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, egress, answered⟩ := answered_loop_after_poll_egress c.ran took
    have iface := congrArg (·.ifaceState) egress.final
    rw [iface] at read ⊢
    exact egress_loop_ip_later (public_poll_step_laws p) answered rfl
      (c.stood.tcpDue.at_egress_loop c.stood.with_.reached c.there egress).1 read
  | _ => cases sending

/-- IP has nothing due, for its own rules and for the duties they place on the stack. -/
theorem allDoneIp (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (ipRules s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) ∧
      AllDone (ipDuties s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) := by
  obtain ⟨wake, read, wakes⟩ := c.there.ip_wake_before
  obtain ⟨_, readDuties, wakesDuties⟩ := ip_duties_wake_before c.there
  obtain rfl := Library.ok_inj (readDuties.symm.trans read)
  obtain ⟨ipClock, dutiesClock⟩ := c.ipOnClock
  rw [← c.records.ipLog, ← c.holds.ip] at wakes wakesDuties
  have later := c.ip_wake_after_sending_poll sending took read
  rw [last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after] at later
  have dutiesUntil : (ipDuties s).latest r.ipLog ≤ msOf step.now :=
    (withAsked_latest (ipRules s) ipAsked r.ipLog).trans_le c.ipUntil
  exact ⟨StackAcceptJoin.allDone_of_wake ipClock wakes (by rwa [Nat.max_eq_left c.ipUntil]),
    StackAcceptJoin.allDone_of_wake dutiesClock wakesDuties (by rwa [Nat.max_eq_left dutiesUntil])⟩

#print axioms allDoneTcp
#print axioms allDoneIp

end StackAccept.CallRan
