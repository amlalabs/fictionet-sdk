import StackProofs.Top.Accept.AllDoneWake
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.LinkAllDone
import StackProofs.Top.Accept.WakesForIpDuties
import StackProofs.Top.Glue.PollEndRestLink
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Accept.TcpRulesOfCode

/-! Link, IP and TCP have nothing due after a sending poll whose frames the device took. The native poll's
answered loop and final sweep leave the wakes of IP and TCP after the poll clock, and no timer of Link due at it. -/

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

/-- No event in the prior TCP record is later than the call. -/
theorem tcpUntil (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    (tcpRules codeOffsets s).latest r.tcpLog ≤ msOf step.now :=
  c.stood.tcp.inTime.record.trans (c.stood.tcp.inTime.clock.trans c.later)

/-- TCP's events of a poll that sends are on its clock. -/
theorem tcpOnPoll (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) :
    OnClock (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  have sets : setsTcpClock step.call = true := by
    generalize step.call = call at sending ⊢
    cases call <;> first | rfl | cases sending
  simpa only [sets, ↓reduceIte] using c.tcpOnClock

/-- After a poll that sends, the clock of the native host is not past the poll's. -/
theorem tcp_clock (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) : after.sockets.tcp.host.clock.val ≤ msOf step.now := by
  have added := IpLayerTop.latest_le_of_at _ _ _ (c.tcpOnPoll sending).«at»
  rw [Nat.max_eq_left c.tcpUntil] at added
  have record := (IpLayerTop.latest_append (tcpRules codeOffsets s) _ _).trans_le (max_le c.tcpUntil added)
  have logs : r.tcpLog ++ (recordsSeen seen items).tcpLog = next.tcpLog := c.records.tcpLog
  rw [tcpRules_code, c.holds.tcp, c.holds.mtu, c.holds.tcpKey, c.holds.cookieKey, logs] at record
  exact (TcpTop.latest_eq_host_clock c.there.tcp.1).symm.trans_le record

/-- TCP has nothing due at the clock of the poll after that poll has sent. -/
theorem allDoneTcp (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  have nextRules : tcpRules codeOffsets s = next.tcpRules := by
    unfold PublicModel.tcpRules
    have h := c.holds
    rw [tcpRules_code, h.tcp, h.mtu, h.tcpKey, h.cookieKey]
  refine tcp_allDone_of_wake codeOffsets c.there nextRules c.records.tcpLog (c.tcpOnPoll sending) fun wake read => ?_
  rw [Nat.max_eq_left c.tcpUntil, c.ran.shown.clock_after, ← last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead]
  exact tcp_wake_after_sending_poll c.stood.with_.tcpDue c.stood.with_.reached c.there c.ran sending took read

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

/-- A poll that sends ends with an egress loop. When the device took every frame, no step of it answered Full. -/
theorem sending_loop (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) :
    ∃ now isIp udpEmpty start out was changed noFull, (step.refused = [] → noFull = true) ∧ PublicLoopState p isIp start ∧
      out.ifaceState = after.ifaceState ∧
      EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out was changed noFull := by
  rw [c.ran.shown.said] at sending
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, clear, entry, loop, answered, _, same⟩ := answered_loop_after_poll c.ran
    exact ⟨_, _, _, _, _, _, _, _, clear.mp, (c.stood.with_.tcpDue.at_loop c.stood.with_.reached c.there ran entry loop same).1,
      congrArg (·.ifaceState) same, answered⟩
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, clear, egress, answered⟩ := answered_loop_after_poll_egress c.ran
    exact ⟨_, _, _, _, _, _, _, _, clear.mp, (c.stood.with_.tcpDue.at_egress_loop c.stood.with_.reached c.there egress).1,
      (congrArg (·.ifaceState) egress.final).symm, answered⟩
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
  rw [← c.records.ipLog, ← c.holds.ip, ← ipRules_code] at wakes wakesDuties
  obtain ⟨_, _, _, _, _, _, _, _, clear, here, same, loop⟩ := c.sending_loop sending
  rw [← same] at read
  have later := egress_loop_ip_later (public_poll_step_laws p) loop (clear took) here read
  rw [same] at later
  rw [last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after] at later
  have dutiesUntil : (ipDuties s).latest r.ipLog ≤ msOf step.now :=
    (withAsked_latest (ipRules s) ipAsked r.ipLog).trans_le c.ipUntil
  exact ⟨StackAcceptJoin.allDone_of_wake ipClock wakes (by rwa [Nat.max_eq_left c.ipUntil]),
    StackAcceptJoin.allDone_of_wake dutiesClock wakesDuties (by rwa [Nat.max_eq_left dutiesUntil])⟩

/-- Link has nothing due, for its own rules and for the duties they place on the stack. -/
theorem allDoneLink (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (linkRules s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) ∧
      AllDone (linkDuties s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) := by
  obtain ⟨_, _, _, _, _, _, _, _, clear, here, same, loop⟩ := c.sending_loop sending
  have rests := egress_loop_link_rests (public_poll_step_laws p) loop (clear took) here
  rw [same] at rests
  have none_ := no_anycast_of_reached c.there (c.stood.link.step c.stood.with_.reached c.low c.ordered.valid.follows).noAnycast
  have time := last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead
  rw [← c.ran.shown.clock_after] at time
  have deadline := @link_deadline_of_model _ _ _ _ _ c.there c.starts _ c.holds.link _ c.records.linkLog
  exact ⟨link_allDone linkForm_duties c.there none_ rests c.holds.link c.records.linkLog time c.linkOnClock.1
      fun _ due => deadline (.inl due),
    link_allDone (linkDuties_duties s) c.there none_ rests c.holds.link c.records.linkLog time c.linkOnClock.2
      fun _ due => deadline (.inr due)⟩

#print axioms allDoneTcp
#print axioms allDoneIp
#print axioms allDoneLink

end StackAccept.CallRan
