import StackProofs.Top.Accept.CallTimes
import StackProofs.Top.Accept.ClockForLink
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.IpDutiesOnTime
import StackProofs.Top.Accept.IpTimesAfter
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceStepLowerStamped

/-! # The last join: what one call put on record is on the clock

`lowerStamped`: what the call added to the model's logs of Link and IP is on the clock of the call.
`linkOnClock`, `ipOnClock` and `tcpOnClock`: the fields `link`, `ip` and `tcp` of `CallShows`, for one call. -/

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

/-- The text's rules of IP are the model's. -/
theorem ipRules_eq (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ipRules s = m.ipRules := by
  rw [ipRules_code, c.stood.with_.holds.ip]

/-- The text's rules of TCP are the model's. -/
theorem tcpRules_eq (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    tcpRules codeOffsets s = m.tcpRules := by
  rw [tcpRules_code, c.stood.with_.holds.tcp, c.stood.with_.holds.tcpKey,
    c.stood.with_.holds.cookieKey, c.stood.with_.holds.mtu]

/-- What the call added to the model's log of Link is on its clock at the time of the step, and what it added to IP's has
that time. -/
theorem lowerStamped (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∃ T, callTime T = msOf step.now ∧ Stamped m.linkRules m.linkLog T next.linkLog ∧
      PublicIpAt m T next.ipLog :=
  lower_stamped c.stood.with_.reached c.saw c.ordered.valid.follows c.there c.ran.shown

/-- An event that the call put on IP's record has the time of the step. -/
theorem ipTimes (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ e ∈ PublicObservation.ipSteps seen, ∀ t, IpLayerTop.ipNativeRoutedTime m.base.ipCfg e = some t → t = msOf step.now :=
  ip_event_time c.stood.with_.reached c.saw c.ordered.valid.follows c.there c.ran.shown

/-- The times on IP's record after the call. -/
theorem ipTimesAfter (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    IpTimes s (r.ipLog ++ PublicObservation.ipSteps seen) (msOf step.now) :=
  c.stood.with_.ip_times_after c.saw c.ordered.valid.follows c.there c.ran.shown

/-- `CallShows.link`. -/
theorem linkOnClock (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (linkRules s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) ∧
      OnClock (linkDuties s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) := by
  obtain ⟨_, time, stamped, -⟩ := c.lowerStamped
  exact link_onClock_of_call c.stood.with_.reached c.there c.ordered.valid.follows c.stood.with_.holds
    c.stood.starts c.starts c.stood.with_.records items c.ran.shown time stamped

/-- `CallShows.ip`. -/
theorem ipOnClock (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (ipRules s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) ∧
      OnClock (ipDuties s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) := by
  obtain ⟨T, time, -, es, went, at_, onTime⟩ := c.lowerStamped
  have grown : next.ipLog = m.ipLog ++ (recordsSeen seen items).ipLog := c.ordered.valid.follows.ipLog
  obtain rfl := List.append_cancel_left (grown.symm.trans went)
  have now := Nat.max_eq_left (c.stood.with_.ipTimes.latest.trans c.later)
  rw [c.ipRules_eq, c.stood.with_.records.ipLog] at now
  have on : OnClock m.ipRules m.ipLog (recordsSeen seen items).ipLog (msOf step.now) := by
    constructor <;> rw [now, ← time] <;> assumption
  have rel := c.there.ipRel.1
  have base : next.base = m.base := c.ordered.valid.follows.base
  rw [grown, base] at rel
  rw [c.stood.with_.records.ipLog, show ipDuties s = withAsked (ipRules s) ipAsked from rfl, c.ipRules_eq]
  refine ⟨on, ?_, ?_⟩ <;> rw [withAsked_latest]
  · exact on.at
  · exact ip_onTime_duties rel on.onTime

/-- `CallShows.tcp`: the time of the step where the call sets TCP's clock, and TCP's own time after any other. -/
theorem tcpOnClock (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog
      (if setsTcpClock step.call then msOf step.now else g.tcpNow) := by
  have clock : callTime before.sockets.tcp.now = g.tcpNow := by
    rw [callTime, ← c.stood.with_.program.tcpNow]
    exact Nat.min_eq_left (c.stood.tcp.inTime.clock.trans (Nat.min_le_right _ _))
  exact tcp_onClock codeOffsets c.tcpRules_eq c.saw c.ordered.valid c.there c.stood.with_.records.tcpLog items
    c.ran.shown clock

#print axioms lowerStamped
#print axioms linkOnClock
#print axioms ipOnClock
#print axioms tcpOnClock

end StackAccept.CallRan
