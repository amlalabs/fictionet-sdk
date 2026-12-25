import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.FinalOpenTells
import StackProofs.Top.Accept.TcpClock
import StackProofs.Top.Accept.WakesForIpDuties

/-! # The last join: a sending poll whose frames the device all took did all that was due

The fields `ip` and `tcp` of `PollDoes`, for one call. After such a poll the stack is at rest
(`CallRan.atRest`): the wake it selects is past the poll's time. That wake comes before every deadline of each
layer's log, and what the call logged is on the clock, so time may pass to the next millisecond and no deadline
is missed (`allDone_of_wake`). Nothing of a layer's rules is read.

NOT proved clauses: the rest is read from `keepsProgram` (its field `settled`) and `tells`, two open lemmas of
the FinalOpen files. The field `link` is not here: its record leaves out the ticks of Link's start. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

/-- A call on the clock, after which a wake before every deadline of the log is past the call's time, left
nothing due at that time. -/
theorem allDone_of_wake {E B U W D : Type} {rules : Rfc E B U W D} {log more : List E} {now : Nat} {wake : U64}
    (onClock : OnClock rules log more now) (until_ : rules.latest log ≤ now)
    (before : WakeBefore rules (log ++ more) wake) (past : now < wake.val) : AllDone rules log more now := by
  obtain ⟨at_, onTime⟩ := onClock
  unfold AllDone
  rw [Nat.max_eq_left until_] at at_ onTime ⊢
  intro can
  exact (OnTimeAt.wait before (OnTimeAt.step ⟨until_, can⟩ at_ onTime) (Nat.le_succ _) past).2

namespace CallRan

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The clock the program knew is not later than the call's. -/
theorem later (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    msOf g.now ≤ msOf step.now :=
  msOf_mono (clocked_of_stands c.stood.with_.standsAt call c.ran.shown).after

/-- No event of IP's record is later than the call. -/
theorem ipUntil (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    (ipRules s).latest r.ipLog ≤ msOf step.now := by
  obtain ⟨rel, early⟩ := c.stood.with_.reached.ipRel
  obtain ⟨_, read, knew⟩ := c.stood.with_.program.now
  obtain rfl := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans read)
  have clock := rel.clock early
  rw [callTime_now c.stood.with_.reached, ← knew] at clock
  rw [c.ipRules_eq, c.stood.with_.records.ipLog]
  exact ((Nat.le_max_right _ _).trans clock.le).trans c.later

/-- After a sending poll whose frames the device all took, a wake is past the poll's time and before every
deadline of the model's logs. -/
theorem atRest (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    ∃ wake, PublicWakeSelected p.tcp p.udp after.ifaceState after.sockets wake ∧
      PublicWakeInTime p after next wake ∧ msOf step.now < wake.val := by
  have notRead : ∀ what, shownBy call ≠ .reads what := fun what is => by
    rw [c.ran.shown.said, is] at sending; cases sending
  obtain ⟨told, tells, placed⟩ := FinalOpen.tells c
  have stands := c.stood.with_.step (FinalOpen.keepsProgram s call notRead) c.saw c.ordered.valid c.there c.ran.shown
    c.items tells placed (tcpClock g step)
  obtain ⟨wake, selected, -, inTime⟩ := c.there.wake_in_time stands.table.ready
  exact ⟨wake, selected, inTime, (atRest_of_settled stands.program c.there sending took).past wake selected⟩

/-- `PollDoes.tcp`. -/
theorem allDoneTcp (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  obtain ⟨wake, -, inTime, past⟩ := c.atRest sending took
  have polled : call.isPoll = true := by
    rw [c.ran.shown.said] at sending
    cases call <;> first | rfl | cases sending
  have onClock := tcp_onClock_poll codeOffsets c.tcpRules_eq c.saw polled c.ordered.valid c.there
    c.stood.with_.records.tcpLog items c.ran.shown
  refine allDone_of_wake onClock (c.stood.tcp.inTime.record.trans (c.stood.tcp.inTime.clock.trans c.later)) ?_ past
  rw [show r.tcpLog ++ (recordsSeen seen items).tcpLog = next.tcpLog from c.records.tcpLog, tcpRules_code,
    c.holds.tcp, c.holds.tcpKey, c.holds.cookieKey, c.holds.mtu]
  exact inTime.tcp

/-- `PollDoes.ip`. -/
theorem allDoneIp (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    AllDone (ipRules s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) ∧
      AllDone (ipDuties s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) := by
  obtain ⟨wake, selected, inTime, past⟩ := c.atRest sending took
  obtain ⟨onClock, onClock'⟩ := c.ipOnClock
  obtain ⟨_, linkRun, -⟩ := c.there.link_wake_before
  obtain ⟨_, ipRun, before⟩ := ip_duties_wake_before c.there
  have before := before.le (selected_le_lower selected linkRun ipRun).2
  have logs : r.ipLog ++ (recordsSeen seen items).ipLog = next.ipLog := c.records.ipLog
  rw [← logs, ← c.holds.ip] at before
  have rules := inTime.ip
  rw [← logs, ← c.holds.ip] at rules
  exact ⟨allDone_of_wake onClock c.ipUntil rules past,
    allDone_of_wake onClock' ((withAsked_latest _ _ _).trans_le c.ipUntil) before past⟩

end CallRan

end StackAccept
