import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec

/-! The IPv6 route cache read by the next transport after the native lower drain. -/

open Aeneas Aeneas.Std Result fictionet_stack Machines
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {D : Type} {im : IpMemory}

/-- A drain which continues to the transport turn has refreshed the IPv6
route cache at the poll clock, after any frames emitted by lower layers. -/
theorem lower_drain_run_continues_last6_fresh
    {driver : device.Device D} {now : fictionet_core.Time}
    {s out : stackOn! lm im} {dev outDev : D} {changed continues marked : Bool}
    (run : LowerDrain driver now s dev changed out outDev continues marked)
    (ready : LowerStackReady s) (clockBound : s.last_now.val < U64.max)
    (continuesRun : continues = true) :
    out.last_now = s.last_now ∧ IpLast6FreshAtPollClock out := by
  induction run with
  | idle step =>
    apply lower_step_nothing_last6_fresh _ step
    rw [callTime_eq_val_of_lt_max clockBound]
    exact ready.ipClock
  | retry step =>
    exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | blocked _ =>
    cases continuesRun
  | sent step _ ih | dropped step _ _ ih =>
    obtain ⟨ready', clock⟩ := lower_step_keeps_ready step ready
    obtain ⟨outClock, fresh⟩ := ih ready' (by rw [clock]; exact clockBound) continuesRun
    exact ⟨outClock.trans clock, fresh⟩

/-- The actual successful lower drain yields the fresh cache on its returned
interface state, without changing the poll clock. -/
theorem lower_drain_continues_last6_fresh
    {driver : device.Device D} {now : fictionet_core.Time}
    {s out : ifaceOn! lm im} {dev outDev : D} {changed marked : Bool}
    (run : iface.egress.InterfaceOf.lower_drain lm.mem im.mem driver s now dev changed =
      ok (true, out, outDev, marked))
    (ready : LowerStackReady s.stack) (clockBound : s.stack.last_now.val < U64.max) :
    out.stack.last_now = s.stack.last_now ∧ IpLast6FreshAtPollClock out.stack :=
  lower_drain_run_continues_last6_fresh (lower_drain_to_run run) ready clockBound rfl

#print axioms lower_drain_run_continues_last6_fresh
#print axioms lower_drain_continues_last6_fresh

end StackGlue.Poll
