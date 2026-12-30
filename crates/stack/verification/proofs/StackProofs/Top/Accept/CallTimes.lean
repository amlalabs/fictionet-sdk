import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollNetTraceStepLowerStamped

/-! # The time of what a call puts on the records of Link and IP -/

open Machines
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

open StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {step : Step}

/-- What the call added to the model's log of Link is on its clock at the time of the step, and what it added to IP's has
that time. -/
theorem lower_stamped (reached : PublicReached p before m) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (there : PublicReached p after next) (shown : StepOf call step) :
    ∃ T, callTime T = msOf step.now ∧ Machines.Calls.Stamped m.linkRules m.linkLog T next.linkLog ∧ PublicIpAt m T next.ipLog := by
  cases kind : call.isPoll with
  | true =>
    have clock := (saw.of_poll kind).2
    exact ⟨_, callTime_after there shown, clock.link, clock.ip⟩
  | false => exact ⟨_, callTime_before reached kind shown, saw.lowerStamped kind follows reached there⟩

/-- An event that the call put on IP's record has the time of the step. -/
theorem ip_event_time (reached : PublicReached p before m) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (there : PublicReached p after next) (shown : StepOf call step) :
    ∀ e ∈ PublicObservation.ipSteps seen, ∀ t, IpLayerTop.ipNativeRoutedTime m.base.ipCfg e = some t → t = msOf step.now := by
  intro e here t time
  obtain ⟨T, now, -, es, grown, at_, -⟩ := lower_stamped reached saw follows there shown
  obtain rfl := List.append_cancel_left (follows.ipLog.symm.trans grown)
  exact (at_ e here t time).trans now

end StackAccept
