import StackProofs.Top.Accept.CallTimes
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.IpRulesOfCode
import StackProofs.Top.Accept.StandsWith
import StackProofs.Acceptance.NotAlone

/-! # The times on IP's record after a call -/

open StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records} {step : Step}

theorem StandsWith.ip_times_after (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen)
    (follows : m.Follows seen next) (there : PublicReached p after next) (shown : StepOf call step) :
    IpTimes s (r.ipLog ++ PublicObservation.ipSteps seen) (msOf step.now) :=
  stands.ipTimes.step (msOf_mono (clocked_of_stands stands.standsAt call shown).after)
    (by rw [ipRules_code, stands.holds.ip]; exact ip_event_time stands.reached saw follows there shown)

end StackAccept
