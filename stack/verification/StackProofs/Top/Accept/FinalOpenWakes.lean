import StackProofs.Top.Accept.FinalWakeArm

/-! # OPEN: the fields of `WakesFor` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `WakesFor`, as `PollSays` asks it of a question for the next poll
(`WakeArm`), for one call of a program, from what stands before it. `tcp` and `ip` are proved
(`WakeTcp.of_call`, `WakeIpBoth.of_call`) and are not here. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem wakeLink (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ t, Deadline (linkRules s) (r.and (recordsSeen seen items)).linkLog t ∨ Deadline (linkDuties s) (r.and (recordsSeen seen items)).linkLog t → Before from_ due t := sorry

theorem wakeLate (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ t, (∀ polled, g.settledAt = some polled → msOf polled ≤ t) →
        Late codeOffsets s (r.and (recordsSeen seen items)) (g.polledAt ++ [(msOf from_, (r.and (recordsSeen seen items)))]) False t → Before from_ due (t + 1) := sorry

theorem wakeNow (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      due = some from_ ∨ NothingLeft codeOffsets s (r.and (recordsSeen seen items)) g False step.addressing from_ := sorry

theorem wakeLater (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ polled, g.settledAt = some polled → msOf polled = msOf from_ → msOf from_ < msOf (2 ^ 63 - 1) →
        ∀ at_, due = some at_ → msOf from_ < msOf at_ := sorry

end StackAccept.FinalOpen
