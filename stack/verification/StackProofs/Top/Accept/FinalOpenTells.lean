import StackProofs.Top.Accept.FinalStands

/-! # OPEN: `PollDoes` of one call

NOT PROVED. `late` is the field of `PollDoes` for a poll in which the device refused a frame: false of the code, which then
runs neither IP's timers nor TCP's behind that frame. It is also FALSE AS TYPED (#1457): `recordsSeen` never holds Link's
`deferred`, since the stack does not tell Link that the device refused a frame, and without it `Late.link` counts a frame that
was due and could not go. The text can be met by records that end such a poll with Link's `deferred`; `late` is to be stated
for those, and what later polls then ask of that record is not proved. `Late.ended` waits for #1456. Nothing else is in this
file.

The other fields of `PollDoes` are not here. `link`, `ip` and `tcp` are proved (`CallRan.allDoneLink`, `allDoneIp`,
`allDoneTcp`). When the device took every frame, `late` rests on `not_late_at_rest` (`Stood.late`) and `left` on the lemmas of
`FinalOpenRest` (`Stood.left`); when it refused one, `left` is proved (`left_of_refused`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem late (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true)
    (refused : step.refused ≠ []) :
    ¬ Late codeOffsets s (r.and (recordsSeen seen items)) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)).polledAt step.noRoom (msOf step.now) := sorry

end StackAccept.FinalOpen
