import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.KeepsJoined

/-! # OPEN: `Tells`, `PollDoes` and the ledger after one call

NOT PROVED. `tells` is the clause `Tells` of `Replay.next` for one call of a program, with the arm of its one "or" that the
native state names (`DraftAsPlaced`). `late` is the field of `PollDoes` for a poll in which the device refused a frame: false
of the code, which then runs neither IP's timers nor TCP's behind that frame. `keepsProgram` is the ledger after the call (`KeepsProgram`, the part of what
stands that is not proved for every call) for `poll` and `poll_egress`; the other calls have it (`keepsProgram_joined`).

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

theorem tells (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∃ told, Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧ DraftAsPlaced after.sockets told step.call := sorry

theorem late (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true)
    (refused : step.refused ≠ []) :
    ¬ Late codeOffsets s (r.and (recordsSeen seen items)) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)).polledAt step.noRoom (msOf step.now) := sorry

theorem keepsProgram (s : Settings) {before after : p.State} (call : PublicCall p before after)
    (polls : ledgerJoined (shownBy call) = false) : KeepsProgram codeOffsets s call := sorry

end StackAccept.FinalOpen
