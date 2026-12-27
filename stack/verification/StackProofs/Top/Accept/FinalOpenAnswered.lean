import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what could go to a neighbor went before Link gave up its place

NOT PROVED. `answered` is the field of that name of `PollDoes`, for a poll that sends. The code turns to the lookups that
would take the place of a neighbor with a link address only when nothing else can go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}

theorem answered (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (sending : sends step.call = true)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (room : ¬ step.noRoom)
    (tcpNow : Nat) (a : _root_.Link.Nd.Ip6) (who : Sender) :
    ¬ LeftBehind codeOffsets s r (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (recordsSeen seen items) step.addressing (msOf step.now) a who := sorry

end StackAccept.FinalOpen
