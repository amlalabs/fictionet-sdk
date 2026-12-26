import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.FinalWakeArm

/-! # OPEN: a packet that waits because its next hop may not be asked for yet

NOT PROVED. `wakeSpaced` and `wakeSpacedMessage` are the fields `spaced` and `spacedMessage` of `WakesFor` for one call of a
program: the answer to a question for the next poll is no later than the first millisecond at which a request for the hop may
go. Nothing else is in this file.

They wait for the reading of a hop that has no place in Link's table: Link's next work is then no later than the time a place
is free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem wakeSpaced (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ hop who, Wants codeOffsets s (r.and (recordsSeen seen items)) g step.addressing (msOf from_) hop who →
        NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) hop → ¬ LinkWaits s (r.and (recordsSeen seen items)) hop →
        ∀ t, msOf from_ < t → ¬ NoRequestYet s (r.and (recordsSeen seen items)) t hop → Before from_ due (t + 1) := sorry

theorem wakeSpacedMessage (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      IpNow s (r.and (recordsSeen seen items)) fun st => ∀ f rest, st.q.owed = f :: rest →
        NoRequestYet s (r.and (recordsSeen seen items)) (msOf from_) f.nextHop → ¬ LinkWaits s (r.and (recordsSeen seen items)) f.nextHop →
          ∀ t, msOf from_ < t → ¬ NoRequestYet s (r.and (recordsSeen seen items)) t f.nextHop → Before from_ due (t + 1) := sorry

end StackAccept.FinalOpen
