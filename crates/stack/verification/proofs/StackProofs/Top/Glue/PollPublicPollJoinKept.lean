import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import StackProofs.Top.Glue.PollPublicSentBy

/-! # What a step of a poll leaves of the messages IP owes

Some steps never call IP, so its log stays as it was. Others call IP and send none of these
messages, so the log sends what it sent before. -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {T : PollClock} {told : Prop}

/-- IP was not called: it is at the same point, its log is as it was, and no transport asked it
to send. Nor did Link give a place away but for a neighbor heard of. -/
structure PublicBookStill (m next : PublicModel p) : Prop where
  base : next.base = m.base
  owed : next.owed = m.owed
  ipLog : next.ipLog = m.ipLog
  unasked : PublicUnasked m next
  placed : LinkPlaced m next.linkLog

/-- Neither IP nor Link was called. -/
theorem PublicBookStill.same {m next : PublicModel p} (base : next.base = m.base := by rfl) (owed : next.owed = m.owed := by rfl)
    (ipLog : next.ipLog = m.ipLog := by rfl) (ipEvents : next.ipEvents = m.ipEvents := by rfl)
    (linkLog : next.linkLog = m.linkLog := by rfl) : PublicBookStill m next :=
  ⟨base, owed, ipLog, .same ipEvents, .same linkLog⟩

/-- Neither IP nor Link was called, and so their histories are as they were. -/
structure PublicBelowStill (m next : PublicModel p) : Prop extends PublicBookStill m next where
  linkLog : next.linkLog = m.linkLog
  linkEvents : next.linkEvents = m.linkEvents
  ipEvents : next.ipEvents = m.ipEvents

theorem PublicBelowStill.same {m next : PublicModel p} (base : next.base = m.base := by rfl) (owed : next.owed = m.owed := by rfl)
    (ipLog : next.ipLog = m.ipLog := by rfl) (ipEvents : next.ipEvents = m.ipEvents := by rfl)
    (linkLog : next.linkLog = m.linkLog := by rfl) (linkEvents : next.linkEvents = m.linkEvents := by rfl) :
    PublicBelowStill m next :=
  { PublicBookStill.same base owed ipLog ipEvents linkLog with linkLog, linkEvents, ipEvents }

theorem PublicPollRan.weaken {a b : p.State} {m : PublicModel p} {d d' : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan (T := T) (told := told) p a b m d e) (device : ∀ x, d x → d' x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e next → e' next) : PublicPollRan
      (T := T) (told := told) p a b m d' e' := by
  obtain ⟨next, seen, follows, took, frames, bypass, read, over, limit, quiet, timed, at_, here⟩ := ran
  exact ⟨next, seen, follows, device _ took, frames, bypass, read, over, limit, quiet, timed, at_, extra next
    follows.base at_ here⟩

/-- IP sent no message it owed, and no transport asked it to send. -/
structure PublicNoneSent (m next : PublicModel p) : Prop where
  sent : PublicSentStill m next
  unasked : PublicUnasked m next

/-- What a step leaves before a poll sends. IP sent nothing, and Link gave a place away only for a neighbor heard of. -/
structure PublicReceived (m next : PublicModel p) : Prop extends PublicNoneSent m next where
  base : next.base = m.base
  placed : LinkPlaced m next.linkLog

/-- A step that did not call IP sent no message IP owed. -/
theorem PublicBookStill.sent {m next : PublicModel p} (still : PublicBookStill m next) : PublicNoneSent m next := by
  refine ⟨?_, still.unasked⟩
  unfold PublicSentStill
  rw [still.ipLog]

theorem PublicBookStill.received {m next : PublicModel p} (still : PublicBookStill m next) : PublicReceived m next :=
  { still.sent, still with }

end StackGlue.Poll
