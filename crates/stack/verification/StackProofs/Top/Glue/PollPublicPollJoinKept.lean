import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit

/-! # What a step of a poll leaves of the messages IP owes

Some steps never call IP, so its log stays as it was. Others call IP and send none of these
messages, so the log sends what it sent before. -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {T : U64} {told : Prop}

/-- IP was not called: it is at the same point, its log is as it was, and no transport gave it a
unit. Nor did Link give a place away but for a neighbor heard of. -/
structure PublicBookStill (m next : PublicModel p) : Prop where
  base : next.base = m.base
  owed : next.owed = m.owed
  ipLog : next.ipLog = m.ipLog
  units : next.transportUnits = m.transportUnits
  placed : LinkPlaced m next.linkLog

/-- Neither IP nor Link was called. -/
theorem PublicBookStill.same {m next : PublicModel p} (base : next.base = m.base := by rfl) (owed : next.owed = m.owed := by rfl)
    (ipLog : next.ipLog = m.ipLog := by rfl) (units : next.transportUnits = m.transportUnits := by rfl)
    (linkLog : next.linkLog = m.linkLog := by rfl) : PublicBookStill m next :=
  ⟨base, owed, ipLog, units, .same linkLog⟩

/-- IP sent no message it owed. -/
def PublicSentStill (m next : PublicModel p) : Prop := ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog

theorem PublicPollRan.weaken {a b : p.State} {m : PublicModel p} {d d' : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan (T := T) (told := told) p a b m d e) (device : ∀ x, d x → d' x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e next → e' next) : PublicPollRan
      (T := T) (told := told) p a b m d' e' := by
  obtain ⟨next, seen, follows, took, frames, bypass, read, over, limit, quiet, timed, at_, here⟩ := ran
  exact ⟨next, seen, follows, device _ took, frames, bypass, read, over, limit, quiet, timed, at_, extra next
    follows.base at_ here⟩

/-- What tells of the step may say less. -/
theorem PublicPollRan.tells {a b : p.State} {m : PublicModel p} {d : List (PublicDeviceEvent p.D) → Prop}
    {e : PublicModel p → Prop} {told' : Prop} (ran : PublicPollRan (T := T) (told := told) p a b m d e)
    (tells : told → told') : PublicPollRan (T := T) (told := told') p a b m d e :=
  let ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here⟩ := ran
  ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet.tells tells, timed, there, here⟩

/-- IP sent no message it owed, and no transport gave it a unit. -/
structure PublicNoneSent (m next : PublicModel p) : Prop where
  sent : PublicSentStill m next
  units : next.transportUnits = m.transportUnits

/-- What a step leaves before a poll sends. IP sent nothing, and Link gave a place away only for a neighbor heard of. -/
structure PublicReceived (m next : PublicModel p) : Prop extends PublicNoneSent m next where
  base : next.base = m.base
  placed : LinkPlaced m next.linkLog

/-- The first of two facts at the state where a step returned. -/
theorem PublicPollRan.first {a b : p.State} {m : PublicModel p} {d : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan (T := T) (told := told) p a b m d fun next => e next ∧ e' next) :
      PublicPollRan (T := T) (told := told) p a b m d e :=
  let ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here⟩ := ran
  ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here.1⟩

/-- The step alone. -/
theorem PublicPollRan.alone {a b : p.State} {m : PublicModel p} {d : List (PublicDeviceEvent p.D) → Prop}
    {e : PublicModel p → Prop} (ran : PublicPollRan (T := T) (told := told) p a b m d e) : PublicPollRan (T
    := T) (told := told) p a b m d :=
  let ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, _⟩ := ran
  ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, trivial⟩

/-- A step that did not call IP sent no message IP owed. -/
theorem PublicBookStill.sent {m next : PublicModel p} (still : PublicBookStill m next) : PublicNoneSent m next := by
  refine ⟨?_, still.units⟩
  unfold PublicSentStill
  rw [still.ipLog]

theorem PublicBookStill.received {m next : PublicModel p} (still : PublicBookStill m next) : PublicReceived m next :=
  { still.sent, still with }

end StackGlue.Poll
