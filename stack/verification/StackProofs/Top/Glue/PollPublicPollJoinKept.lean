import StackProofs.Top.Glue.PollPublicPollJoinState

/-! # What a step of a poll leaves of the messages IP owes

Some steps never call IP, so the book of its owed messages stays where it was. Others call
IP and send none of these messages, so the log sends what it sent before. -/

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- IP was not called: the book of its owed messages is at the same point. -/
def PublicBookStill (m next : PublicModel p) : Prop := next.owed = m.owed

/-- IP sent no message it owed. -/
def PublicSentStill (m next : PublicModel p) : Prop := ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog

/-- The first of two facts at the state where a step returned. -/
theorem PublicPollRan.first {a b : p.State} {m : PublicModel p} {d : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan p a b m d fun next => e next ∧ e' next) : PublicPollRan p a b m d e :=
  let ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, here⟩ := ran
  ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, here.1⟩

/-- The step alone. -/
theorem PublicPollRan.alone {a b : p.State} {m : PublicModel p} {d : List (PublicDeviceEvent p.D) → Prop}
    {e : PublicModel p → Prop} (ran : PublicPollRan p a b m d e) : PublicPollRan p a b m d :=
  let ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, _⟩ := ran
  ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, trivial⟩

/-- What the log has sent is what the book has sent. -/
theorem PublicPollAt.sent {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) :
    m.owed.book.sent = ipOwedOutputs m.ipLog := at_.lower.owed.sent

/-- A step that did not call IP sent no message IP owed. -/
theorem PublicBookStill.sent {before after : p.State} {m next : PublicModel p} (still : PublicBookStill m next)
    (at_ : PublicPollAt p before m) (there : PublicPollAt p after next) : PublicSentStill m next := by
  unfold PublicSentStill
  rw [← there.sent, ← at_.sent, show next.owed = m.owed from still]

end StackGlue.Poll
