import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit

/-! # What a step of a poll leaves of the messages IP owes

Some steps never call IP, so the book of its owed messages stays where it was. Others call
IP and send none of these messages, so the log sends what it sent before. -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What a transport gives IP to send: the request and the transport's octets. -/
abbrev PublicTransportUnit := fictionet_interface_datagrams.IpSend U32 Unit × List U8

/-- Every unit the transports gave IP, in order: the list that
`PublicCrossed.udp_sent_positions` reads. -/
def PublicModel.transportUnits (m : PublicModel p) : List PublicTransportUnit :=
  writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer m.ipEvents)

/-- What passed at IP that gave it no unit from above leaves the list. -/
theorem PublicModel.units_of_events {m next : PublicModel p} {more : List IpEv}
    (events : next.ipEvents = m.ipEvents ++ more)
    (none_ : writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer more) = []) :
    next.transportUnits = m.transportUnits := by
  unfold PublicModel.transportUnits
  rw [events, unlesson_append]
  unfold writtenUnitsAbove at none_ ⊢
  rw [aboves_append, List.filterMap_append, none_, List.append_nil]

/-- The same where no unit came from above at all. -/
theorem PublicModel.units_of_none {m next : PublicModel p} {more : List IpEv}
    (events : next.ipEvents = m.ipEvents ++ more) (none_ : NoUnitAbove more) :
    next.transportUnits = m.transportUnits :=
  PublicModel.units_of_events events (NoUnitAbove.written (fun asked octets here =>
    none_ asked octets (by unfold unlesson at here; exact (List.mem_filter.mp here).1)))

/-- IP was not called: the book of its owed messages is at the same point, and no transport
gave it a unit. -/
structure PublicBookStill (m next : PublicModel p) : Prop where
  owed : next.owed = m.owed
  units : next.transportUnits = m.transportUnits

/-- IP sent no message it owed. -/
def PublicSentStill (m next : PublicModel p) : Prop := ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog

theorem PublicPollRan.weaken {a b : p.State} {m : PublicModel p} {d d' : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan p a b m d e) (device : ∀ x, d x → d' x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e next → e' next) : PublicPollRan p a b m d' e' := by
  obtain ⟨next, seen, follows, took, frames, bypass, read, over, limit, at_, here⟩ := ran
  exact ⟨next, seen, follows, device _ took, frames, bypass, read, over, limit, at_, extra next follows.base at_ here⟩

/-- IP sent no message it owed, and no transport gave it a unit. -/
structure PublicNoneSent (m next : PublicModel p) : Prop where
  sent : PublicSentStill m next
  units : next.transportUnits = m.transportUnits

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
    (at_ : PublicPollAt p before m) (there : PublicPollAt p after next) : PublicNoneSent m next := by
  refine ⟨?_, still.units⟩
  unfold PublicSentStill
  rw [← there.sent, ← at_.sent, still.owed]

end StackGlue.Poll
