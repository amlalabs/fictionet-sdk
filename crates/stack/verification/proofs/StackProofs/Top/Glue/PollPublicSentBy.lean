import StackProofs.Top.Glue.PollNetTraceIpBook
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! # The owed messages that IP's log sent in the steps of a call -/

open Aeneas Aeneas.Std
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m mid next : PublicModel p} {a b steps : List (IpStepMade p.ip p.TransportTurn)}

/-- IP sent no message it owed. -/
def PublicSentStill (m next : PublicModel p) : Prop := ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog

/-- IP's log went on, and the owed messages it sent since are those of the calls of `steps`. -/
def PublicSentBy (m next : PublicModel p) (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop :=
  ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog ++ ipCallsSent (ipCallsOf steps)

/-- The events that IP's log gained send none. -/
theorem PublicSentStill.more {events : List IpNativeRoutedEv} (added : next.ipLog = m.ipLog ++ events)
    (none_ : ipOwedOutputs events = []) : PublicSentStill m next := by
  rw [PublicSentStill, added, ipOwedOutputs_append, none_, List.append_nil]

theorem PublicSentStill.trans (first : PublicSentStill m mid) (then_ : PublicSentStill mid next) : PublicSentStill m next :=
  Eq.trans then_ first

theorem PublicSentStill.no_steps (silent : PublicSentStill m next) : PublicSentBy m next [] :=
  Eq.trans silent (List.append_nil _).symm

theorem PublicSentStill.by_ (silent : PublicSentStill m next) (still : ∀ call ∈ ipCallsOf steps, call.Still) :
    PublicSentBy m next steps := by
  rw [PublicSentBy, ipCallsSent_still still, List.append_nil]; exact silent

theorem PublicSentBy.silent (sent : PublicSentBy m next steps) (still : ∀ call ∈ ipCallsOf steps, call.Still) :
    PublicSentStill m next := by
  rwa [PublicSentBy, ipCallsSent_still still, List.append_nil] at sent

theorem PublicSentBy.trans (first : PublicSentBy m mid a) (then_ : PublicSentBy mid next b) : PublicSentBy m next (a ++ b) := by
  unfold PublicSentBy at *
  rw [then_, first, ipCallsOf_append, ipCallsSent_append, List.append_assoc]

end StackGlue.Poll
