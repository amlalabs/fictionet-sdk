import StackProofs.Top.Accept.LinkLeftOnly
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.LinkLeft

/-! # `RecordsHold.linkLeft` at every reached state

Every frame Link was given and left alone is a control frame that asked for an answer, left while the places for answers
were all taken. It is said of the records of the whole-stack statement, which begin empty. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept LinkLayerForm

variable {p : PublicProfile} {n : Nat} {clock : U64}

/-- `RecordsHold.linkLeft`, of the records `r`. -/
abbrev LinkLeft (s : Settings) (r : Records) : Prop :=
  LeftOnly (linkRules s) _root_.Link.Calls.linkReading (LinkBusy s) r.linkLog r.linkEvents

theorem LinkLeft.of_reached {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    (reached : PublicReached p state m) (holds : HoldsSettings s m) (starts : StartsWithTicks n clock m)
    (records : RecordsOf n m r) : LinkLeft s r := by
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have whole := m.base.linkRfc ▸ reached.crossed.lower.lower
  rw [← List.take_append_drop n m.linkLog] at whole
  have left := leftOnly_left_out starts.ticks starts.late quiet reached.link_left
  rw [← linkEventOf_eq (bySetters_of_kept (kept_left_out starts.ticks starts.late whole) quiet)] at left
  unfold LinkLeft LinkBusy linkRules
  rw [holds.link, holds.linkAnswers, records.linkLog, records.linkEvents]
  exact left

#print axioms LinkLeft.of_reached

end StackAcceptJoin
