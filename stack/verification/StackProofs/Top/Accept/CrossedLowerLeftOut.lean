import StackProofs.Acceptance.LinkLeftOut
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.StartsWithTicks

/-! # `Crossed.lower` for the records that begin empty

The records of `Replay` leave out the first `n` events of the model's Link log, the ticks of the constructor
(`StartsWithTicks`). The rest is still a log Link's rules allow, with the same crossings, so the clause holds of them
too, at every reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept LinkLayerForm

variable {p : PublicProfile} {n : Nat} {clock : U64}

theorem LowerKept.of_left_out {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
    (reached : PublicReached p state m) (holds : HoldsSettings s m) (starts : StartsWithTicks n clock m)
    (records : RecordsOf n m r) : LowerKept s r := by
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have whole := m.base.linkRfc ▸ reached.crossed.lower.lower
  rw [← List.take_append_drop n m.linkLog] at whole
  have kept := kept_left_out starts.ticks starts.late whole
  have link := kept_of (bySetters_of_kept kept quiet) kept
  rw [← linkEventOf_eq (bySetters_of_kept kept quiet)] at link
  unfold LowerKept linkRules ipRules
  rw [holds.link, holds.ip, records.linkLog, records.linkEvents, records.ipLog, records.ipEvents]
  exact ⟨link, reached.crossed.lower.upper, reached.crossed.lower.linked⟩

#print axioms LowerKept.of_left_out

end StackAcceptJoin
