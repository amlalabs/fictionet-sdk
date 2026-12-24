import StackProofs.Top.Accept.CallItems
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # The last join: the step of the model that the native code of a call made

Every public call from a reached state has a step that its native code made (`Saw`), in the order of its device
calls (`Ordered`), which shows what the law of the call says of the logs of IP and Link (`LowerShown`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem call_saw {p : PublicProfile} {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) :
    ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
      call.LowerShown seen ∧ PublicReached p after next :=
  let ⟨next, seen, entries, calls, saw, ordered, there⟩ := public_call_saw reached call
  ⟨next, seen, entries, calls, saw, ordered, saw.lowerShown, there⟩

#print axioms call_saw

end StackAccept
