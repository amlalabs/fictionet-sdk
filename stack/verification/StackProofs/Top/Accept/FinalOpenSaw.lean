import StackProofs.Top.Accept.CallItems
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # The native step and UDP items of a public call

The public call receipt gives one model step, its observations, and the device call order.
The lower-layer evidence and UDP items are read from that step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

theorem call_saw {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) :
    ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
      call.LowerShown seen ∧ PublicReached p after next :=
  let ⟨next, seen, entries, calls, saw, ordered, there⟩ := public_call_saw reached call
  ⟨next, seen, entries, calls, saw, ordered, saw.lowerShown, there⟩

theorem call_items {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (_reached : PublicReached p before m) (saw : call.Saw m next seen)
    (_valid : call.Valid p m next seen) (_there : PublicReached p after next) :
    ∃ items, UdpItemsOf (PublicObservation.udps seen) items :=
  StackAccept.call_items saw

#print axioms call_saw
#print axioms call_items

end StackAccept.FinalOpen
