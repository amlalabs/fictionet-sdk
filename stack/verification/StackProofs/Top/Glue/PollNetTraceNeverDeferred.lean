import LinkLayer.Top.Called.NeverDeferred
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollReturnsNeighbour

/-! # At every state a public trace reaches, the link was never told of a deferral -/

open Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {first last : p.State}

/-- Every public call is a sequence of calls on the link, and `deferred` is none of them. -/
theorem PublicTrace.keeps_linkCalled (calls : PublicTrace p first last)
    (called : LinkLayerTop.LinkCalled 4#usize False first.ifaceState.stack.link) :
    LinkLayerTop.LinkCalled 4#usize False last.ifaceState.stack.link := by
  induction calls with
  | nil => exact called
  | cons call _ ih => exact ih (call.keeps_linkCalled called)

theorem PublicTrace.never_deferred (start : PublicNetStart p first) (calls : PublicTrace p first last) :
    last.ifaceState.stack.link.deferred = .Never :=
  (calls.keeps_linkCalled start.linkCalled).never_deferred

#print axioms PublicTrace.never_deferred

end StackGlue.Poll
