import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderJoin

/-! # The step a public call made, with its device calls

One step for one call: the one its native code made (`PublicCall.Saw`), with every device call of the same run
in order, to a model the state after is reached at. -/

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_call_saw {p : PublicProfile} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after)
    (one : call.onListener = false) :
    ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
      PublicReached p after next :=
  call.saw_ordered reached fun _ => public_call_stepsSaw call one reached

#print axioms public_call_saw

end StackGlue.Poll
