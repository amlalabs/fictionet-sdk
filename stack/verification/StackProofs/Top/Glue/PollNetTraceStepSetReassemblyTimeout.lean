import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicPollJoinTimeout

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReassemblyTimeout` shows one event of IP, the setting in whole milliseconds with its answer; the call
IP heard from above; and its refusal when the answer is no. -/
theorem PublicCall.setReassemblyTimeout_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timeout : time.Duration} {answer : Bool} {next : Stack p.R p.MB}
      (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next)) :
    ∃ after, (PublicCall.setReassemblyTimeout (p := p) (before := before) timeout answer next ran : PublicCall p before
        (before.withStack next)).Valid p model after
          (lowerSeen p [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
            (timeoutCalls (StackEffect.millis timeout) answer)) ∧
      PublicReached p (before.withStack next) after :=
  reached.timeout_set ran rfl rfl

#print axioms PublicCall.setReassemblyTimeout_shows

end StackGlue.Poll
