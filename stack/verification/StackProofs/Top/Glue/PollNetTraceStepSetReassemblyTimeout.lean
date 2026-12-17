import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicPollJoinTimeout

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReassemblyTimeout` moves a reached state to a reached state, for any timeout: what is open
keeps the one it was opened under. -/
theorem PublicCall.setReassemblyTimeout_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {ms : U64} {next : Stack p.R p.MB}
      (ran : Stack.set_reassembly_timeout_ms before.ifaceState.stack ms = ok next) :
    (PublicCall.setReassemblyTimeout (p := p) (before := before) ms next ran : PublicCall p before
    (before.withStack next)).Steps model :=
  reached.timeout_set ran rfl rfl

#print axioms PublicCall.setReassemblyTimeout_steps

end StackGlue.Poll
