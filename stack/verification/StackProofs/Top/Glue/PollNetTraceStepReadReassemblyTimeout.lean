import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readReassemblyTimeout` moves a reached state to a reached state. -/
theorem PublicCall.readReassemblyTimeout_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : U64}
      (ran : Stack.reassembly_timeout_ms before.ifaceState.stack = ok answer) :
    (PublicCall.readReassemblyTimeout (p := p) (before := before) answer ran : PublicCall p before before).Steps
      model := .quiet rfl reached

#print axioms PublicCall.readReassemblyTimeout_steps

end StackGlue.Poll
