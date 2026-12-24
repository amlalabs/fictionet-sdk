import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReceiveLimit` moves a reached state to a reached state. -/
theorem PublicCall.setReceiveLimit_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {limit : Usize} {next : Stack p.R p.MB}
      (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran : PublicCall p before
    (before.withStack next)).StepsSaw model := by
  have called := StackStep.keeps_linkCalled (.set_receive_limit ran) reached.lower.called
  unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit at ran
  simp only [Std.bind_ok] at ran
  cases Library.ok_inj ran
  have lower := reached.lower
  exact .receiveLimit { reached with
    lower := { lower with
      lower := lower.lower
      ready := ⟨lower.ready.linkDue, lower.ready.linkClock, lower.ready.ipClock⟩
      sources := { lower.sources with }
      called
      held := lower.held.of_same }
    tcp := reached.tcp
    udp := { reached.udp with } }

#print axioms PublicCall.setReceiveLimit_steps

end StackGlue.Poll
