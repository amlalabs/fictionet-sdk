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
  unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit at ran
  simp only [Std.bind_ok] at ran
  cases Library.ok_inj ran
  obtain ⟨⟨lower, ready, sources, anyIpCopied, sizesCopied, medium, marked, deviceMtu, maxTime, timeRead, installed,
    owed⟩, tcp, udp, crossed, synced⟩ := reached
  exact .receiveLimit ⟨⟨lower, ⟨ready.1, ready.2, ready.3⟩, ⟨sources.1, sources.2, sources.3, sources.4⟩, anyIpCopied,
    sizesCopied, medium, marked, deviceMtu, maxTime, timeRead, installed, owed⟩, tcp,
    ⟨udp.carrier, udp.aligned, udp.ledger, udp.rooms⟩, crossed, synced⟩

#print axioms PublicCall.setReceiveLimit_steps

end StackGlue.Poll
