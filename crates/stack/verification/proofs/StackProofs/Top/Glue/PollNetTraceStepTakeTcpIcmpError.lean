import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `takeTcpIcmpError` moves a reached state to a reached state. -/
theorem PublicCall.takeTcpIcmpError_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.takeTcpIcmpError (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_take_icmp_error] at ran
  obtain ⟨answer', next', ran', read⟩ := tcpSockets_take_icmp_error_returns p.storage.tcpEntries
    before.sockets.tcp handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  refine .quiet rfl (reached.tcpFacade ?_)
  rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
  · rfl
  · rw [written.frame]

#print axioms PublicCall.takeTcpIcmpError_steps

end StackGlue.Poll
