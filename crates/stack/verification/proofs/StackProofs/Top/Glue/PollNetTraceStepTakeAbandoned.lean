import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `takeAbandoned` moves a reached state to a reached state. -/
theorem PublicCall.takeAbandoned_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result U64
      sockets.InvalidHandle} {next : p.TcpTable}
      (ran : sockets.calls.TcpCallsMutATcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.takeAbandoned (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withTcp next)).StepsSaw model := by
  rw [StackEffect.tcp_view_take_abandoned] at ran
  obtain ⟨answer', next', ran', read⟩ := tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp
    handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  refine .quiet rfl (reached.tcpFacade ?_)
  rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
  · rfl
  · rw [written.frame]

#print axioms PublicCall.takeAbandoned_steps

end StackGlue.Poll
