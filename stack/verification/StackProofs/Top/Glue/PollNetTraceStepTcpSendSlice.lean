import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Join.Released

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpSendSlice` moves a reached state to a reached state. -/
theorem PublicCall.tcpSendSlice_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.SendError} {next : p.TcpTable}
      (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran : PublicCall p before
    (before.withTcp next)).Steps model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_send_slice_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    p.storage.tcpBuffers (fun _ _ place => ⟨(open_resolution_rows_ringWf reached.tcp place).1,
      reached.tcp.owned_of_send place⟩) ran
  exact PublicCall.SocketSteps.steps (.tcpRan rfl reached done mtu)

#print axioms PublicCall.tcpSendSlice_steps

end StackGlue.Poll
