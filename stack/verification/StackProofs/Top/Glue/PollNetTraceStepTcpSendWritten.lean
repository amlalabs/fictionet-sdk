import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollNetTraceTcpSendMtu
import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import StackProofs.Top.Glue.PollPublicTcpSplitSendReplay
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpSendWritten` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.tcpSendWritten_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
      (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran : PublicCall p
      before (before.withTcp next)).SocketSteps model := by
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read => (open_resolution_rows_ringWf reached.tcp read).1
  have idle : next.host = before.sockets.tcp.host → _ := fun host =>
    (PublicCall.SocketSteps.quiet (call := .tcpSendWritten handle minted count answer next ran) rfl
    (reached.tcpFacade host))
  cases TcpSendWrittenCall.of_run p.storage.tcpEntries ran with
  | invalidHandle _ => exact idle rfl
  | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
    exact idle (by rw [cleared.frame])
  | @called _ _ _ connection said _ _ _ _ named called _ _ =>
    obtain ⟨conn, read, _⟩ := named.owner
    have place := named.row
    obtain ⟨mtu, called'⟩ := tcp_host_call_send_ignores_device_mtu called model.base.mtu
    obtain ⟨octets, rows, _, _, replay, agree, _⟩ := tcp_send_written_replay p.storage.tcpLayer
      p.storage.tcpBuffers
      (host := tcpAtMtu before.sockets.tcp.host model.base.mtu) (.refl _ _) (fun conn at_ => rings _ conn at_)
      (place ▸ read) called'
    refine .tcpRan rfl reached (calls := [(.inl (.SendWritten connection count false, octets), .inl (said, []))])
      (.call (now := before.sockets.tcp.now) (next := { tcpAtMtu next.host model.base.mtu with rows }) trivial ?_
        (.rows agree (.nil _))) (.inl mtu)
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    rw [replay]
    simp only [Std.bind_ok, uncurry_apply_pair]

#print axioms PublicCall.tcpSendWritten_socket_steps

end StackGlue.Poll
