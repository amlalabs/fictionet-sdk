import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollNetTraceTcpSendMtu
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import StackProofs.Top.Glue.PollPublicTcpSplitSendReplay
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `send_written` is one host call, or none where the table answers by itself. -/
theorem PublicReached.tcp_send_written_ran {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {opens : Usize → Prop} {handle : sockets.TcpHandle} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    TcpTableRan p.tcp p.storage.tcpLayer model.base.mtu opens before.sockets.tcp next := by
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read => (open_resolution_rows_ringWf reached.tcp read).1
  cases TcpSendWrittenCall.of_run p.storage.tcpEntries ran with
  | invalidHandle _ => exact .refl _
  | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
    exact .of_host (by rw [cleared.frame]) (by rw [cleared.frame])
  | @called _ _ _ connection said _ _ _ _ named called _ _ =>
    obtain ⟨conn, read, _⟩ := named.owner p.storage.tcpLayer
    have place := named.row
    obtain ⟨mtu, called'⟩ := tcp_host_call_send_ignores_device_mtu called model.base.mtu
    obtain ⟨octets, rows, _, _, replay, agree, _⟩ := tcp_send_written_replay p.storage.tcpLayer
      p.storage.tcpBuffers
      (host := tcpAtMtu before.sockets.tcp.host model.base.mtu) (.refl _ _) (fun conn at_ => rings _ conn at_)
      (place ▸ read) called'
    refine ⟨⟨[(.inl (.SendWritten connection count false, octets), .inl (said, []))],
      .call (next := { tcpAtMtu next.host model.base.mtu with rows }) trivial nofun ?_
        (.rows agree (.nil _))⟩, .inl mtu, (StackEffect.ClockKept.send_written_leaves rfl).of_run ran⟩
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    rw [replay]
    simp only [Std.bind_ok, uncurry_apply_pair]

/-- `tcpSendWritten` moves a reached state to a reached state. -/
theorem PublicCall.tcpSendWritten_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
      (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran : PublicCall p
      before (before.withTcp next)).Steps model := by
  obtain ⟨⟨_, done⟩, mtu, _⟩ := reached.tcp_send_written_ran (opens := fun _ => False) ran
  exact .tcpRan rfl reached done mtu

#print axioms PublicCall.tcpSendWritten_steps

end StackGlue.Poll
