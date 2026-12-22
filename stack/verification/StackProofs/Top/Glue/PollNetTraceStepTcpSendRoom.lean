import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `tcpSendRoom` moves a reached state to a reached state. It shows no step of Link, none of IP, and of UDP
none that copies the configuration. -/
theorem PublicCall.tcpSendRoom_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Slice U8) sockets.tcp.SendError} {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    {written : Slice U8}
      (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length : PublicCall
      p before (before.withTcp (back (loanReturned answer written)))).SocketSteps model := by
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read => (open_resolution_rows_ringWf reached.tcp read).1
  cases answer with
  | Err refusal =>
    obtain ⟨host, agree⟩ := tcp_send_room_refused_rows_agree p.storage.tcpLayer p.storage.tcpBuffers rings ran
      (.Err refusal)
    have same : tcpAtMtu (back (.Err refusal)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Err refusal)).host.rows } := by
      rw [host]
    exact .tcpRan rfl reached (calls := []) (.rows agree (same ▸ .nil _)) (.inl (congrArg (·.device_mtu) host))
  | Ok lent =>
    have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) (back (.Ok written)) :=
      .of_run p.storage.tcpEntries ran
    obtain ⟨_, _, _, _, _, _, _, filled, held⟩ := call.filled p.storage.tcpLayer rings (length lent rfl)
    have same : tcpAtMtu (back (.Ok written)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Ok written)).host.rows } := by
      rw [filled.host]
    exact .tcpRan rfl reached (calls := []) (.room ⟨held.1, held.2, held.3⟩ (same ▸ .nil _)) (.inl (congrArg
      (·.device_mtu) filled.host))

#print axioms PublicCall.tcpSendRoom_socket_steps

end StackGlue.Poll
