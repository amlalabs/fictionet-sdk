import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Calls.IoAnswersCore

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `send_room` calls no host; the octets the caller wrote lie in free room. -/
theorem PublicReached.tcp_send_room_calls {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {opens : Usize → Prop} {handle : sockets.TcpHandle}
    {answer : core.result.Result (Slice U8) sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable} {written : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    TcpTableRanCalls p.tcp p.storage.tcpLayer model.base.mtu opens before.sockets.tcp []
      (back (loanReturned answer written)) := by
  have clock := (((StackEffect.Kept.send_room_leaves (tcp := p.tcp) (StackEffect.Kept.TableKept.refl _)).of_run ran)
      (loanReturned answer written)).clock
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read owned => (TcpTop.row_wf_of_rel reached.tcp.1 read owned).1
  cases answer with
  | Err refusal =>
    obtain ⟨host, agree⟩ := tcp_send_room_refused_rows_agree p.storage.tcpLayer p.storage.tcpBuffers rings ran
      (.Err refusal)
    have same : tcpAtMtu (back (.Err refusal)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Err refusal)).host.rows } := by
      rw [host]
    exact ⟨.rows agree (same ▸ .nil _), .inl (congrArg (·.device_mtu) host), clock⟩
  | Ok lent =>
    have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) (back (.Ok written)) :=
      .of_run p.storage.tcpEntries ran
    obtain ⟨_, _, _, _, _, _, _, filled, held⟩ := call.filled p.storage.tcpLayer rings (length lent rfl)
    have same : tcpAtMtu (back (.Ok written)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Ok written)).host.rows } := by
      rw [filled.host]
    exact ⟨.room ⟨held.1, held.2, held.3⟩ (same ▸ .nil _), .inl (congrArg (·.device_mtu) filled.host), clock⟩

/-- `tcpSendRoom` moves a reached state to a reached state. -/
theorem PublicCall.tcpSendRoom_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result
    (Slice U8) sockets.tcp.SendError} {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    {written : Slice U8}
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length : PublicCall
      p before (before.withTcp (back (loanReturned answer written)))).StepsSaw model := by
  rw [StackEffect.tcp_view_send_room] at ran
  exact .tcpRan rfl reached rfl (reached.tcp_send_room_calls (opens := fun _ => False) ran length)

#print axioms PublicCall.tcpSendRoom_steps

end StackGlue.Poll
