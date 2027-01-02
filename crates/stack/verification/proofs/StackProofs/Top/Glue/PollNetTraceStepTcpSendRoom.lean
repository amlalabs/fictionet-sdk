import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import TcpLayer.Top.Calls.SendAnyMtu
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Calls.IoAnswersCore

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `send_room` calls no host; the octets the caller wrote lie in free room. -/
theorem tcp_send_room_calls {p : PublicProfile} {before : p.TcpTable} {mtu : U32} {opens : Usize → Prop}
    {handle : sockets.TcpHandle} {answer : core.result.Result (Slice U8) sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable} {written : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    TcpTableRanCalls p.tcp mtu opens before [] (back (loanReturned answer written)) := by
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
  rw [show tcpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at call
  generalize back (loanReturned answer written) = after at call
  cases call with
  | invalidHandle | noConnection | notSending => exact .refl _
  | full _ _ _ lent =>
    exact ⟨.room (TcpTop.send_room_any_mtu lent mtu) rfl (.nil _), .inl (TcpTop.send_room_keeps_mtu lent _), rfl⟩
  | @room _ _ _ _ _ second _ _ _ _ lent _ left _ =>
    rw [left]
    exact ⟨.room (written := some (written, second)) (TcpTop.send_room_any_mtu lent mtu) (by simp [length _ rfl]) (.nil _),
      .inl (TcpTop.send_room_keeps_mtu lent _), rfl⟩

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
  exact .tcpRan rfl reached rfl (tcp_send_room_calls (opens := fun _ => False) ran length)

#print axioms PublicCall.tcpSendRoom_steps

end StackGlue.Poll
