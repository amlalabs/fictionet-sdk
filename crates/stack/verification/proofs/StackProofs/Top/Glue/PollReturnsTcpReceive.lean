import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpReadInto
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicTcpPeekConsume
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import TcpLayer.Top.Calls.ReadReturns
import TcpLayer.Top.Calls.Readable

/-! # `consume` and `recv_slice` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

theorem TcpTableLive.read_into (live : TcpTableLive p m one) (at_ : Usize) (out : Slice U8) :
    ∃ r, sockets.tcp_data.TcpSockets.read_into p.tcp one at_ out = ok r := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, _, _, reads⟩ := TcpTop.read_recv_at_returns rel rfl one.now at_ out
  exact StackEffect.tcpSockets_read_into_returns p.storage.tcpEntries tcp_recv_error_returns ⟨_, reads⟩

theorem PublicReached.tcpRecvSlice_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.tcpRecvSlice handle minted out : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_recv_slice]
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨_, ready⟩ := tcp_row_ready_returns before.sockets.tcp slot
    simp only [ready, Std.bind_ok]
    split
    · exact reached.tcpLive.read_into slot out
    · obtain ⟨said, named⟩ := tcp_recv_name_returns before.sockets.tcp slot
      simp only [named, Std.bind_ok]
      cases said with
      | Err _ =>
        simp only [Library.result_branch_err, Library.result_residual_same, Std.bind_ok]
        exact ⟨_, rfl⟩
      | Ok nm =>
        obtain ⟨_, ends⟩ := tcp_recv_empty_returns before.sockets.tcp nm
        simp only [Library.result_branch_ok, Std.bind_ok, ends]
        exact ⟨_, rfl⟩

theorem TcpTableLive.consume_returns (live : TcpTableLive p m one) (handle : sockets.TcpHandle) (count : Usize) :
    ∃ answer next, sockets.tcp_data.TcpSockets.consume p.tcp one handle count = ok (answer, next) := by
  suffices returns : ∃ answer next, StackEffect.TcpConsumeRun p.tcp one handle count answer next by
    obtain ⟨answer, next, run⟩ := returns
    exact ⟨answer, next, StackEffect.tcpSockets_consume_effect.mpr run⟩
  obtain ⟨found, read⟩ := tcp_row_of_returns one handle
  cases found with
  | Err _ => exact ⟨_, _, .badHandle read⟩
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns one slot
    cases said with
    | Err _ => exact ⟨_, _, .noConnection read named⟩
    | Ok nm =>
      by_cases none_ : count = 0#usize
      · exact ⟨_, _, .zero read named none_⟩
      obtain ⟨first, second, runs, small⟩ := live.readable_small nm
      obtain ⟨shown, showed⟩ := StackEffect.tcpSockets_shown_at_returns p.storage.tcpEntries slot one
      by_cases fits : StackEffect.TcpGiven first second shown count
      · obtain ⟨_, written⟩ := StackEffect.tcpSockets_set_shown_returns p.storage.tcpEntries slot
          (core.num.Usize.saturating_sub shown count) one
        obtain ⟨_, _, ran⟩ := live.host_call one.now (.ReceiveRead nm count) nofun nofun
        exact ⟨_, _, .taken read named none_ runs small showed fits written ran⟩
      · exact ⟨_, _, .tooMany read named runs small showed fits⟩

theorem PublicReached.tcpConsume_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (count : Usize) :
    (PublicAsk.tcpConsume handle minted count : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_consume]
  exact reached.tcpLive.consume_returns handle count

end StackGlue.Poll
