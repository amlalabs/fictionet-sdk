import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import TcpLayer.Top.Calls.RowTakesSend
import TcpLayer.Top.Calls.SendAnyMtu
import TcpLayer.Top.Calls.SendReturns

/-! # `send_slice` and `send_room` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

theorem PublicReached.tcpSendSlice_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (data : Slice U8) :
    (PublicAsk.tcpSendSlice handle minted data : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_send_slice]
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp_data.TcpSockets.send_slice
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨dropped, drops, live⟩ : ∃ dropped, (if before.sockets.tcp.room_given = true then
        sockets.tcp_calls.TcpSockets.drop_room p.tcp before.sockets.tcp slot else ok before.sockets.tcp) = ok dropped ∧
        TcpTableLive p m dropped := by
      split
      · obtain ⟨dropped, drops⟩ := tcp_drop_room_returns before.sockets.tcp slot
        exact ⟨dropped, drops, reached.tcpLive.of_host (tcp_drop_room_host drops)⟩
      · exact ⟨_, rfl, reached.tcpLive⟩
    obtain ⟨_, _, rel⟩ := live
    obtain ⟨answer, next, writes⟩ : ∃ answer next, stream.Tcp.write_send_at _ dropped.host dropped.now slot data =
        ok (answer, next) :=
      have ⟨_, _, ran⟩ := TcpTop.write_send_at_returns rel dropped.now slot data
      ⟨_, _, TcpTop.write_send_at_any_mtu ran dropped.host.device_mtu⟩
    simp only [drops, writes, Std.bind_ok, uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input]
    cases answer with
    | Err _ => exact ⟨_, rfl⟩
    | Ok count =>
      simp only [core.slice.Slice.is_empty, Std.bind_ok]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

theorem TcpTableLive.send_name (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ answer, sockets.tcp_calls.TcpSockets.send_name p.tcp one at_ = ok answer := by
  unfold sockets.tcp_calls.TcpSockets.send_name
  obtain ⟨nm, named⟩ := tcp_name_at_returns one at_
  simp only [named, Std.bind_ok]
  cases nm with
  | none => exact ⟨_, rfl⟩
  | some nm =>
    obtain ⟨status, reads⟩ := live.layer_status nm
    simp only [reads, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem PublicReached.tcpSendRoom_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.tcpSendRoom handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_send_room]
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok r by
    obtain ⟨⟨answer, back⟩, run⟩ := returns
    exact ⟨answer, back, run⟩
  unfold sockets.tcp_data.TcpSockets.send_room
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨said, named⟩ := reached.tcpLive.send_name slot
    simp only [named, Std.bind_ok]
    cases said with
    | Err _ => exact ⟨_, rfl⟩
    | Ok nm =>
      obtain ⟨_, held⟩ := tcp_row_read before.sockets.tcp slot
      obtain ⟨takes, asked, -⟩ := TcpTop.row_takes_send_iff p.storage.tcpLayer held
      obtain ⟨_, _, rel⟩ := reached.tcpLive
      obtain ⟨room, back, rooms⟩ : ∃ room back, stream.Tcp.send_room _ before.sockets.tcp.host nm = ok (room, back) :=
        have ⟨_, _, ran⟩ := TcpTop.send_room_returns rel nm
        ⟨_, _, TcpTop.send_room_any_mtu ran before.sockets.tcp.host.device_mtu⟩
      obtain ⟨entries, put, _, borrow, _⟩ := p.storage.tcpEntries before.sockets.tcp.entries
      simp only [asked, rooms, borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
      cases takes with
      | false => exact ⟨_, rfl⟩
      | true =>
        rcases room with _ | ⟨first, second⟩
        · exact ⟨_, rfl⟩
        · simp only [core.slice.Slice.is_empty, Std.bind_ok, ↓reduceIte]
          change ∃ r, (if decide (first.length = 0) = true then _ else _) = ok r
          by_cases empty : decide (first.length = 0) = true
          · exact ⟨_, ite_eq_left empty⟩
          · rw [ite_eq_right empty]
            cases entries[slot]? <;> exact ⟨_, rfl⟩

end StackGlue.Poll
