import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Lemmas.Data.Ring.FreeRunsWriteSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Top.Calls.RowTakesSend

/-! # `send_slice` and `send_room` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem TcpTableLive.write_send_at (live : TcpTableLive p m one) (now : U64) (at_ : Usize) (data : Slice U8) :
    ∃ answer next, stream.Tcp.write_send_at TcpMem one.host now at_ data = ok (answer, next) := by
  suffices returns : ∃ r, stream.Tcp.write_send_at TcpMem one.host now at_ data = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold stream.Tcp.write_send_at
  obtain ⟨found, back, read, borrow⟩ := p.storage.tcpLayer.rows.1 one.host.rows at_
  simp only [borrow, Std.bind_ok, uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    simp only [TcpEffect.send_refusal_eq, Std.bind_ok]
    cases TcpEffect.sendRefusal row with
    | some error =>
      obtain ⟨said, named⟩ := tcp_error_returns error
      simp only [named, Std.bind_ok]
      exact ⟨_, rfl⟩
    | none =>
      obtain ⟨past, limits⟩ : ∃ past, user.Conn.send_past_limit (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
          (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
          (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row = ok past := by
        unfold user.Conn.send_past_limit ring.Ring.capacity
        simp only [(bufLaw p.storage.tcpLayer).as_ref, Std.bind_ok, lift]
        exact ⟨_, rfl⟩
      obtain ⟨count, buffer, writes, _⟩ := TcpLayerTopDataRing.ring_write_spec (bufLaw p.storage.tcpLayer)
        row.send_buffer data (live.rings read).1
      simp only [limits, writes, Std.bind_ok, uncurry_apply_pair]
      split
      · exact ⟨_, rfl⟩
      · split
        · simp only [TcpEffect.text_held_eq, TcpEffect.text_untimed_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok,
            uncurry_apply_pair]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩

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
    obtain ⟨answer, next, writes⟩ := live.write_send_at dropped.now slot data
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

theorem TcpTableLive.layer_send_room (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ room back, stream.Tcp.send_room TcpMem one.host nm = ok (room, back) := by
  suffices returns : ∃ r, stream.Tcp.send_room TcpMem one.host nm = ok r by
    obtain ⟨⟨room, back⟩, run⟩ := returns
    exact ⟨room, back, run⟩
  unfold stream.Tcp.send_room stream.Tcp.named_mut
  obtain ⟨found, back, read, borrow⟩ := p.storage.tcpLayer.rows.1 one.host.rows nm.row
  simp only [borrow, Std.bind_ok, uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, by simp only [Std.bind_ok, uncurry_apply_pair]; rfl⟩
  | some row =>
    obtain ⟨runs, put, free, _⟩ := TcpLayerTopDataRing.free_runs_write_spec (bufLaw p.storage.tcpLayer)
      row.send_buffer [] (live.rings read).1
    simp only [conn.Conn.matches_name_eq, Std.bind_ok]
    cases row.incarnation.state <;> cases (!row.orphaned && decide (row.generation = nm.generation)) <;> simp [free]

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
      obtain ⟨room, back, rooms⟩ := reached.tcpLive.layer_send_room nm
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

#print axioms PublicReached.tcpSendSlice_returns
#print axioms PublicReached.tcpSendRoom_returns

end StackGlue.Poll
