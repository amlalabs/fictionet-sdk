import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Effect.Sockets.TcpPeekSlice

/-! # `status`, `readable`, `peek` and `peek_slice` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

/-- Closes a goal in which every call was read, also behind a `?`. -/
local macro "answered" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from])

theorem tcp_recv_name_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ answer, sockets.tcp_data.TcpSockets.recv_name p.tcp table at_ = ok answer := by
  unfold sockets.tcp_data.TcpSockets.recv_name
  obtain ⟨nm, named⟩ := tcp_name_at_returns table at_
  simp only [named, Std.bind_ok]
  cases nm <;> exact ⟨_, rfl⟩

private theorem listened_at_returns (table : p.TcpTable) (at_ : Usize) (state : sockets.tcp.State) :
    ∃ endpoint, sockets.tcp.TcpSockets.listened_at p.tcp table at_ state = ok endpoint := by
  unfold sockets.tcp.TcpSockets.listened_at sockets.ListenEndpoint.Insts.CoreDefaultDefault.default
  obtain ⟨entries, _, borrow, _⟩ := p.storage.tcpEntries table.entries
  simp only [borrow, Std.bind_ok, core.slice.Slice.get]
  cases state <;> cases entries[at_]? <;> simp

theorem TcpTableLive.status_at (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ status, sockets.tcp.TcpSockets.status_at p.tcp one at_ = ok status := by
  unfold sockets.tcp.TcpSockets.status_at
  obtain ⟨state, states⟩ := tcp_state_at_returns one at_
  obtain ⟨nm, named⟩ := tcp_name_at_returns one at_
  obtain ⟨unread, unreads⟩ := tcp_row_unread_returns one at_
  obtain ⟨_, sends⟩ := tcp_row_may_send_returns one at_
  obtain ⟨_, receives⟩ := tcp_row_may_recv_returns one at_
  obtain ⟨_, can⟩ := live.row_can_send at_
  obtain ⟨_, ready⟩ := tcp_row_ready_returns one at_
  obtain ⟨endpoint, listens⟩ := listened_at_returns one at_ state
  simp only [states, named, Std.bind_ok]
  cases nm with
  | none =>
    cases state <;> simp [unreads, sends, receives, can, ready, listens]
  | some nm =>
    obtain ⟨status, reads⟩ := live.layer_status nm
    cases status <;> cases state <;> simp [reads, unreads, sends, receives, can, ready, listens]

theorem PublicReached.tcpStatus_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.tcpStatus handle minted : PublicAsk p).Returns before := by
  change ∃ answer, sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok answer
  unfold sockets.tcp.TcpSockets.status
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => answered
  | Ok slot =>
    obtain ⟨_, status⟩ := reached.tcpLive.status_at slot
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, status]
    exact ⟨_, rfl⟩

private theorem is_empty_eq (octets : Slice U8) :
    core.slice.Slice.is_empty octets = ok (decide (octets.length = 0)) := by
  unfold core.slice.Slice.is_empty
  simp

theorem PublicReached.tcpReadable_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.tcpReadable handle minted : PublicAsk p).Returns before := by
  change ∃ answer, sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer
  unfold sockets.tcp_data.TcpSockets.readable
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => answered
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns before.sockets.tcp slot
    simp only [named, Std.bind_ok]
    cases said with
    | Err _ => answered
    | Ok nm =>
      obtain ⟨first, second, runs⟩ := reached.tcpLive.readable nm
      obtain ⟨ended, ends⟩ := tcp_recv_empty_returns before.sockets.tcp nm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, runs, uncurry_apply_pair, is_empty_eq, ends]
      split
      · cases ended <;> answered
      · exact ⟨_, rfl⟩

theorem PublicReached.tcpPeek_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (max : Usize) :
    (PublicAsk.tcpPeek handle minted max : PublicAsk p).Returns before := by
  change ∃ answer, sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle max = ok answer
  unfold sockets.tcp_data.TcpSockets.peek
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => answered
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns before.sockets.tcp slot
    simp only [named, Std.bind_ok]
    cases said with
    | Err _ => answered
    | Ok nm =>
      obtain ⟨first, second, runs⟩ := reached.tcpLive.readable nm
      obtain ⟨ended, ends⟩ := tcp_recv_empty_returns before.sockets.tcp nm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, runs, uncurry_apply_pair, is_empty_eq, ends]
      split
      · cases ended <;> answered
      · split
        · rename_i less
          have less : max.val < (Slice.len first).val := less
          obtain ⟨part, cut, _⟩ := Library.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
            ({ «end» := max } : core.ops.range.RangeTo Usize) first (by
              change max.val ≤ first.length; rw [Slice.len_val] at less; exact Nat.le_of_lt less))
          rw [Slice.index_SliceIndexRangeToUsizeSliceInst, cut, Std.bind_ok]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩

theorem PublicReached.tcpPeekSlice_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.tcpPeekSlice handle minted out : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_peek_slice]
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  suffices returns : ∃ answer next filled, StackEffect.TcpPeekSliceRun p.tcp before.sockets.tcp handle out answer next filled by
    obtain ⟨_, _, _, run⟩ := returns
    exact ⟨_, StackEffect.tcpSockets_peek_slice_effect.mpr run⟩
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  cases found with
  | Err _ => exact ⟨_, _, _, .badHandle read⟩
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns before.sockets.tcp slot
    cases said with
    | Err _ => exact ⟨_, _, _, .noConnection read named⟩
    | Ok nm =>
      obtain ⟨first, second, runs⟩ := reached.tcpLive.readable nm
      obtain ⟨ended, ends⟩ := tcp_recv_empty_returns before.sockets.tcp nm
      obtain ⟨count, written, copies, _⟩ := observed_copy_runs first second out
      by_cases none_ : first.length = 0
      · exact ⟨_, _, _, .noneReady read named runs none_ ends⟩
      · obtain ⟨_, run⟩ := StackEffect.TcpPeekSliceRun.copied_returns p.storage.tcpEntries read named runs none_ copies
        exact ⟨_, _, _, run⟩

#print axioms PublicReached.tcpStatus_returns
#print axioms PublicReached.tcpReadable_returns
#print axioms PublicReached.tcpPeek_returns
#print axioms PublicReached.tcpPeekSlice_returns

end StackGlue.Poll
