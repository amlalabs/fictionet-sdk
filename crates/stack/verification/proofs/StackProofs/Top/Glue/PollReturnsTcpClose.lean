import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollReturnsTcpRowCalls
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Effect.Sockets.Close

/-! # `close`, `abort`, `remove_tcp` and `release_tcp` return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

theorem tcp_row_of_returns (table : p.TcpTable) (handle : sockets.TcpHandle) :
    ∃ found, sockets.tcp.TcpSockets.row_of p.tcp table handle = ok found := by
  obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused p.storage.tcpEntries table handle
  · exact ⟨_, refused⟩
  · exact ⟨_, at_.1⟩

theorem tcp_mark_input_returns (table : p.TcpTable) : ∃ next, sockets.tcp.TcpSockets.mark_input p.tcp table = ok next :=
  ⟨_, StackEffect.tcpSockets_mark_input_eq table⟩

theorem tcp_drop_room_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ next, sockets.tcp_calls.TcpSockets.drop_room p.tcp table at_ = ok next := by
  unfold sockets.tcp_calls.TcpSockets.drop_room
  obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries table.entries
  simp only [borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases entries[at_]? <;> simp

theorem tcp_leave_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ next, sockets.tcp.TcpSockets.leave p.tcp table at_ = ok next := by
  unfold sockets.tcp.TcpSockets.leave
  simp only [StackEffect.tcpSockets_mark_input_eq]
  obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries table.entries
  simp only [borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases entries[at_]? <;> simp [lift]

theorem TcpTableLive.free_if_settled (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ next, sockets.tcp.TcpSockets.free_if_settled p.tcp one at_ = ok next := by
  unfold sockets.tcp.TcpSockets.free_if_settled
  obtain ⟨_, after, pulled, live⟩ := live.pull_reports one.now
  obtain ⟨settled, host, settles⟩ := live.settle at_
  obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries after.entries
  simp only [pulled, StackEffect.tcpSockets_settle_iff.mpr ⟨host, settles, rfl⟩, borrow, Std.bind_ok, uncurry_apply_pair,
    core.slice.Slice.get_mut]
  cases settled <;> cases entries[at_]? <;> simp

theorem TcpTableLive.remove (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ next, sockets.tcp.TcpSockets.remove p.tcp one at_ = ok next := by
  unfold sockets.tcp.TcpSockets.remove
  obtain ⟨answer, host, aborts, live⟩ := live.abort_at at_
  have rest : ∀ called, ∃ next, (do
      let self1 ← sockets.tcp.TcpSockets.leave p.tcp { one with host, called } at_
      sockets.tcp.TcpSockets.free_if_settled p.tcp self1 at_) = ok next := by
    intro called
    obtain ⟨next, leaves⟩ := tcp_leave_returns { one with host, called } at_
    simp only [leaves, Std.bind_ok]
    exact (live.of_host (two := next) (by rw [tcp_leave_host leaves])).free_if_settled at_
  simp only [aborts, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | none => simpa using rest one.called
  | some found => cases found <;> simpa using rest _

theorem PublicReached.closeTcp_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.closeTcp handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_close]
  suffices returns : ∃ answer next, StackEffect.CloseRun p.tcp before.sockets.tcp handle answer next by
    obtain ⟨answer, next, run⟩ := returns
    exact ⟨answer, next, StackEffect.close_of_run run⟩
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  cases found with
  | Err _ => exact ⟨_, _, .stale read⟩
  | Ok slot =>
    obtain ⟨dropped, drops⟩ := tcp_drop_room_returns before.sockets.tcp slot
    obtain ⟨answer, host, closes, _⟩ := (reached.tcpLive.of_host (tcp_drop_room_host drops)).close_at slot
    by_cases left : StackEffect.NoConnection answer
    · exact ⟨_, _, .gone read drops closes left⟩
    · exact ⟨_, _, .taken (dropped := dropped) read drops closes left⟩

theorem PublicReached.abortTcp_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.abortTcp handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_abort]
  suffices returns : ∃ r, sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp_calls.TcpSockets.abort
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok slot =>
    obtain ⟨dropped, drops⟩ := tcp_drop_room_returns before.sockets.tcp slot
    obtain ⟨answer, host, aborts, _⟩ := (reached.tcpLive.of_host (tcp_drop_room_host drops)).abort_at slot
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, drops, aborts, uncurry_apply_pair,
      StackEffect.tcpSockets_mark_input_eq]
    rcases answer with _ | ⟨_ | _⟩ <;> simp

theorem PublicReached.removeTcp_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.removeTcp handle minted : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.SocketSet.remove_tcp
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok slot =>
    obtain ⟨next, removes⟩ := reached.tcpLive.remove slot
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, removes]
    exact ⟨_, rfl⟩

theorem tcp_name_at_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ nm, sockets.tcp.TcpSockets.name_at p.tcp table at_ = ok nm := by
  unfold sockets.tcp.TcpSockets.name_at
  obtain ⟨entries, _, borrow, _⟩ := p.storage.tcpEntries table.entries
  simp only [borrow, Std.bind_ok, core.slice.Slice.get]
  cases read : entries[at_]? with
  | none => simp
  | some entry => cases opened : entry.opened <;> simp [opened]

theorem TcpTableLive.release (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ next, sockets.tcp.TcpSockets.release p.tcp one at_ = ok next := by
  unfold sockets.tcp.TcpSockets.release
  obtain ⟨nm, named⟩ := tcp_name_at_returns one at_
  simp only [named, Std.bind_ok]
  cases nm with
  | none => simpa using live.remove at_
  | some nm =>
    obtain ⟨answer, host, ran⟩ := live.host_call one.now (.Release nm) nofun nofun
    have after : TcpTableLive p m { one with host } :=
      live.ran (.of_host_call (call := .Release nm) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) ran)
    simp only [ran, Std.bind_ok, uncurry_apply_pair]
    cases answer with
    | Taken =>
      obtain ⟨left, leaves⟩ := tcp_leave_returns { one with host, called := true } at_
      obtain ⟨_, back⟩ := (after.of_host (two := left) (by rw [tcp_leave_host leaves])).give_back at_
      simp only [leaves, StackEffect.tcpSockets_give_memory_back_iff.mpr ⟨_, back, rfl⟩, Std.bind_ok, uncurry_apply_pair,
        ↓reduceIte]
      exact ⟨_, rfl⟩
    | Named _ | Received _ | Status _ | Refused _ => simpa using after.remove at_

theorem PublicReached.releaseTcp_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.releaseTcp handle minted : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.SocketSet.release_tcp
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok slot =>
    obtain ⟨next, releases⟩ := reached.tcpLive.release slot
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, releases]
    exact ⟨_, rfl⟩

#print axioms PublicReached.closeTcp_returns
#print axioms PublicReached.abortTcp_returns
#print axioms PublicReached.removeTcp_returns
#print axioms PublicReached.releaseTcp_returns

end StackGlue.Poll
