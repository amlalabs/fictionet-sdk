import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome

/-! # Closing a UDP socket, its options, its ICMP error and its room given up: the calls return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- The lookup of a UDP handle: refused, or a row of the table. -/
theorem udp_row_of_returns (table : p.UdpTable) (handle : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Err ()) ∨
      ∃ slot, sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot) := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, found, _⟩⟩ := udpSockets_lookup p.storage.udpEntries table handle
  · exact .inl refused
  · exact .inr ⟨slot, found⟩

theorem PublicReached.closeUdp_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.closeUdp handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_close]
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · refine ⟨.Err (), before.sockets.udp, ?_⟩
    unfold sockets.udp_calls.UdpSockets.close
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · obtain ⟨after, _, _, _, run, -⟩ := udpSockets_close_selected p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory
      reached.udp.carrier.table minted found
    exact ⟨_, after, run⟩

theorem PublicReached.removeUdp_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.removeUdp handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, after, run⟩ := reached.closeUdp_returns handle minted
  rw [StackEffect.udp_view_close] at run
  refine ⟨answer, { before.sockets with udp := after }, ?_⟩
  unfold sockets.SocketSet.remove_udp
  rw [run]
  simp only [Std.bind_ok, uncurry_apply_pair]

theorem PublicAsk.takeUdpError_returns (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.takeUdpError handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_take_error]
  unfold sockets.udp_calls.UdpSockets.take_error
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · obtain ⟨entries, back, _, mut_, _⟩ := p.storage.udpEntries before.sockets.udp.entries
    simp only [found, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, mut_, uncurry_apply_pair]
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get_mut
    simp only [Std.bind_ok, uncurry_apply_pair]
    generalize entries[slot]? = entry
    cases entry <;> exact ⟨_, _, rfl⟩

theorem PublicAsk.giveUpUdpRoom_returns (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.giveUpUdpRoom handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_give_up_room]
  unfold sockets.udp_calls.UdpSockets.give_up_room
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · obtain ⟨entries, back, _, mut_, _⟩ := p.storage.udpEntries before.sockets.udp.entries
    simp only [found, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, mut_, uncurry_apply_pair,
      core.slice.Slice.get_mut]
    cases entries[slot]? <;> exact ⟨_, _, rfl⟩

theorem PublicAsk.setUdpOptions_returns (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.udp.UdpOptions) (made : MadeByNew options.ip_options) :
    (PublicAsk.setUdpOptions handle minted options made : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_set_options]
  suffices returns : ∃ r, sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle options = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.udp_calls.UdpSockets.set_options
  rcases udp_row_of_returns before.sockets.udp handle with refused | ⟨slot, found⟩
  · simp [refused]
  · obtain ⟨entries, back, _, mut_, _⟩ := p.storage.udpEntries before.sockets.udp.entries
    simp only [found, Std.bind_ok, mut_, uncurry_apply_pair]
    repeat' split
    all_goals simp [core.slice.Slice.get_mut]
    all_goals repeat' split
    all_goals simp

#print axioms udp_row_of_returns
#print axioms PublicReached.closeUdp_returns
#print axioms PublicReached.removeUdp_returns
#print axioms PublicAsk.takeUdpError_returns
#print axioms PublicAsk.giveUpUdpRoom_returns
#print axioms PublicAsk.setUdpOptions_returns

end StackGlue.Poll
