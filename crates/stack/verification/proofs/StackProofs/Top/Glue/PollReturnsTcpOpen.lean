import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpSettings
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # The pieces of every TCP open return, and `listen` returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

theorem TcpTableLive.finish_open (live : TcpTableLive p m one) (at_ : Usize)
    (nm : fictionet_interface_streams.tcp.TcpName) (endpoint : sockets.ListenEndpoint) :
    ∃ next, sockets.tcp.TcpSockets.finish_open p.tcp one at_ nm endpoint = ok next := by
  unfold sockets.tcp.TcpSockets.finish_open
  obtain ⟨settings, reads⟩ := tcp_settings_at_returns one at_
  obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries one.entries
  have rest : ∀ written : p.TE, ∃ next, (do
      let self1 ← sockets.tcp.TcpSockets.mark_input p.tcp { one with entries := written, called := true }
      sockets.tcp.TcpSockets.give_changed p.tcp self1 nm sockets.tcp.Settings.OPENED settings) = ok next := by
    intro written
    obtain ⟨marked, marks⟩ := tcp_mark_input_returns { one with entries := written, called := true }
    obtain ⟨next, run, _⟩ := (live.of_host (two := marked) (by rw [tcp_mark_input_host marks])).give_changed nm
      sockets.tcp.Settings.OPENED settings
    exact ⟨next, by simp only [marks, run, Std.bind_ok]⟩
  simp only [reads, borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases entries[at_]? <;> simpa using rest _

theorem TcpTableLive.abort_before_open (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ next, sockets.tcp_calls.TcpSockets.abort_before_open p.tcp one at_ = ok next ∧ TcpTableLive p m next := by
  suffices returns : ∃ next, sockets.tcp_calls.TcpSockets.abort_before_open p.tcp one at_ = ok next by
    obtain ⟨next, run⟩ := returns
    exact ⟨next, run, live.ran (tcp_abort_before_open_ran p.storage.tcpLayer.rows run)⟩
  unfold sockets.tcp_calls.TcpSockets.abort_before_open sockets.tcp.TcpSockets.mark_input
  obtain ⟨answer, host, aborts, _⟩ := live.abort_at at_
  simp only [aborts, Std.bind_ok, uncurry_apply_pair]
  rcases answer with _ | ⟨_ | _⟩ <;> simp

/-- What an open does once the host refused it returns, when the same open again returns. -/
theorem TcpTableLive.open_refused (live : TcpTableLive p m one) (call : fictionet_interface_streams.tcp.TcpHostCall)
    (again : ∀ two : p.TcpTable, TcpTableLive p m two → two.host.device_mtu = one.host.device_mtu →
      ∃ answer next, Tcp.host_call p.tcp.fictionet_layer_tcpmemoryMemoryInst two.host two.now call = ok (answer, next))
    (error : fictionet_interface_streams.tcp.TcpError) :
    ∃ answer next, sockets.tcp_calls.TcpSockets.open_refused p.tcp one call error = ok (answer, next) := by
  suffices returns : ∃ r, sockets.tcp_calls.TcpSockets.open_refused p.tcp one call error = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp_calls.TcpSockets.open_refused
  obtain ⟨pulled, after, pulls, live'⟩ := live.pull_reports one.now
  obtain ⟨answer, host, ran⟩ := again after live' (tcp_pull_reports_keeps_mtu p.storage.tcpLayer.rows pulls)
  cases error
  case InsufficientResources =>
    simp only [pulls, ran, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases pulled
    · simp
    · cases answer <;> simp
  all_goals simp

theorem TcpTableLive.open_passive (live : TcpTableLive p m one) (at_ : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) :
    ∃ answer next, sockets.tcp_calls.TcpSockets.open_passive p.tcp one at_ port bound = ok (answer, next) ∧
      TcpTableLive p m next := by
  suffices returns : ∃ answer next, sockets.tcp_calls.TcpSockets.open_passive p.tcp one at_ port bound =
      ok (answer, next) by
    obtain ⟨answer, next, run⟩ := returns
    exact ⟨answer, next, run, live.ran (tcp_open_passive_ran p.storage.tcpLayer.rows trivial run)⟩
  unfold sockets.tcp_calls.TcpSockets.open_passive
  obtain ⟨answer, host, ran⟩ := live.host_call one.now (.OpenPassive at_ port bound) nofun nofun
  have after : TcpTableLive p m { one with host } :=
    live.ran (.of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) ran)
  simp only [ran, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | Refused error =>
    exact after.open_refused (.OpenPassive at_ port bound) (fun _ live _ => live.host_call _ _ nofun nofun) error
  | Named _ | Taken | Received _ | Status _ => exact ⟨_, _, rfl⟩

theorem tcp_row_state_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ state, stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host at_ = ok state := by
  unfold stream.Tcp.row_state
  obtain ⟨found, _, read, _⟩ := p.storage.tcpLayer.rows.1 table.host.rows at_
  simp only [read, Std.bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    unfold tcp_state_of
    cases row.incarnation.state <;> exact ⟨_, rfl⟩

theorem tcp_state_at_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ state, sockets.tcp.TcpSockets.state_at p.tcp table at_ = ok state := by
  unfold sockets.tcp.TcpSockets.state_at
  obtain ⟨state, read⟩ := tcp_row_state_returns table at_
  simp only [read, Std.bind_ok]
  unfold sockets.tcp.state_of
  rcases state with _ | state
  · exact ⟨_, rfl⟩
  · cases state <;> exact ⟨_, rfl⟩

theorem TcpTableLive.listen_after_time_wait (live : TcpTableLive p m one) (at_ : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) :
    ∃ answer next, sockets.tcp_calls.TcpSockets.listen_after_time_wait p.tcp one at_ port bound = ok (answer, next) ∧
      TcpTableLive p m next := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait
  obtain ⟨state, read⟩ := tcp_row_state_returns one at_
  obtain ⟨aborted, aborts, live1⟩ := live.abort_before_open at_
  obtain ⟨answer, next, opens, live2⟩ := live1.open_passive at_ port bound
  simp only [read, aborts, opens, Std.bind_ok, uncurry_apply_pair]
  rcases state with _ | state
  · exact ⟨_, _, by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl, live⟩
  · cases state
    case TimeWait =>
      cases answer <;> exact ⟨_, _, by simp only [Std.bind_ok, ↓reduceIte]; rfl, live2⟩
    all_goals exact ⟨_, _, by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl, live⟩

private theorem bound_of_returns (address : Option addresses.Address) :
    ∃ bound, sockets.tcp.bound_of address = ok bound := by
  unfold sockets.tcp.bound_of
  rcases address with _ | ⟨_ | _⟩ <;> simp [lift]

theorem PublicReached.listen_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint) :
    (PublicAsk.listen handle minted endpoint : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_listen]
  suffices returns : ∃ r, sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp_calls.TcpSockets.listen
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨bound, bounds⟩ := bound_of_returns endpoint.address
      obtain ⟨answer, opened, opens, live1⟩ := reached.tcpLive.open_passive slot endpoint.port bound
      simp only [bounds, opens, Std.bind_ok, uncurry_apply_pair]
      cases answer with
      | Ok nm =>
        obtain ⟨_, finishes⟩ := live1.finish_open slot nm endpoint
        simp only [finishes, Std.bind_ok]
        exact ⟨_, rfl⟩
      | Err _ =>
        obtain ⟨answer, waited, waits, live2⟩ := live1.listen_after_time_wait slot endpoint.port bound
        simp only [waits, Std.bind_ok, uncurry_apply_pair]
        cases answer with
        | Ok nm =>
          obtain ⟨_, finishes⟩ := live2.finish_open slot nm endpoint
          simp [core.result.Result.Insts.CoreOpsTry.branch, finishes]
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

#print axioms PublicReached.listen_returns

end StackGlue.Poll
