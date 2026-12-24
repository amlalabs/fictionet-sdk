import StackProofs.Top.Glue.PollNetTraceStepQuietLower
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanSettings
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import StackProofs.Top.Glue.PollPublicTcpSplitSendReplay
import StackProofs.Top.Glue.PollNetTraceTcpSendMtu
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import TcpLayer.Top.Join.Released
import TcpLayer.Top.Calls.RowsLaw

/-! # Every public TCP socket call emits no Link or IP log events -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open private add_tcp_keeps_host from StackProofs.Top.Glue.PollNetTraceStepAddTcp

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicCall.addTcp_shows_quiet (reached : PublicReached p before model)
    {answer : core.result.Result sockets.TcpHandle sockets.Full} {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addTcp (p := p) (before := before) answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  obtain ⟨same, host⟩ := add_tcp_keeps_host ran
  refine .quietCall rfl ?_
  rw [show before.withSockets next = before.withTcp next.tcp from congrArg before.withSockets same]
  exact reached.tcpFacade host

theorem PublicCall.removeTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.removeTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_remove_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) ran
  have alone := tcp_remove_only ran
  generalize next.tcp = table at alone done mtu
  subst alone
  exact .tcpRan rfl reached done mtu

theorem PublicCall.releaseTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_release_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) ran
  have alone := tcp_release_only ran
  generalize next.tcp = table at alone done mtu
  subst alone
  exact .tcpRan rfl reached done mtu

theorem PublicCall.accept_shows_quiet (reached : PublicReached p before model)
    {listener : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    {next : p.Sockets} {kept : sockets.listener.Listening}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model := by
  obtain ⟨⟨⟨_, done⟩, mtu⟩, alone⟩ :=
    public_tcp_accept_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu) (TcpTop.storage_rows p.storage.tcpLayer) ran
  generalize next.tcp = table at alone done mtu
  subst alone
  exact .tcpRan rfl reached done mtu

theorem PublicCall.listen_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ListenError} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_listen_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) (fun _ _ => trivial) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.connect_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ConnectError}
    {next : p.TcpTable} {context : iface.context.Context}
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote
      endpoint = ok (answer, next, context)) :
    (PublicCall.connect (p := p) (before := before) handle minted remote endpoint answer next context ran :
      PublicCall p before ({ before with ifaceState := { before.ifaceState with cx := context }, sockets :=
      { before.sockets with tcp := next } })).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_connect_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) reached.lower.deviceMtu (fun _ _ => trivial) ran
  have lower : PublicLowerReached p { before.ifaceState with cx := context } model :=
    (reached.sameStack (next := { before.ifaceState with cx := context }) rfl rfl
      (tcp_connect_keeps_device_mtu ran)).lower
  exact .tcpRanOn (call := .connect handle minted remote endpoint answer next context ran) lower rfl reached done mtu

theorem PublicCall.setTcpOptions_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result Unit sockets.tcp.OptionsError} {next : p.TcpTable}
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_set_options_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.closeTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.tcp.CloseError} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.closeTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_close_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.abortTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.abortTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_abort_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (TcpTop.storage_rows p.storage.tcpLayer) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.takeTcpIcmpError_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.takeTcpIcmpError (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨answer', next', ran', read⟩ := tcpSockets_take_icmp_error_returns p.storage.tcpEntries
    before.sockets.tcp handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  refine .quietCall rfl (reached.tcpFacade ?_)
  rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
  · rfl
  · rw [written.frame]

theorem PublicCall.takeAbandoned_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result U64 sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.takeAbandoned (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨answer', next', ran', read⟩ := tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp
    handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  refine .quietCall rfl (reached.tcpFacade ?_)
  rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
  · rfl
  · rw [written.frame]

theorem PublicCall.tcpSendSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.SendError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_send_slice_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) p.storage.tcpBuffers (fun _ _ place => ⟨(open_resolution_rows_ringWf reached.tcp.1 place).1,
      reached.tcp.1.owned_of_send place⟩) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.tcpSendRoom_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Slice U8) sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable} {written : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length :
      PublicCall p before (before.withTcp (back (loanReturned answer written)))).ShowsNoLower model := by
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read => (open_resolution_rows_ringWf reached.tcp.1 read).1
  cases answer with
  | Err refusal =>
    obtain ⟨host, agree⟩ := tcp_send_room_refused_rows_agree p.storage.tcpLayer p.storage.tcpBuffers rings ran
      (.Err refusal)
    have same : tcpAtMtu (back (.Err refusal)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Err refusal)).host.rows } := by
      rw [host]
    exact .tcpRan rfl reached (opens := fun _ => False) (calls := []) (.rows agree (same ▸ .nil _))
      (.inl (congrArg (·.device_mtu) host))
  | Ok lent =>
    have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) (back (.Ok written)) :=
      .of_run p.storage.tcpEntries ran
    obtain ⟨_, _, _, _, _, _, _, filled, held⟩ := call.filled p.storage.tcpLayer rings (length lent rfl)
    have same : tcpAtMtu (back (.Ok written)).host model.base.mtu =
        { tcpAtMtu before.sockets.tcp.host model.base.mtu with rows := (back (.Ok written)).host.rows } := by
      rw [filled.host]
    exact .tcpRan rfl reached (opens := fun _ => False) (calls := [])
      (.room (TcpTop.rowsHeld_with_mtu held model.base.mtu) (same ▸ .nil _))
      (.inl (congrArg (·.device_mtu) filled.host))

theorem PublicCall.tcpSendWritten_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read => (open_resolution_rows_ringWf reached.tcp.1 read).1
  have idle : next.host = before.sockets.tcp.host → _ := fun host =>
    (PublicCall.ShowsNoLower.quietCall (call := .tcpSendWritten handle minted count answer next ran) rfl
      (reached.tcpFacade host))
  cases TcpSendWrittenCall.of_run p.storage.tcpEntries ran with
  | invalidHandle _ => exact idle rfl
  | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
    exact idle (by rw [cleared.frame])
  | @called _ _ _ connection said _ _ _ _ named called _ _ =>
    obtain ⟨conn, read, _⟩ := named.owner p.storage.tcpLayer
    have place := named.row
    obtain ⟨mtu, called'⟩ := tcp_host_call_send_ignores_device_mtu called model.base.mtu
    obtain ⟨octets, rows, _, _, replay, agree, _⟩ := tcp_send_written_replay p.storage.tcpLayer
      p.storage.tcpBuffers
      (host := tcpAtMtu before.sockets.tcp.host model.base.mtu) (.refl _ _) (fun conn at_ => rings _ conn at_)
      (place ▸ read) called'
    refine .tcpRan rfl reached (opens := fun _ => False)
      (calls := [(.inl (.SendWritten connection count false, octets), .inl (said, []))])
      (.call (now := before.sockets.tcp.now) (next := { tcpAtMtu next.host model.base.mtu with rows }) trivial nofun ?_
        (.rows agree (.nil _))) (.inl mtu)
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    rw [replay]
    simp only [Std.bind_ok, uncurry_apply_pair]

theorem PublicCall.tcpRecvSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {next : p.TcpTable} {filled : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨_, done⟩, mtu⟩ := public_tcp_recv_slice_ran (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).2) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.tcpConsume_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨_, _, done, mtu⟩ := public_tcp_consume_calls (laws := p.storage.tcpLayer) (mtu := model.base.mtu)
    (opens := fun _ => True) ran
  exact .tcpRan rfl reached done mtu

theorem PublicCall.tcpStatus_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle}
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok answer) :
    (PublicCall.tcpStatus (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.tcpOptions_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle}
    (ran : sockets.tcp.TcpSockets.options p.tcp before.sockets.tcp handle = ok answer) :
    (PublicCall.tcpOptions (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.tcpReadable_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Slice U8) sockets.tcp.RecvError}
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer) :
    (PublicCall.tcpReadable (p := p) (before := before) handle minted answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.tcpPeek_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {max : Usize}
    {answer : core.result.Result (Slice U8) sockets.tcp.RecvError}
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle max = ok answer) :
    (PublicCall.tcpPeek (p := p) (before := before) handle minted max answer ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

theorem PublicCall.tcpPeekSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {filled : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, filled)) :
    (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer filled ran :
      PublicCall p before before).ShowsNoLower model :=
  .quietCall rfl reached

end StackGlue.Poll
