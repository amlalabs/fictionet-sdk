import StackProofs.Top.Glue.PollNetTraceStepQuietLower
import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepRemoveTcp
import StackProofs.Top.Glue.PollNetTraceStepReleaseTcp
import StackProofs.Top.Glue.PollNetTraceStepAccept
import StackProofs.Top.Glue.PollNetTraceStepListen
import StackProofs.Top.Glue.PollNetTraceStepConnect
import StackProofs.Top.Glue.PollNetTraceStepSetTcpOptions
import StackProofs.Top.Glue.PollNetTraceStepCloseTcp
import StackProofs.Top.Glue.PollNetTraceStepAbortTcp
import StackProofs.Top.Glue.PollNetTraceStepTcpSendSlice
import StackProofs.Top.Glue.PollNetTraceStepTcpSendRoom
import StackProofs.Top.Glue.PollNetTraceStepTcpSendWritten
import StackProofs.Top.Glue.PollNetTraceStepTcpRecvSlice
import StackProofs.Top.Glue.PollNetTraceStepTcpConsume
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain

/-! # Every public TCP socket call emits no Link or IP log events -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open private add_tcp_keeps_host from StackProofs.Top.Glue.PollNetTraceStepAddTcp

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- A call whose step is that of a call on the TCP table, or none, leaves Link's and IP's logs untouched. -/
theorem PublicCall.StepsSaw.showsNoLower {after : p.State} {call : PublicCall p before after}
    (saw : call.StepsSaw model) (noPoll : call.isPoll = false := by rfl)
    (noUdp : ∀ record, ¬ call.UdpCallsOf model record := by exact fun _ => id)
    (unset : ∀ next seen, ¬ call.SettingOf model next seen := by exact fun _ _ => id) : call.ShowsNoLower model := by
  obtain ⟨next, seen, saw, valid, there⟩ := saw
  refine ⟨next, seen, valid, there, ?_⟩
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨calls, steps, _, _, _, rfl⟩ | ⟨_, named, _⟩ | set
  · exact ⟨rfl, rfl⟩
  · exact tcpRanSeen_lower steps calls
  · exact (noUdp _ named).elim
  · exact (unset _ _ set).elim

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
      PublicCall p before (before.withSockets next)).ShowsNoLower model :=
  (PublicCall.removeTcp_steps reached ran).showsNoLower

theorem PublicCall.releaseTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model :=
  (PublicCall.releaseTcp_steps reached ran).showsNoLower

theorem PublicCall.accept_shows_quiet (reached : PublicReached p before model)
    {listener : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    {next : p.Sockets} {kept : sockets.listener.Listening}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran :
      PublicCall p before (before.withSockets next)).ShowsNoLower model :=
  (PublicCall.accept_steps reached ran).showsNoLower

theorem PublicCall.listen_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ListenError} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.listen_steps reached ran).showsNoLower

theorem PublicCall.connect_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ConnectError}
    {next : p.TcpTable} {context : iface.context.Context}
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote
      endpoint = ok (answer, next, context)) :
    (PublicCall.connect (p := p) (before := before) handle minted remote endpoint answer next context ran :
      PublicCall p before ({ before with ifaceState := { before.ifaceState with cx := context }, sockets :=
      { before.sockets with tcp := next } })).ShowsNoLower model :=
  (PublicCall.connect_steps reached ran).showsNoLower

theorem PublicCall.setTcpOptions_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result Unit sockets.tcp.OptionsError} {next : p.TcpTable}
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.setTcpOptions_steps reached ran).showsNoLower

theorem PublicCall.closeTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.tcp.CloseError} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.closeTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.closeTcp_steps reached ran).showsNoLower

theorem PublicCall.abortTcp_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.abortTcp (p := p) (before := before) handle minted answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.abortTcp_steps reached ran).showsNoLower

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
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.tcpSendSlice_steps reached ran).showsNoLower

theorem PublicCall.tcpSendRoom_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result (Slice U8) sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable} {written : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length :
      PublicCall p before (before.withTcp (back (loanReturned answer written)))).ShowsNoLower model :=
  (PublicCall.tcpSendRoom_steps reached ran length).showsNoLower

theorem PublicCall.tcpSendWritten_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model := by
  obtain ⟨⟨calls, done⟩, mtu, _⟩ := reached.tcp_send_written_ran (opens := fun _ => False) (timed := true) ran
  obtain ⟨steps, _, _, valid, after⟩ := PublicCall.tcpRanOn_made
    (call := .tcpSendWritten handle minted count answer next ran) reached.lower rfl reached done mtu
  exact ⟨_, _, valid, after, tcpRanSeen_lower steps calls⟩

theorem PublicCall.tcpRecvSlice_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {out : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} {next : p.TcpTable} {filled : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.tcpRecvSlice_steps reached ran).showsNoLower

theorem PublicCall.tcpConsume_shows_quiet (reached : PublicReached p before model)
    {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran :
      PublicCall p before (before.withTcp next)).ShowsNoLower model :=
  (PublicCall.tcpConsume_steps reached ran).showsNoLower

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
