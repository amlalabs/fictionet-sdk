import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceTcpCalls
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger
import StackProofs.Top.Glue.PollTcpSetsNothing

/-! # The TCP calls the socket set refused by itself made no host call

One fact for each such refusal, for `KeepsProgram` and `TellsCall` of the call to read. A refusal that TCP
gave is NOT here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {handle : sockets.TcpHandle}
  {minted : handle.tag ≠ 0#u64}

theorem removeTcp_refused_no_call {e : sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    (PublicCall.removeTcp (p := p) handle minted _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpRemoveTcpCalls, (socketSet_remove_tcp_invalid_handle_iff.mp ran).1,
    Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem releaseTcp_refused_no_call {e : sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    (PublicCall.releaseTcp (p := p) handle minted _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpReleaseTcpCalls, (socketSet_release_tcp_invalid_handle_readback ran).1,
    Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem abortTcp_refused_no_call {e : sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.calls.TcpCallsMutATcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    (PublicCall.abortTcp (p := p) handle minted _ _ ran).TcpCallsOf [] := by
  rw [StackEffect.tcp_view_abort] at ran
  simp only [PublicCall.TcpCallsOf, tcpAbortCalls, (tcpSockets_abort_err_spec ran).1, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem setTcpOptions_refused_no_call {options : sockets.tcp.TcpOptions} {e : sockets.tcp.OptionsError}
    {next : p.TcpTable}
    (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (.Err e, next)) :
    (PublicCall.setTcpOptions (p := p) handle minted options _ _ ran).TcpCallsOf [] :=
  tcpSetOptionsCalls_refused p.storage.tcpEntries (StackEffect.tcp_view_set_options _ ▸ ran)

theorem listen_unknown_no_call {at_ : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ListenError} {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (answer, next)) :
    (PublicCall.listen (p := p) handle minted at_ _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpListenCalls, row, Std.bind_ok]

theorem listen_port_no_call {at_ : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.tcp.ListenError}
    {next : p.TcpTable} {place : Usize} (zero : at_.port = 0#u16)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (answer, next)) :
    (PublicCall.listen (p := p) handle minted at_ _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpListenCalls, row, Std.bind_ok, zero, ↓reduceIte]

theorem connect_unknown_no_call {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ConnectError} {next : p.TcpTable} {cx : p.Iface}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote from_ =
      ok (answer, next, cx)) :
    (PublicCall.connect (p := p) handle minted remote from_ _ _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, Std.bind_ok]

/-- A connection in the way, or no ends to open. -/
theorem connect_busy_no_call {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.tcp.ConnectError} {next : p.TcpTable} {cx : p.Iface}
    {place : Usize} {state : sockets.tcp.State}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (read : sockets.tcp.TcpSockets.state_at p.tcp before.sockets.tcp place = ok state)
    (why : StackEffect.tcpConnectFrom state = false ∨ StackEffect.tcpConnectFrom state = true ∧
      ∃ e, sockets.tcp_calls.active_ends p.link.mem p.ip.mem before.ifaceState.cx before.ifaceState.stack remote from_ = ok (.Err e))
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote from_ =
      ok (answer, next, cx)) :
    (PublicCall.connect (p := p) handle minted remote from_ _ _ _ ran).TcpCallsOf [] := by
  rcases why with past | ⟨opens, e, ends_⟩
  · simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, read, past, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  · simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, read, opens, ends_, Std.bind_ok, ↓reduceIte,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem accept_unknown_no_call {listener kept : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError} {next : p.Sockets}
    (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) listener named _ _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpAcceptCalls, held, status, Std.bind_ok, ite_self]

/-- A listener on port 0 or with a hop limit of 0. -/
theorem accept_unusable_no_call {listener kept : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError} {next : p.Sockets}
    (zero : listener.«local».port = 0#u16 ∨ listener.options.hop_limit = some 0#u8)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) listener named _ _ _ ran).TcpCallsOf [] :=
  ite_eq_left zero

/-- A listener whose row is not through its handshake. -/
theorem accept_pending_no_call {listener kept : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {st : sockets.tcp.TcpStatus}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError} {next : p.Sockets}
    (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st))
    (waits : AcceptWaits p.tcp before.sockets.tcp handle st)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    (PublicCall.accept (p := p) listener named _ _ _ ran).TcpCallsOf [] :=
  tcpAcceptCalls_pending held status waits

theorem close_unknown_no_call {answer : core.result.Result Unit sockets.tcp.CloseError} {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.calls.TcpCallsMutATcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    (PublicCall.closeTcp (p := p) handle minted _ _ ran).TcpCallsOf [] := by
  simp only [PublicCall.TcpCallsOf, tcpCloseCalls, row, Std.bind_ok]

#print axioms removeTcp_refused_no_call
#print axioms releaseTcp_refused_no_call
#print axioms abortTcp_refused_no_call
#print axioms setTcpOptions_refused_no_call
#print axioms listen_unknown_no_call
#print axioms listen_port_no_call
#print axioms connect_unknown_no_call
#print axioms connect_busy_no_call
#print axioms accept_unknown_no_call
#print axioms accept_unusable_no_call
#print axioms accept_pending_no_call
#print axioms close_unknown_no_call

end StackAccept
