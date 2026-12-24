import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.NoHostCalls

/-! # The step law for the TCP calls the socket set refused by itself

`KeepsProgram` for `remove_tcp`, `release_tcp`, `abort`, `set_options`, `listen`, `connect`, `accept` and `close`
refused before any host call. The same calls refused by TCP are NOT here. Not a clause of the whole-stack
statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {handle : sockets.TcpHandle}
  {minted : handle.tag ≠ 0#u64}

theorem keepsProgram_removeTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.removeTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨-, rfl⟩ := socketSet_remove_tcp_invalid_handle_iff.mp ran
  exact keepsProgram_no_call rfl (removeTcp_refused_no_call ran) fun stands tells => tells.2.2 ▸ stands.program

theorem keepsProgram_releaseTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨-, rfl⟩ := socketSet_release_tcp_invalid_handle_readback ran
  exact keepsProgram_no_call rfl (releaseTcp_refused_no_call ran) fun stands tells => tells.2.2 ▸ stands.program

theorem keepsProgram_abortTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.abortTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨-, rfl⟩ := tcpSockets_abort_err_spec ran
  exact keepsProgram_no_call rfl (abortTcp_refused_no_call ran) fun stands tells => tells.2.2 ▸ stands.program

theorem keepsProgram_setTcpOptions_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.tcp.TcpOptions) (e : sockets.tcp.OptionsError) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (.Err e, next)) :
    KeepsProgram o s
      (PublicCall.setTcpOptions (p := p) (before := before) handle minted options (.Err e) next ran) := by
  obtain rfl := tcpSockets_set_options_err_eq ran
  exact keepsProgram_no_call rfl (setTcpOptions_refused_no_call ran) fun stands tells => tells.2.1 ▸ stands.program

theorem keepsProgram_listen_unknown {at_ : sockets.ListenEndpoint}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ =
      ok (.Err .InvalidHandle, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.listen (p := p) handle minted at_ _ _ ran) :=
  keepsProgram_no_call rfl (listen_unknown_no_call row ran)
    fun stands tells => tells.2.2 ▸ stands.program

theorem keepsProgram_listen_port {at_ : sockets.ListenEndpoint} {place : Usize} (zero : at_.port = 0#u16)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ =
      ok (.Err .Unaddressable, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.listen (p := p) handle minted at_ _ _ ran) :=
  keepsProgram_no_call rfl (listen_port_no_call zero row ran)
    fun stands tells => tells.2.2 ▸ stands.program

/-- `connect` refused with no host call: an unknown handle, a connection in the way, or no ends to open. -/
theorem keepsProgram_connect_no_call {remote : sockets.Endpoint} {from_ : sockets.ListenEndpoint}
    {e : sockets.tcp.ConnectError}
    (why : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()) ∨
      ∃ place state, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place) ∧
        sockets.tcp.TcpSockets.state_at p.tcp before.sockets.tcp place = ok state ∧
        (StackEffect.tcpConnectFrom state = false ∨ StackEffect.tcpConnectFrom state = true ∧
          ∃ e, sockets.tcp_calls.active_ends before.ifaceState.cx remote from_ = ok (.Err e)))
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ =
      ok (.Err e, before.sockets.tcp, before.ifaceState.cx)) :
    KeepsProgram o s (PublicCall.connect (p := p) handle minted remote from_ _ _ _ ran) := by
  refine keepsProgram_no_call rfl ?_ fun stands tells => tells.2.1 ▸ stands.program
  rcases why with row | ⟨_, _, row, read, why⟩
  · exact connect_unknown_no_call row ran
  · exact connect_busy_no_call row read why ran

theorem keepsProgram_accept_unknown {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidHandle, before.sockets, listener)) :
    KeepsProgram o s (PublicCall.accept (p := p) listener named _ _ _ ran) :=
  keepsProgram_no_call rfl (accept_unknown_no_call row status ran)
    fun stands tells => tells.2.1 ▸ stands.program

/-- A listener on port 0 whose row is CLOSED with nothing to hand over. -/
theorem keepsProgram_accept_port {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {st : sockets.tcp.TcpStatus} {place : Usize}
    (zero : listener.«local».port = 0#u16) (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st)) (closed : st.state =
    .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets handle = ok true)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .Unaddressable, before.sockets, listener)) :
    KeepsProgram o s (PublicCall.accept (p := p) listener named _ _ _ ran) :=
  keepsProgram_no_call rfl (accept_port_no_call zero held status closed nothing row ran)
    fun stands tells => tells.2.1 ▸ stands.program

theorem keepsProgram_close_unknown
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle =
      ok (.Err .InvalidHandle, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.closeTcp (p := p) handle minted _ _ ran) :=
  keepsProgram_no_call rfl (close_unknown_no_call row ran)
    fun stands tells =>
      tells.2.1 ▸ stands.program.ending_unheld fun held => stands.program.tcp_not_refused held row

#print axioms keepsProgram_removeTcp_refused
#print axioms keepsProgram_releaseTcp_refused
#print axioms keepsProgram_abortTcp_refused
#print axioms keepsProgram_setTcpOptions_refused
#print axioms keepsProgram_listen_unknown
#print axioms keepsProgram_listen_port
#print axioms keepsProgram_connect_no_call
#print axioms keepsProgram_accept_unknown
#print axioms keepsProgram_accept_port
#print axioms keepsProgram_close_unknown

end StackAccept
