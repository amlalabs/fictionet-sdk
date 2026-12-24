import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # The step law for `listen`, `connect`, `accept` and `close` refused before any host call

`KeepsProgram` for the refusals the socket set gave by itself, TCP not asked. The same calls refused by TCP
are NOT here. Not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {handle : sockets.TcpHandle}
  {minted : handle.tag ≠ 0#u64}

theorem keepsProgram_listen_unknown {at_ : sockets.ListenEndpoint}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ =
      ok (.Err .InvalidHandle, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.listen (p := p) handle minted at_ _ _ ran) :=
  keepsProgram_no_call rfl (by simp only [PublicCall.TcpCallsOf, tcpListenCalls, row, Std.bind_ok])
    fun program tells => tells.2.2 ▸ program

theorem keepsProgram_listen_port {at_ : sockets.ListenEndpoint} {place : Usize} (zero : at_.port = 0#u16)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ =
      ok (.Err .Unaddressable, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.listen (p := p) handle minted at_ _ _ ran) :=
  keepsProgram_no_call rfl (by simp only [PublicCall.TcpCallsOf, tcpListenCalls, row, Std.bind_ok, zero, ↓reduceIte])
    fun program tells => tells.2.2 ▸ program

/-- `connect` refused with no host call: an unknown handle, a connection in the way, or no ends to open. -/
theorem keepsProgram_connect_no_call {remote : sockets.Endpoint} {from_ : sockets.ListenEndpoint}
    {e : sockets.tcp.ConnectError}
    (why : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()) ∨
      ∃ place state, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place) ∧
        sockets.tcp.TcpSockets.state_at p.tcp before.sockets.tcp place = ok state ∧
        (tcpConnectFrom state = false ∨ tcpConnectFrom state = true ∧
          ∃ e, sockets.tcp_calls.active_ends before.ifaceState.cx remote from_ = ok (.Err e)))
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ =
      ok (.Err e, before.sockets.tcp, before.ifaceState.cx)) :
    KeepsProgram o s (PublicCall.connect (p := p) handle minted remote from_ _ _ _ ran) := by
  refine keepsProgram_no_call rfl ?_ fun program tells => tells.2.1 ▸ program
  rcases why with row | ⟨place, state, row, read, past | ⟨opens, e, ends_⟩⟩
  · simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, Std.bind_ok]
  · simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, read, past, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  · simp only [PublicCall.TcpCallsOf, tcpConnectCalls, row, read, opens, ends_, Std.bind_ok, ↓reduceIte,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem keepsProgram_accept_unknown {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidHandle, before.sockets, listener)) :
    KeepsProgram o s (PublicCall.accept (p := p) listener named _ _ _ ran) :=
  keepsProgram_no_call rfl (by simp only [PublicCall.TcpCallsOf, tcpAcceptCalls, row, status, Std.bind_ok])
    fun program tells => tells.2.1 ▸ program

/-- A listener on port 0 whose row is CLOSED with nothing to hand over. -/
theorem keepsProgram_accept_port {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {st : sockets.tcp.TcpStatus} {place : Usize}
    (zero : listener.«local».port = 0#u16) (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets handle = ok true)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .Unaddressable, before.sockets, listener)) :
    KeepsProgram o s (PublicCall.accept (p := p) listener named _ _ _ ran) :=
  keepsProgram_no_call rfl (by simp only [PublicCall.TcpCallsOf, tcpAcceptCalls, held, status, closed, tcpAcceptWay,
    nothing, tcpListenCalls, row, zero, Std.bind_ok, ↓reduceIte]) fun program tells => tells.2.1 ▸ program

theorem keepsProgram_close_unknown
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle =
      ok (.Err .InvalidHandle, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.closeTcp (p := p) handle minted _ _ ran) :=
  keepsProgram_no_call rfl (by simp only [PublicCall.TcpCallsOf, tcpCloseCalls, row, Std.bind_ok])
    fun program tells =>
      tells.2.1 ▸ program.ending_unheld fun held => program.tcp_not_refused held row

#print axioms keepsProgram_listen_unknown
#print axioms keepsProgram_listen_port
#print axioms keepsProgram_connect_no_call
#print axioms keepsProgram_accept_unknown
#print axioms keepsProgram_accept_port
#print axioms keepsProgram_close_unknown

end StackAccept
