import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.NoHostCalls

/-! # The step law for the TCP calls the socket set refused by itself

`KeepsProgram` for `remove_tcp`, `release_tcp`, `abort`, `set_options`, `accept` and `close` refused because the handle
names no socket, or the options are refused.

Nothing here is a clause of the whole-stack statement. -/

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
  exact keepsProgram_no_call rfl (removeTcp_refused_no_call ran) fun program tells => tells.2.2 ▸ program

theorem keepsProgram_releaseTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨-, rfl⟩ := socketSet_release_tcp_invalid_handle_readback ran
  exact keepsProgram_no_call rfl (releaseTcp_refused_no_call ran) fun program tells => tells.2.2 ▸ program

theorem keepsProgram_abortTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.abortTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨-, rfl⟩ := tcpSockets_abort_err_spec ran
  exact keepsProgram_no_call rfl (abortTcp_refused_no_call ran) fun program tells => tells.2.2 ▸ program

theorem keepsProgram_setTcpOptions_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.tcp.TcpOptions) (e : sockets.tcp.OptionsError) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (.Err e, next)) :
    KeepsProgram o s
      (PublicCall.setTcpOptions (p := p) (before := before) handle minted options (.Err e) next ran) := by
  obtain rfl := tcpSockets_set_options_err_eq ran
  exact keepsProgram_no_call rfl (setTcpOptions_refused_no_call ran) fun program tells => tells.2.1 ▸ program

theorem keepsProgram_accept_unknown {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidHandle, before.sockets, listener)) :
    KeepsProgram o s (PublicCall.accept (p := p) listener named _ _ _ ran) :=
  keepsProgram_no_call rfl (accept_unknown_no_call row status ran)
    fun program tells => tells.2.1 ▸ program

theorem keepsProgram_close_unknown
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle =
      ok (.Err .InvalidHandle, before.sockets.tcp)) :
    KeepsProgram o s (PublicCall.closeTcp (p := p) handle minted _ _ ran) :=
  keepsProgram_no_call rfl (close_unknown_no_call row ran)
    fun program tells =>
      tells.2.1 ▸ program.ending_unheld fun held => program.tcp_not_refused held row

#print axioms keepsProgram_removeTcp_refused
#print axioms keepsProgram_releaseTcp_refused
#print axioms keepsProgram_abortTcp_refused
#print axioms keepsProgram_setTcpOptions_refused
#print axioms keepsProgram_accept_unknown
#print axioms keepsProgram_close_unknown

end StackAccept
