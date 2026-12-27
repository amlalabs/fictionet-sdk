import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger

/-! # The whole-stack statement, `Tells`: the TCP calls the socket set refuses for the handle or the option

Four arms of `TellsTcp`: the refusals of `set_options`, `remove_tcp`, `release_tcp` and `abort`. A
handle is refused only when the program does not hold it, and options only for that or for a hop
limit of 0; the ledger stays. Stated for a call in which TCP's record gained no user call
(`calls = []`): that the record gains none in a refused call is the law of the call that names what it
saw, and is NOT proved here.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem tellsTcp_options_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {asked : sockets.tcp.TcpOptions} {e : sockets.tcp.OptionsError} {next : p.TcpTable}
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpOptions handle asked (.Err e)) := by
  rcases tcpSockets_set_options_err_spec ran with ⟨rfl, refused⟩ | ⟨rfl, zero⟩
  · exact ⟨rfl, rfl, fun held => program.tcp_not_refused held refused⟩
  · exact ⟨rfl, rfl, zero⟩

theorem tellsTcp_remove_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpRemove handle (.Err e)) :=
  ⟨fun held => program.tcp_not_refused held (socketSet_remove_tcp_invalid_handle_iff.mp ran).1, rfl, rfl⟩

theorem tellsTcp_release_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpRelease handle (.Err e)) :=
  ⟨fun held => program.tcp_not_refused held (socketSet_release_tcp_invalid_handle_readback ran).1, rfl, rfl⟩

theorem tellsTcp_abort_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpAbort handle (.Err e)) := by
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, entry, selected⟩
  · exact ⟨fun held => program.tcp_not_refused held refused, rfl, rfl⟩
  · exact (tcpSockets_abort_refused selected.selected ran).elim

#print axioms tellsTcp_options_refused
#print axioms tellsTcp_remove_refused
#print axioms tellsTcp_release_refused
#print axioms tellsTcp_abort_refused

end StackAccept
