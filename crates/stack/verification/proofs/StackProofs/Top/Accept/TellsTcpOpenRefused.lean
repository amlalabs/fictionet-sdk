import StackProofs.Top.Accept.ActiveEndsRefused
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.NoWay
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # `Tells`: `listen`, `connect`, `accept` and `close` refused before any host call

The arms of `TellsTcp` for a refusal the socket set gave by itself, TCP not asked: a handle that names no
socket, a port of zero, ends that no connection has.

NOT proved here: `listen` and `accept` where TCP refused the passive OPEN and `connect` where it refused the active
one (`TellsTcpListenRefused`, `TellsTcpConnectRefused`), `connect` from a state with a connection, and `close` where TCP refused it or took it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {handle : sockets.TcpHandle}

theorem tellsTcp_listen_unknown (program : ProgramOf o s before g r) (at_ : sockets.ListenEndpoint)
    (refused : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ())) (r' : Records)
    (step : Step) : TellsTcp o s r' step [] g g (.tcpListen handle at_ (.Err .InvalidHandle)) :=
  ⟨fun _ h => (nomatch h), .handle fun held => program.tcp_not_refused held refused, rfl⟩

theorem tellsTcp_listen_port {at_ : sockets.ListenEndpoint} (zero : at_.port = 0#u16) (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g g (.tcpListen handle at_ (.Err .Unaddressable)) :=
  ⟨fun _ h => (nomatch h), .port zero, rfl⟩

theorem tellsTcp_connect_unknown (program : ProgramOf o s before g r) (remote : addresses.Endpoint)
    (from_ : sockets.ListenEndpoint)
    (refused : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ())) (r' : Records)
    (step : Step) : TellsTcp o s r' step [] g g (.tcpConnect handle remote from_ (.Err .InvalidHandle)) :=
  ⟨fun _ h => (nomatch h), rfl, .handle fun held => program.tcp_not_refused held refused⟩

/-- No ends to open. The addresses are those of the running stack (`AddressesHeld.start`, `.step`), and the MTU
is the one the settings and the device share. -/
theorem tellsTcp_connect_ends {m : PublicModel p} (reached : PublicReached p before m)
    (settings : StackAcceptJoin.HoldsSettings s m) (held : AddressesHeld before.ifaceState.cx)
    {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint} {e : sockets.tcp.ConnectError}
    (none_ : sockets.tcp_calls.active_ends p.link.mem p.ip.mem before.ifaceState.cx before.ifaceState.stack remote from_ = ok (.Err e))
    {r' : Records} (log : r'.ipLog = m.ipLog) {step : Step} (clock : step.now = before.ifaceState.now.micros.val)
    (addressing : iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok step.addressing) :
    TellsTcp o s r' step [] g g (.tcpConnect handle remote from_ (.Err e)) := by
  have shown : step.addressing = before.ifaceState.cx.addressing :=
    (Library.ok_inj ((public_context_reads before.ifaceState).addressing.symm.trans addressing)).symm
  refine ⟨fun _ h => (nomatch h), rfl, ?_⟩
  rw [shown, clock, ← StackAcceptJoin.last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead]
  refine connectRefused_of_active_ends (settings.mtu.trans reached.lower.deviceMtu.symm) (fun found picked => ?_)
    (fun _ family => no_way_of_reaches reached settings.ip log family) none_
  cases found with
  | none => exact noSource_of_none reached held settings.ip log (source_for_iff.mp picked)
  | some _ => exact sourceFor_of_picked reached held settings.ip log (source_for_iff.mp picked)

theorem tellsTcp_accept_unknown (program : ProgramOf o s before g r) {listener : sockets.listener.Listening}
    (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ())) (r' : Records)
    (step : Step) : TellsTcp o s r' step [] g g (.tcpAccept listener (.Err .InvalidHandle) listener) :=
  ⟨fun _ h => (nomatch h), rfl, rfl,
    .handle handle row fun held => program.tcp_not_refused held (tcpSockets_status_err_spec status)⟩

theorem tellsTcp_accept_port {listener : sockets.listener.Listening} (zero : listener.«local».port = 0#u16)
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g g (.tcpAccept listener (.Err .Unaddressable) listener) :=
  ⟨fun _ h => (nomatch h), rfl, rfl, .port zero⟩

theorem tellsTcp_accept_option {listener : sockets.listener.Listening} (zero : listener.options.hop_limit = some 0#u8)
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g g (.tcpAccept listener (.Err .InvalidOption) listener) :=
  ⟨fun _ h => (nomatch h), rfl, rfl, .option zero⟩

theorem tellsTcp_close_unknown (program : ProgramOf o s before g r)
    (refused : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ())) (r' : Records)
    (step : Step) : TellsTcp o s r' step [] g (g.ending handle none) (.tcpClose handle .unknownHandle) :=
  ⟨fun _ h => (nomatch h), rfl, fun held => program.tcp_not_refused held refused⟩

#print axioms tellsTcp_listen_unknown
#print axioms tellsTcp_listen_port
#print axioms tellsTcp_connect_unknown
#print axioms tellsTcp_connect_ends
#print axioms tellsTcp_accept_unknown
#print axioms tellsTcp_accept_port
#print axioms tellsTcp_accept_option
#print axioms tellsTcp_close_unknown

end StackAccept
