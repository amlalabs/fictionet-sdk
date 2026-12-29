import NetProofs.Lemmas.Calls.TcpNames
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpCalls

/-! # The TCP handle `Net` answers names the row it took

`net.listen_with` and `net.connect_with` answer the handle of a row that was free. After the call the handle
finds that row, and the row is in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- A listener `net.listen_with(local, options)` answers holds a handle, of a row that was free and that it names. -/
theorem listen_with_names {p : PublicProfile} {T : Type} {into : core.convert.Into T NetAccept.ListenEnd}
    {«local» : T} {n n' : NetOf p} {options : sockets.tcp.TcpOptions}
    {listener : fictionet_net.net.handles.TcpListener} (dev : p.D)
    (ran : fictionet_net.net.Net.listen_with p.tcp p.udp p.link.mem into n «local» options = ok (.Ok listener, n')) :
    ∃ h, listener.listening.row = some h ∧ TcpOpened n.sockets.tcp n'.sockets.tcp h := by
  obtain ⟨_, _, calls, made⟩ := listen_with (dev := dev) ran
  generalize after : stateOf n' dev = last at calls made
  generalize took : (core.result.Result.Ok listener : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | taken h minted next added kept changed last asked =>
    cases took
    obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries added
    exact ⟨h, rfl, .of_taken row ((tcp_set_options_kept p.storage.tcpEntries
      (StackEffect.tcp_view_set_options _ ▸ changed)).kept.tags.trans
      (tcp_listen_kept p.storage.tcpEntries (StackEffect.tcp_view_listen _ ▸ asked)).kept.tags)⟩
  | _ => cases took

/-- The stream `net.connect_with(remote, local, options)` answers holds the handle of a row that was free once the routes
were in force, and that it names. -/
theorem connect_with_names {p : PublicProfile} {T S : Type}
    {intoRemote : core.convert.Into T addresses.Endpoint}
    {into : core.convert.Into S NetAccept.LocalEnd} {remote : T} {«local» : S}
    {n n' : NetOf p} {options : sockets.tcp.TcpOptions}
    {stream : fictionet_net.net.handles.TcpStream} (dev : p.D)
    (ran : fictionet_net.net.Net.connect_with p.tcp p.udp p.link.mem intoRemote into n remote «local» options = ok (.Ok stream, n')) :
    ∃ asked, NetAccept.routed n = ok asked ∧ TcpOpened asked.sockets.tcp n'.sockets.tcp stream.h := by
  obtain ⟨_, _, asked, _, _, routes, calls, made⟩ := connect_with (dev := dev) ran
  refine ⟨asked, routes, ?_⟩
  generalize after : stateOf n' dev = last at calls made
  generalize took : (core.result.Result.Ok stream : core.result.Result _ _) = answer at made
  have left : n'.sockets = last.sockets := by rw [← after]; rfl
  rw [left]
  cases made with
  | taken h minted next added kept changed _ _ last context asked =>
    cases took
    obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries added
    exact .of_taken row ((tcp_set_options_kept p.storage.tcpEntries
      (StackEffect.tcp_view_set_options _ ▸ changed)).kept.tags.trans
      (tcp_connect_kept p.storage.tcpEntries (StackEffect.tcp_view_connect _ ▸ asked)).kept.tags)
  | _ => cases took

end NetCalls
