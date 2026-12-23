import NetProofs.Acceptance.SocketCalls
import NetProofs.Lemmas.Calls.SocketsOn
import NetProofs.Lemmas.Calls.Views
import NetProofs.Top.Calls.Abort
import NetProofs.Top.Calls.Addresses
import NetProofs.Top.Calls.Bootstrap
import NetProofs.Top.Calls.ListenerView
import NetProofs.Top.Calls.PollParts
import NetProofs.Top.Calls.SocketView

/-! # What a program reads and sets of a socket is the stack's -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

private theorem reads_meet : ReadsMeet nativeSockets where
  tcpStatus _ n stream := by simp only [nativeSockets, net_tcp_eq, Std.bind_ok, tcp_view_status_eq (sharedRef _) rfl]
  tcpOptions _ n stream := by simp only [nativeSockets, net_tcp_eq, Std.bind_ok, tcp_view_options_eq (sharedRef _) rfl]
  udpStatus _ _ bound n _ _ names := by
    simp only [nativeSockets, net_udp_eq bound n names, Std.bind_ok, udp_view_status_eq (sharedRef _) rfl]
  udpOptions _ _ bound n _ _ names := by
    simp only [nativeSockets, net_udp_eq bound n names, Std.bind_ok, udp_view_options_eq (sharedRef _) rfl]
  waiting _ n listener none := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_status_eq (sharedRef _) (sharedRef _) rfl rfl,
      listener_view_is_listening_eq (sharedRef _) (sharedRef _) rfl rfl,
      listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl, none, and_self]
  listenerStatus _ n listener _ row := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_status_eq (sharedRef _) (sharedRef _) rfl rfl, row]
  isListening _ n listener _ row := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok,
      listener_view_is_listening_eq (sharedRef _) (sharedRef _) rfl rfl, row]
  listenerOptions _ n listener _ row := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl, row]

/-- The table a `SocketsOn` lends to write, over a `&mut` of it. -/
private theorem lent_on {Table K : Type} (held : fictionet_net.net.view.SocketsOn Table K) :
    (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut K (mutRef Table)).deref_mut held =
      ok (held.sockets, fun left => { held with sockets := left }) := by
  simp only [sockets_on_deref_mut_eq, mutRef, Std.bind_ok, id]

private theorem changes_meet : ChangesMeet nativeSockets where
  setTcpOptions _ n stream options := by
    simp only [nativeSockets, net_tcp_mut_eq, Std.bind_ok, Std.uncurry, tcp_view_set_options_eq (mutRef _) options rfl,
      Std.bind_assoc]
    rfl
  shutdown _ n stream := by
    simp only [nativeSockets, net_tcp_mut_eq, Std.bind_ok, Std.uncurry, tcp_view_shutdown_eq (mutRef _) rfl, Std.bind_assoc]
    rfl
  takeTcpError _ n stream := by
    simp only [nativeSockets, net_tcp_mut_eq, Std.bind_ok, Std.uncurry, tcp_view_take_error_eq (mutRef _) rfl, Std.bind_assoc]
    rfl
  takeAbandoned _ n stream := by
    simp only [nativeSockets, net_tcp_mut_eq, Std.bind_ok, Std.uncurry, tcp_view_take_abandoned_eq (mutRef _) rfl,
      Std.bind_assoc]
    rfl
  setUdpOptions _ _ bound n _ _ options names := by
    simp only [nativeSockets, net_udp_mut_eq bound n names, Std.bind_ok, Std.uncurry,
      udp_view_set_options_eq _ options (lent_on _), Std.bind_assoc]
    rfl
  takeUdpError _ _ bound n _ _ names := by
    simp only [nativeSockets, net_udp_mut_eq bound n names, Std.bind_ok, Std.uncurry,
      udp_view_take_error_eq _ (lent_on _), Std.bind_assoc]
    rfl
  setWaitingOptions _ n listener options none := by
    simp only [nativeSockets, net_listener_mut_eq, Std.bind_ok, Std.uncurry, listener_view_set_options_eq, none]
    split <;> (rw [Std.bind_ok]; rfl)
  setListenerOptions _ n listener _ options row := by
    simp only [nativeSockets, net_listener_mut_eq, Std.bind_ok, Std.uncurry, listener_view_set_options_eq, row,
      Std.bind_assoc]
    rfl
  abortStream _ := abort_stream_eq
  abortWaiting _ n listener none := (abort_listener_eq n listener).trans (by rw [none])
  abortListener _ n listener _ row := (abort_listener_eq n listener).trans (by rw [row]; rfl)
  startBootstrap _ := start_bootstrap_eq
  endBootstrap _ := end_bootstrap_eq
  pollMaintenance _ := poll_maintenance_eq

private theorem addresses_meet : AddressesMeet nativeSockets where
  metadata := metadata_new_eq
  endpoint := metadata_endpoint_eq
  localAddress := metadata_local_address_eq

/-- Each call of `net` that reads a socket, sets its options, ends it or starts and ends its search for an
address is the stack's call its documentation names, on every network and every socket. -/
theorem socket_calls_are_the_stacks : SocketCallsAreTheStacks := ⟨reads_meet, changes_meet, addresses_meet⟩

#print axioms socket_calls_are_the_stacks

end NetAccept
