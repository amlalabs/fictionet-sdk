import NetProofs.Acceptance.SocketCalls
import NetProofs.Lemmas.Calls.SocketsOn
import NetProofs.Lemmas.Calls.Views
import NetProofs.Top.Calls.Abort
import NetProofs.Top.Calls.Addresses
import NetProofs.Top.Calls.Bootstrap
import NetProofs.Top.Calls.ListenerView
import NetProofs.Top.Calls.PollParts
import NetProofs.Top.Calls.SocketView
import NetProofs.Top.Calls.WaitingListener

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
      listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl, sockets.listener.TcpSockets.listener_status,
      sockets.listener.TcpSockets.listener_options, none, showing, told, Option.any_none, and_self]
  listenerStatus _ n listener := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_status_eq (sharedRef _) (sharedRef _) rfl rfl]
  isListening _ n listener := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_is_listening_eq (sharedRef _) (sharedRef _) rfl rfl]
  listenerOptions _ n listener := by
    simp only [nativeSockets, net_listener_eq, Std.bind_ok, listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl]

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
      udp_view_set_options_eq (mutRef _) options rfl, Std.bind_assoc]
    rfl
  takeUdpError _ _ bound n _ _ names := by
    simp only [nativeSockets, net_udp_mut_eq bound n names, Std.bind_ok, Std.uncurry,
      udp_view_take_error_eq (mutRef _) rfl, Std.bind_assoc]
    rfl
  setWaitingOptions _ n listener options none := by
    simp only [nativeSockets, net_listener_mut_eq, Std.bind_ok, Std.uncurry, listener_view_set_options_eq,
      set_listener_options_none none, NoHops]
    split <;> simp only [Std.bind_ok, Std.uncurry_apply_pair]
  setListenerOptions _ n listener options := by
    simp only [nativeSockets, net_listener_mut_eq, Std.bind_ok, Std.uncurry, listener_view_set_options_eq,
      Std.bind_assoc]
    rfl
  abortStream _ := abort_stream_eq
  abortWaiting _ n listener none := (abort_listener_eq n listener).trans (by
    rw [sockets.listener.SocketSet.abort_listener, give_up_none none, Std.bind_ok]; rfl)
  abortListener _ := abort_listener_eq
  startBootstrap _ := start_bootstrap_eq
  endBootstrap _ := end_bootstrap_eq

private theorem addresses_meet : AddressesMeet nativeSockets where
  metadata := metadata_new_eq
  endpoint := metadata_endpoint_eq
  localAddress := metadata_local_address_eq

/-- Each call of `net` that reads a socket, sets its options, ends it or starts and ends its search for an
address is the stack's call its documentation names, on every network and every socket. -/
theorem socket_calls_are_the_stacks : SocketCallsAreTheStacks := ⟨reads_meet, changes_meet, addresses_meet⟩

#print axioms socket_calls_are_the_stacks

end NetAccept
