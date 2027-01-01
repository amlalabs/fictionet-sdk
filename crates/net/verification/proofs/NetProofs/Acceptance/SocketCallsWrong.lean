import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import NetProofs.Acceptance.SocketCalls
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Top.Glue.PollPublicTcpLoopbackAdd
import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # Wrong socket calls do not meet the statement

* `trusting`: `shutdown` answers Ok for a handle that names no socket, and ends nothing.
* `noError`: `take_error` says there is no error, whatever the handle.
* `blind`: every read of a listener says that its handle names no socket.
* `keepsOld`: a listener's `set_options` answers Ok and changes nothing.
* `leaves`: `abort` answers Ok for a stream and frees no row.
* `forgets`: the local address of a datagram is never told.

`socket_calls_real_use` is a network the constructors make, with a handle that names no socket on it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

def trusting : SocketCalls := { nativeSockets with shutdown := fun _ n _ => ok (.Ok (), n) }

def noError : SocketCalls := { nativeSockets with takeTcpError := fun _ n _ => ok (.Ok none, n) }

def blind : SocketCalls :=
  { nativeSockets with
    listenerStatus := fun _ _ _ => ok (.Err ())
    isListening := fun _ _ _ => ok (.Err ())
    listenerOptions := fun _ _ _ => ok (.Err ()) }

def keepsOld : SocketCalls :=
  { nativeSockets with setListenerOptions := fun _ n listener _ => ok (.Ok (), n, listener) }

def leaves : SocketCalls := { nativeSockets with abortStream := fun _ n _ => ok (.Ok (), n) }

def forgets : SocketCalls := { nativeSockets with localAddress := fun _ => ok none }

/-! ## A real network -/

private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8
private def keys : fictionet_layer_link.Sources := ⟨⟨zeros⟩, ⟨zeros⟩⟩

private abbrev Lo := OwnedLoopbackNet

private def plain : sockets.tcp.TcpOptions :=
  { timeout := none, keep_alive := none, ack_delay := none, nagle_enabled := true, hop_limit := none, tos := 0#u8
    congestion_control := .Reno, timestamps := true }

/-- A listener that waits for memory for its one client. -/
private def waiter : TcpListener :=
  { listening := { first := none, last := none, held := 0#usize, backlog := 1#usize, «local» := ⟨none, 80#u16⟩
                   buffers := loopbackTcpBuffers, options := plain } }

/-- Of any table there is a handle that names no socket. -/
private theorem some_stray (table : Lo.TcpTable) : ∃ stray : TcpStream, stray.h.tag ≠ 0#u64 ∧
    sockets.tcp.TcpSockets.row_of Lo.tcp table stray.h = ok (.Err ()) := by
  by_cases one_ : ∃ e, table.entries.slice[UScalar.cast .Usize 0#u32]? = some e ∧ e.tag = 1#u64
  · obtain ⟨e, at_, tag⟩ := one_
    refine ⟨{ h := { tag := 2#u64, row := 0#u32 } }, by decide,
      tcpSockets_row_of_err_of_ne (es := table.entries.slice) rfl fun other here => ?_⟩
    obtain rfl := Option.some.inj (at_.symm.trans here)
    rw [tag]
    decide
  · exact ⟨{ h := { tag := 1#u64, row := 0#u32 } }, by decide,
      tcpSockets_row_of_err_of_ne (es := table.entries.slice) rfl fun e here same => one_ ⟨e, here, same⟩⟩

/-- A network the constructors make, and a handle that names no socket on it. -/
private theorem some_net : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (stray : TcpStream),
    Nonempty (PublicNetStart Lo initial) ∧ stateOf n dev = initial ∧ stray.h.tag ≠ 0#u64 ∧
      sockets.tcp.TcpSockets.row_of Lo.tcp n.sockets.tcp stray.h = ok (.Err ()) := by
  obtain ⟨fresh, make, _⟩ := bare_ip_loopback_interface StackEffect.sampleOwned_room StackEffect.sampleIp_room keys ⟨zeros⟩ ⟨zeros⟩ ⟨0#u64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨_, tcp, udp, makeTcp, makeUdp, made, _⟩ := set.before_sync
  have start : PublicNetStart Lo ⟨fresh, ⟨[], none⟩, ss⟩ :=
    { linkArenas := LinkLayerAcceptance.ownedArenas, ipArenas := StackEffect.sampleIp
      packetBytes := 1500#usize, waiting := StackEffect.sampleIp_waiting, address := none, linkSources := keys
      ports := ⟨zeros⟩, ipv4Ids := ⟨zeros⟩, device := ⟨[], none⟩, now := ⟨0#u64⟩, fresh
      receiveLimit := fresh.stack.link.receive_limit, id := 0#u32, tcpCfg := _, tcpArenas := _, tcpKey := zeros
      cookieKey := none, tcpFresh := tcp, tcpHost := tcp, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
      udp, udpEntries := _, ifaceNew := make
      limited := interface_set_receive_limit_kept _
      tcpNew := makeTcp, installed := rfl, udpNew := makeUdp, socketsNew := made }
  obtain ⟨stray, minted, unknown⟩ := some_stray ss.tcp
  exact ⟨_, { iface := { core := fresh }, sockets := ss }, ⟨[], none⟩, stray, ⟨start⟩, rfl, minted, unknown⟩

/-! ## The wrong ones -/

theorem blind_refuted : ¬ SocketCallsMeet blind := by
  intro meets
  obtain ⟨_, n, _⟩ := some_net
  cases Result.ok_injective (meets.1.waiting Lo n waiter rfl).1

theorem keepsOld_refuted : ¬ SocketCallsMeet keepsOld := by
  intro meets
  obtain ⟨_, n, _⟩ := some_net
  have run := meets.2.1.setWaitingOptions Lo n waiter { plain with nagle_enabled := false } rfl
  rw [ite_eq_right (show ¬ NoHops { plain with nagle_enabled := false } by simp [NoHops, plain])] at run
  have kept := congrArg (·.listening.options.nagle_enabled) (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
  cases kept

theorem trusting_refuted : ¬ SocketCallsMeet trusting := by
  intro meets
  obtain ⟨_, n, _, stray, _, _, _, unknown⟩ := some_net
  have run := meets.2.1.shutdown Lo n stray
  rw [tcpSockets_close_invalid_handle unknown, Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem noError_refuted : ¬ SocketCallsMeet noError := by
  intro meets
  obtain ⟨_, n, _, stray, _, _, _, unknown⟩ := some_net
  have run := meets.2.1.takeTcpError Lo n stray
  rw [tcpSockets_take_icmp_error_refused unknown, Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem leaves_refuted : ¬ SocketCallsMeet leaves := by
  intro meets
  obtain ⟨_, n, _, stray, _, _, _, unknown⟩ := some_net
  have run := meets.2.1.abortStream Lo n stray
  rw [socketSet_remove_tcp_invalid_handle_iff.mpr ⟨unknown, rfl⟩, Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem forgets_refuted : ¬ SocketCallsMeet forgets := by
  intro meets
  have here : addresses.Address := .V4 (Array.repeat 4#usize 1#u8)
  cases Result.ok_injective (meets.2.2.localAddress { remote := { address := here, port := 53#u16 }, «local» := some here })

/-- A real use: a network the constructors make, and a handle that is not one of its own. The stack answers that
it names no socket. The native run beside this file has the sockets that live. -/
theorem socket_calls_real_use : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (stray : TcpStream),
    Nonempty (PublicNetStart Lo initial) ∧ stateOf n dev = initial ∧ stray.h.tag ≠ 0#u64 ∧
      sockets.tcp.TcpSockets.status Lo.tcp n.sockets.tcp stray.h = ok (.Err ()) := by
  obtain ⟨initial, n, dev, stray, start, same, minted, unknown⟩ := some_net
  exact ⟨initial, n, dev, stray, start, same, minted, tcpSockets_status_err_of_row_of_err unknown⟩

#print axioms trusting_refuted
#print axioms noError_refuted
#print axioms blind_refuted
#print axioms keepsOld_refuted
#print axioms leaves_refuted
#print axioms forgets_refuted
#print axioms socket_calls_real_use

end NetAccept
