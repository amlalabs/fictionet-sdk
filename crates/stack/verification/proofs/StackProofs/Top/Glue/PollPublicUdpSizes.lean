import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepAccept
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepLearnNeighbour4
import StackProofs.Top.Glue.PollNetTraceStepReleaseTcp
import StackProofs.Top.Glue.PollNetTraceStepRemoveTcp
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom
import StackProofs.Top.Glue.PollPublicUdpLifecycleSettled
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import UdpLayer.Top.New

/-! # The sizes of the UDP queues are those UDP was made with

The socket set takes no other sizes when it is made, and no public call writes them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A new network tells the sizes of its UDP configuration. -/
theorem PublicNetStart.udp_sizes {state : p.State} (start : PublicNetStart p state) :
    state.sockets.udp.queue_entries = start.udpCfg.entries ∧
      state.sockets.udp.queue_bytes = start.udpCfg.payload_bytes := by
  obtain ⟨_, told, sizes⟩ := (socket_set_new_fields start.socketsNew).udpTold
  cases Library.ok_inj (told.symm.trans (UdpLayerSim.udp_new_tells_config start.udpNew))
  exact sizes

/-- No public call changes them. -/
theorem PublicReached.udp_sizes_kept {before after : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) (call : PublicCall p before after) :
    UdpSizesKept before.sockets.udp after.sockets.udp := by
  have storage := p.storage.udpLayer
  have entriesLaw := p.storage.udpEntries
  have table := reached.udp.carrier.table
  have unwritten : ∀ {next : p.Sockets}, next = { before.sockets with tcp := next.tcp } →
      UdpSizesKept before.sockets.udp next.udp := fun rest => by rw [rest]; exact ⟨rfl, rfl⟩
  cases call with
  | poll _ _ _ ran => exact (public_poll_udp_aged storage entriesLaw ran).sizes
  | pollIngressSingle _ _ _ ran => exact (public_poll_ingress_single_udp_aged storage entriesLaw ran).sizes
  | pollEgress _ _ _ ran => exact (public_poll_egress_udp_aged storage entriesLaw ran).sizes
  | applyRoutes _ _ waits ran => exact (public_sync_udp_aged storage (StackEffect.apply_routes_ran waits ran).2).sizes
  | setAnyIp _ _ _ ran => exact (public_sync_udp_aged storage (StackEffect.set_any_ip_ran ran).2.2).sizes
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact ⟨rfl, rfl⟩
    · exact (tell_ip_addrs_udp_aged storage entriesLaw tells).sizes
  | learnNeighbour4 _ _ _ _ ran => exact (udpSocketUnblocked_aged storage (interface_learn_neighbour4_told ran)).sizes
  | addTcp _ _ ran => exact unwritten (add_tcp_keeps_host ran).1
  | removeTcp _ _ _ _ ran => exact unwritten (tcp_remove_only ran)
  | releaseTcp _ _ _ _ ran => exact unwritten (tcp_release_only ran)
  | accept _ _ _ _ _ ran =>
    obtain ⟨_, _, _, rest⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
      p.storage.tcpLayer.rows ran
    exact unwritten rest
  | addUdp _ _ ran =>
    exact (udpSockets_add_added storage entriesLaw table
      (udpRoomCall_of_add (after := before.withSockets _) ran).1).1.sizes
  | removeUdp _ minted _ _ ran =>
    have closed := (udpRoomCall_of_remove (after := before.withSockets _) ran).1
    rw [(udpSockets_close_native_exact storage.rows entriesLaw table minted closed).1.facade_fields]
    exact ⟨rfl, rfl⟩
  | closeUdp _ minted _ _ ran =>
    rw [StackEffect.udp_view_close] at ran
    rw [(udpSockets_close_native_exact storage.rows entriesLaw table minted ran).1.facade_fields]
    exact ⟨rfl, rfl⟩
  | bindUdp _ _ _ _ _ ran => exact (public_bind_steady ran).sizes
  | setUdpOptions _ minted _ _ _ ran =>
    exact (udpSockets_set_options_steady entriesLaw table minted (StackEffect.udp_view_set_options p.udp ▸ ran)).sizes
  | takeUdpError _ minted _ _ ran =>
    exact (udpSockets_take_error_steady entriesLaw table minted (StackEffect.udp_view_take_error p.udp ▸ ran)).sizes
  | permitBootstrap _ _ _ _ ran =>
    exact (udpPermit_aged (socketSet_permit_ipv4_bootstrap_call storage.rows ran)).sizes
  | endBootstrap _ _ _ _ ran =>
    exact (socketSet_end_ipv4_bootstrap_call storage.rows entriesLaw ran).steady.sizes
  | udpSendSlice _ _ _ _ _ _ ran =>
    exact (udpSockets_send_slice_fields storage entriesLaw (StackEffect.udp_view_send_slice p.udp ▸ ran)).2.2.1
  | udpSendRoom handle _ len to_ answer back written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    have rest : loanReturned answer written = udpRoomReturned answer written := by cases answer <;> rfl
    rw [rest]
    have keeps := (NativeUdpSplitSend.room (after := before.withUdp (back (udpRoomReturned answer written)))
      handle len to_ answer back written ran length rfl rfl).keeps storage entriesLaw
    rw [keeps.table]
    exact ⟨rfl, rfl⟩
  | giveUpUdpRoom _ _ _ _ ran =>
    rw [StackEffect.udp_view_give_up_room] at ran
    rw [(udpSockets_give_up_room_call entriesLaw ran).rest]
    exact ⟨rfl, rfl⟩
  | udpSendWritten handle _ answer next ran =>
    rw [StackEffect.udp_view_send_written] at ran
    have keeps := (NativeUdpSplitSend.written (after := before.withUdp next) handle answer ran rfl).keeps
      storage entriesLaw
    rw [keeps.table]
    exact ⟨rfl, rfl⟩
  | udpRecv _ _ _ _ ran => exact (udpSockets_recv_steady storage (StackEffect.udp_view_recv p.udp ▸ ran)).sizes
  | udpRecvSlice _ _ _ _ _ _ ran =>
    exact (udpSockets_recv_slice_steady storage (StackEffect.udp_view_recv_slice p.udp ▸ ran)).sizes
  | _ => exact ⟨rfl, rfl⟩

#print axioms PublicNetStart.udp_sizes
#print axioms PublicReached.udp_sizes_kept

end StackGlue.Poll
