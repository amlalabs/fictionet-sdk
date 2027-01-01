import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStartUdp
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpUnboundIdle
import StackProofs.Top.Glue.PollTcpTableRanAdd
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # Every public call leaves a UDP socket without a port with nothing queued

`UdpUnboundIdle` holds when the network is made, and every public call keeps it, where the socket of a send that is
taken has a port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem _root_.StackGlue.Poll.PublicNetStart.udp_unbound_idle {state : p.State} (start : PublicNetStart p state) :
    UdpUnboundIdle p.udp state.sockets.udp := by
  obtain ⟨_, _, _, empty⟩ :=
    initial_socket_set_udp_history p.storage.udpLayer.rows p.storage.udpEntries start.udpNew start.socketsNew
  exact fun _ _ slot _ row _ rowAt _ => .inr (empty slot row rowAt)

theorem _root_.StackGlue.Poll.PublicCall.udp_unbound_idle {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after)
    (idle : UdpUnboundIdle p.udp before.sockets.udp)
    (bound : match shownBy call with
      | .udpSend h _ _ (.Ok _) | .udpRoom h _ _ (.Ok _) | .udpWritten h (.Ok _) =>
        UdpHandleBound p.udp before.sockets.udp h
      | _ => True) :
    UdpUnboundIdle p.udp after.sockets.udp := by
  have storage := p.storage.udpLayer
  have entries := p.storage.udpEntries
  have memory := p.storage.udpMemory
  have table := reached.udp.carrier.table
  have aged : UdpTableAged p.udp before.sockets.udp after.sockets.udp → UdpUnboundIdle p.udp after.sockets.udp :=
    fun kept => idle.steady storage.rows entries kept.steady
  have same : after.sockets.udp = before.sockets.udp → UdpUnboundIdle p.udp after.sockets.udp :=
    fun kept => by rw [kept]; exact idle
  have polled : (∃ mid, UdpTableAged p.udp before.sockets.udp mid ∧ StackEffect.UdpSwept p.udp mid after.sockets.udp) →
      UdpUnboundIdle p.udp after.sockets.udp := fun ⟨_, kept, swept⟩ =>
    have ⟨_, reused, occupied, _⟩ := swept.table storage entries memory (kept.steady.occupied table storage.rows)
    (idle.steady storage.rows entries kept.steady).reused entries reused occupied
  have listener on := same (call.listener_steps on .any trivial fun _ _ => trivial).1.udp_kept
  cases call with
  | poll _ _ _ ran => exact polled (public_poll_udp_aged storage entries ran)
  | pollIngressSingle _ _ _ ran => exact polled (public_poll_ingress_single_udp_aged storage entries ran)
  | pollEgress _ _ _ ran => exact polled (public_poll_egress_udp_aged storage entries ran)
  | applyRoutes _ _ waits ran => exact aged (public_sync_udp_aged storage (StackEffect.apply_routes_ran waits ran).2)
  | setAnyIp _ _ _ ran => exact aged (public_sync_udp_aged storage (StackEffect.set_any_ip_ran ran).2.2)
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact idle
    · exact aged (tell_ip_addrs_udp_aged storage entries tells)
  | learnNeighbour4 _ _ _ _ ran => exact aged (udpSocketUnblocked_aged storage (interface_learn_neighbour4_told ran))
  | addTcp _ _ _ ran => exact same (congrArg (·.udp) (tcp_add_only ran))
  | removeTcp _ _ _ _ ran => exact same (congrArg (·.udp) (tcp_remove_only ran))
  | releaseTcp _ _ _ _ ran => exact same (congrArg (·.udp) (tcp_release_only ran))
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
  | addUdp _ _ _ ran =>
    obtain ⟨add, ⟨_, occupied⟩, _⟩ := socketSet_add_udp_native_exact storage entries memory table ran
    exact idle.add entries add occupied
  | removeUdp _ minted _ next ran =>
    exact idle.close storage entries memory table minted
      (udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran).1
  | closeUdp _ minted _ _ ran =>
    exact idle.close storage entries memory table minted (StackEffect.udp_view_close p.udp ▸ ran)
  | bindUdp _ minted _ _ _ ran => exact idle.steady storage.rows entries (public_bind_steady minted ran)
  | setUdpOptions _ minted _ _ _ _ ran =>
    rw [StackEffect.udp_view_set_options] at ran
    exact idle.steady storage.rows entries (udpSockets_set_options_steady entries table minted ran)
  | takeUdpError _ minted _ _ ran =>
    rw [StackEffect.udp_view_take_error] at ran
    exact idle.steady storage.rows entries (udpSockets_take_error_steady entries table minted ran)
  | permitBootstrap _ _ _ _ ran =>
    exact idle.steady storage.rows entries
      (udpPermit_aged (socketSet_permit_ipv4_bootstrap_call storage.rows ran)).steady
  | endBootstrap _ _ _ _ ran =>
    exact idle.steady storage.rows entries (socketSet_end_ipv4_bootstrap_call storage.rows entries ran).steady
  | udpSendSlice _ _ _ _ _ _ ran =>
    exact idle.sendSlice storage entries
      (StackEffect.udp_view_send_slice p.udp ▸ ran) fun ok_ => by subst ok_; exact bound
  | udpSendRoom _ _ _ _ answer _ written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    have sent := udpSockets_send_room_call storage entries ran written length
    cases answer with
    | Ok _ => exact idle.sendRoom sent fun _ _ => bound
    | Err _ => exact idle.sendRoom sent nofun
  | udpSendWritten _ _ _ _ ran =>
    rw [StackEffect.udp_view_send_written] at ran
    exact idle.sendWritten (udpSockets_send_written_call storage entries ran) fun ok_ => by subst ok_; exact bound
  | giveUpUdpRoom _ _ _ _ ran =>
    exact idle.giveUpRoom (udpSockets_give_up_room_call entries (StackEffect.udp_view_give_up_room p.udp ▸ ran))
  | udpRecv _ _ _ _ ran =>
    exact idle.steady storage.rows entries (udpSockets_recv_steady storage (StackEffect.udp_view_recv p.udp ▸ ran))
  | udpRecvSlice _ _ _ _ _ _ ran =>
    exact idle.steady storage.rows entries (udpSockets_recv_slice_steady storage
      (StackEffect.udp_view_recv_slice p.udp ▸ ran))
  | _ => exact idle

#print axioms PublicNetStart.udp_unbound_idle
#print axioms PublicCall.udp_unbound_idle

end StackAccept
