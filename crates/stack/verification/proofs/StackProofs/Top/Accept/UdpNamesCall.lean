import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpRowNames
import StackProofs.Top.Glue.PollTcpTableRanAdd
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # What every public call does to the address and the port of UDP's rows

Only a bind that is taken and a close that finds its socket change what a row of UDP is bound to
(`PublicCall.udp_names`), and each changes its own row alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The address and the port each row of UDP is bound to. -/
abbrev udpNames (state : p.State) : Usize → Result (Option addresses.Address × U16) :=
  udpNameAt (udpMemOf p.udp) state.sockets.udp.udp.rows

theorem PublicCall.udp_names {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) :
    match shownBy call with
    | .udpBind h at_ (.Ok _) => ∃ (slot : Usize) (port : ReceivePort), slot.val = h.row.val ∧
        (∃ iface copied next, UdpBindTable before iface copied ∧
          fictionet_layer_udp.Udp.bind_at (udpMemOf p.udp) copied.udp slot
            { address := at_.address, port := at_.port, remote := none } = ok (.Bound port, next)) ∧
        udpNames after = Function.update (udpNames before) slot (ok (at_.address, port.port))
    | .udpClose h (.Ok _) => ∃ slot : Usize, slot.val = h.row.val ∧
        udpNames after = Function.update (udpNames before) slot (ok (none, 0#u16))
    | _ => udpNames after = udpNames before := by
  have storage := p.storage.udpLayer
  have entries := p.storage.udpEntries
  have memory := p.storage.udpMemory
  have rows := storage.rows
  have table := reached.udp.carrier.table
  have same : ∀ {x y : p.UdpTable}, y.udp = x.udp →
      udpNameAt (udpMemOf p.udp) y.udp.rows = udpNameAt (udpMemOf p.udp) x.udp.rows := fun h => by rw [h]
  have polled : (∃ mid, UdpTableAged p.udp before.sockets.udp mid ∧ StackEffect.UdpSwept p.udp mid after.sockets.udp) →
      udpNames after = udpNames before := fun ⟨_, aged, swept⟩ =>
    ((swept.reused storage entries memory).added.names rows).trans (aged.rows.names rows)
  have listener on := same (congrArg (·.udp) (call.listener_steps on .any trivial fun _ _ => trivial).1.udp_kept)
  cases call with
  | poll _ _ _ ran => exact polled (public_poll_udp_aged storage entries ran)
  | pollIngressSingle _ _ _ ran => exact polled (public_poll_ingress_single_udp_aged storage entries ran)
  | pollEgress _ _ _ ran => exact polled (public_poll_egress_udp_aged storage entries ran)
  | applyRoutes _ _ waits ran => exact (public_sync_udp_aged storage (StackEffect.apply_routes_ran waits ran).2).rows.names rows
  | setAnyIp _ _ _ ran => exact (public_sync_udp_aged storage (StackEffect.set_any_ip_ran ran).2.2).rows.names rows
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact rfl
    · exact (tell_ip_addrs_udp_aged storage entries tells).rows.names rows
  | learnNeighbour4 _ _ _ _ ran =>
    exact (udpSocketUnblocked_aged storage (interface_learn_neighbour4_told ran)).rows.names rows
  | addTcp _ _ _ ran => exact same (congrArg (·.udp.udp) (tcp_add_only ran))
  | removeTcp _ _ _ _ ran => exact same (congrArg (·.udp.udp) (tcp_remove_only ran))
  | releaseTcp _ _ _ _ ran => exact same (congrArg (·.udp.udp) (tcp_release_only ran))
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
  | addUdp _ answer _ ran =>
    have added := (socketSet_add_udp_native_exact storage entries memory table ran).1.added.names rows
    cases answer <;> exact added
  | removeUdp handle minted answer next ran =>
    have closed := udpSockets_close_names storage entries memory table minted
      (udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran).1
    cases answer <;> exact closed
  | closeUdp handle minted answer next ran =>
    rw [StackEffect.udp_view_close] at ran
    have closed := udpSockets_close_names storage entries memory table minted ran
    cases answer <;> exact closed
  | bindUdp _ _ _ answer _ ran =>
    obtain ⟨_, copied, _, table, bind, rfl⟩ := public_bind_of_run ran
    have kept := table.aged.rows.names rows
    cases answer with
    | Ok _ =>
      obtain ⟨slot, _, port, lookup, _, _, run⟩ := (udpSockets_checked_bind_of_run bind).bound_at
      obtain ⟨_, _, read, _⟩ := entries copied.entries
      obtain ⟨_, selected⟩ := udpSplitEntryAt_of_row_of read lookup
      exact ⟨slot, port, selected.row, ⟨_, _, _, table, run⟩, (udp_bind_at_names rows run).trans (by rw [kept])⟩
    | Err _ => exact (udpSockets_bind_refused_names rows bind).trans kept
  | setUdpOptions _ _ _ _ _ _ ran =>
    exact same (congrArg (·.udp) (udp_set_options_of_run entries (StackEffect.udp_view_set_options p.udp ▸ ran)).2)
  | takeUdpError _ _ _ _ ran =>
    exact same (congrArg (·.udp) (udp_take_error_of_run entries (StackEffect.udp_view_take_error p.udp ▸ ran)).2)
  | permitBootstrap _ _ _ _ ran =>
    exact (udpPermit_aged (socketSet_permit_ipv4_bootstrap_call rows ran)).rows.names rows
  | endBootstrap _ _ _ _ ran => exact (socketSet_end_ipv4_bootstrap_call rows entries ran).names
  | udpSendSlice _ _ _ _ _ _ ran =>
    exact udpSockets_send_slice_names storage entries (StackEffect.udp_view_send_slice p.udp ▸ ran)
  | udpSendRoom _ _ _ _ answer _ written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    have sent := (udpSockets_send_room_call storage entries ran written length).names
    cases answer <;> exact sent
  | udpSendWritten _ _ _ _ ran =>
    exact (udpSockets_send_written_call storage entries (StackEffect.udp_view_send_written p.udp ▸ ran)).names
  | giveUpUdpRoom _ _ _ _ ran =>
    rw [StackEffect.udp_view_give_up_room] at ran
    exact same (by rw [(udpSockets_give_up_room_call entries ran).rest])
  | udpRecv _ _ answer _ ran =>
    rw [StackEffect.udp_view_recv] at ran
    have native := native_udp_recv_of_run storage (reached.udp.carrier.rows.readable storage) ran
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl, _⟩ := native; exact head.names rows _
    | Err _ => exact native.names storage
  | udpRecvSlice _ _ _ answer _ _ ran =>
    rw [StackEffect.udp_view_recv_slice] at ran
    have native := native_udp_recv_slice_of_run storage (reached.udp.carrier.rows.readable storage) ran
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl, _⟩ := native; exact head.names rows _
    | Err why =>
      cases why with
      | Truncated => obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl⟩ := native; exact head.names rows _
      | InvalidHandle | WouldBlock => exact native.2.names storage
  | _ => exact same rfl

#print axioms PublicCall.udp_names

end StackAccept
