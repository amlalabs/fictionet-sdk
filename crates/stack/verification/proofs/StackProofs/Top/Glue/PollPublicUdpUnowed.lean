import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollNetTraceUdpSendWritten
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollPublicUdpRefusalTold
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFill
import UdpLayer.Lemmas.Sim.BindFrame
import UdpLayer.Top.SendErrorKept

/-! # Between two public calls UDP owes no refusal

UDP notes a datagram's refusal by IP in one slot (`send_error`) until the socket hears of it. A poll and a slow sync
hand it up before they return, and no other call notes one. So the slot is empty when a program calls, and a sync
starts with nothing owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

private theorem synced_unowed {s : p.Iface} {set synced : p.Sockets} (unowed : set.udp.udp.send_error = none)
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s set = ok synced) : synced.udp.udp.send_error = none := by
  obtain ⟨needs, _, slow⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false => cases Library.ok_inj slow; exact unowed
  | true => exact (sync_sockets_slow_keeps_send_error slow).trans unowed

/-- Every public call leaves none. -/
theorem PublicReached.udpUnowed (reached : PublicReached p before m) (unowed : before.sockets.udp.udp.send_error = none)
    (call : PublicCall p before after) : after.sockets.udp.udp.send_error = none := by
  have entries := p.storage.udpEntries
  have layer := p.storage.udpLayer
  have table := reached.udp.carrier.table
  have kept {next : p.UdpTable} (unmoved : next.udp.send_error = before.sockets.udp.udp.send_error) :
      next.udp.send_error = none :=
    unmoved.trans unowed
  have closed {next : p.UdpTable} {handle : sockets.UdpHandle} {answer} (minted : handle.tag ≠ 0#u64)
      (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
      next.udp.send_error = none := by
    have done := (udpSockets_close_outcome layer entries p.storage.udpMemory table minted ran).2
    cases answer with
    | Err _ => exact kept (by rw [done.2])
    | Ok _ => obtain ⟨_, _, _, _, done⟩ := done; exact kept (by rw [done.fields])
  have listener on := (call.listener_steps on .any trivial fun _ _ => trivial).1.udp_kept
  cases call with
  | poll _ _ _ ran => exact poll_told layer entries p.storage.udpMemory ran
  | pollIngressSingle _ _ _ ran => exact poll_ingress_single_told layer entries p.storage.udpMemory ran
  | pollEgress _ _ _ ran => exact poll_egress_told layer entries p.storage.udpMemory ran
  | applyRoutes _ _ waits ran => exact synced_unowed unowed (StackEffect.apply_routes_ran waits ran).2
  | setAnyIp _ _ _ ran => exact synced_unowed unowed (StackEffect.set_any_ip_ran ran).2.2
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact unowed
    · obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran tells
      exact pull_phase_told pull
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, _, _, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran (interface_learn_neighbour4_told ran)
    exact kept (udp_unblock_told unblocks)
  | addTcp _ _ next ran =>
    change next.udp.udp.send_error = none
    rw [socketSet_add_tcp_keeps_udp ran]; exact unowed
  | removeTcp _ _ _ next ran =>
    change next.udp.udp.send_error = none
    rw [socketSet_remove_tcp_keeps_udp ran]; exact unowed
  | releaseTcp _ _ _ next ran =>
    change next.udp.udp.send_error = none
    rw [socketSet_release_tcp_keeps_udp ran]; exact unowed
  | openListener | accept | closeListener | abortListener | setListenerOptions =>
    exact (congrArg (·.udp.send_error) (listener rfl)).trans unowed
  | addUdp _ _ next ran =>
    have add := (socketSet_add_udp_native_exact layer entries p.storage.udpMemory table ran).1
    exact kept (next := next.udp) (by rw [add.added.layer])
  | removeUdp _ minted _ _ ran => exact closed minted (socketSet_remove_udp_closes ran).1
  | closeUdp _ minted _ _ ran => exact closed minted (StackEffect.udp_view_close p.udp ▸ ran)
  | bindUdp _ _ _ _ _ ran =>
    obtain ⟨_, copied, _, table, bind, rfl⟩ := public_bind_of_run ran
    have still : copied.udp.send_error = none := by
      obtain ⟨_, _, _, checks, rfl⟩ := copy_to_udp_iff.1 table.2
      exact (UdpLayerTop.check_sources_keeps_send_error _ checks).trans unowed
    cases udpSockets_checked_bind_of_run bind with
    | invalidHandle | missingRow | occupiedRow => exact still
    | checked _ _ _ _ _ _ _ bound =>
      exact Eq.trans (by rw [(UdpLayerSim.bind_at_frame (udpRowsOkOfLawful layer.rows) bound).fields]) still
  | setUdpOptions _ _ _ _ _ next ran =>
    rw [StackEffect.udp_view_set_options] at ran
    exact kept (next := next) (by rw [(udp_set_options_of_run entries ran).2])
  | takeUdpError _ _ _ next ran =>
    rw [StackEffect.udp_view_take_error] at ran
    exact kept (next := next) (by rw [(udp_take_error_of_run entries ran).2])
  | permitBootstrap _ _ _ next ran =>
    change next.udp.udp.send_error = none
    cases socketSet_permit_ipv4_bootstrap_call layer.rows ran with
    | invalidHandle | refused => exact unowed
    | again _ _ _ _ _ frame | fresh _ _ _ _ _ _ _ frame => rw [frame]; exact unowed
  | endBootstrap _ _ _ next ran =>
    change next.udp.udp.send_error = none
    cases socketSet_end_ipv4_bootstrap_call layer.rows entries ran with
    | invalidHandle | noRow => exact unowed
    | ended _ _ frame => rw [frame]; exact unowed
  | udpSendSlice _ _ _ _ answer next ran =>
    rw [StackEffect.udp_view_send_slice] at ran
    cases answer with
    | Err _ => exact kept (next := next) (by rw [(udp_send_slice_refused_of_run layer entries ran).2.1.sameFields])
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, wrote⟩ := udpSockets_send_slice_pushed layer entries ran
      exact kept (next := next) (by rw [wrote.fields])
  | udpSendRoom _ _ _ _ answer back written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    have filled := (udpSockets_send_room_call layer entries ran written length).filled length
    rw [← show loanReturned answer written = udpRoomReturned answer written by cases answer <;> rfl] at filled
    exact kept (next := back (loanReturned answer written)) (by rw [filled.fields])
  | udpSendWritten _ _ _ _ ran =>
    exact kept (udpSockets_send_written_call layer entries
      (StackEffect.udp_view_send_written p.udp ▸ ran)).report_slot.1
  | giveUpUdpRoom _ _ _ next ran =>
    rw [StackEffect.udp_view_give_up_room] at ran
    exact kept (next := next) (by rw [(udpSockets_give_up_room_call entries ran).rest])
  | udpRecv _ _ answer _ ran =>
    rw [StackEffect.udp_view_recv] at ran
    have done := native_udp_recv_of_run layer (reached.udp.carrier.rows.readable layer) ran
    cases answer with
    | Err _ => cases done <;> exact unowed
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := done; exact unowed
  | udpRecvSlice _ _ _ answer _ _ ran =>
    rw [StackEffect.udp_view_recv_slice] at ran
    have done := native_udp_recv_slice_of_run layer (reached.udp.carrier.rows.readable layer) ran
    cases answer with
    | Err why =>
      cases why with
      | Truncated => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := done; exact unowed
      | _ => obtain ⟨_, done⟩ := done; cases done <;> exact unowed
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := done; exact unowed
  | _ => exact unowed

/-- A new socket set has none. -/
theorem PublicNetStart.udpUnowed (start : PublicNetStart p after) : after.sockets.udp.udp.send_error = none := by
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq]
  exact (UdpLayerTop.udp_new_made _ _ _ _ _ start.udpNew).layerSendError

#print axioms PublicReached.udpUnowed
#print axioms PublicNetStart.udpUnowed

end StackGlue.Poll
