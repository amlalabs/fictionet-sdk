import StackProofs.Effect.AddUdp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicReachedSettings
import StackProofs.Top.Glue.PollPublicReachedSettingsTags
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendLive
import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollReturnsTcpTableAccept
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls
import StackProofs.Top.Glue.PollTcpRowsNumberedNew
import StackProofs.Top.Glue.PollNetTraceStepTcpSendRoom
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import TcpLayer.Top.Join.Released

/-! # What every public call keeps of the TCP table, beside `PublicReached`

`add_tcp` and `options` return only on a table that counts its named sockets and whose stored times
fit a `Duration`. A new socket set has both, and each of the 72 calls keeps them. The count goes
with what `TcpTableReady` says beside it, which the poll's proof already carries.

The third fact is that the TCP row of an entry in use has the generation of the OPEN the entry keeps, and that
of a free entry generation 0. The fourth is that every entry has a row, and that no row in LISTEN has
something to send. They hold because the states here start at `PublicNetStart`, whose TCP layer is fresh from
`Tcp::new`. `SocketSet::new` on a TCP layer that was used before is not covered: after `OpenPassive` and
`Abort` on the layer, the new set has a free entry over a row with a generation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

structure PublicTcpTableKept (p : PublicProfile) (table : p.TcpTable) : Prop extends TcpRowsNumbered p.tcp table where
  ready : TcpTableReady p.tcp table
  fit : TcpTableSettingsFit p.tcp table
  /-- Every entry in use has a tag other than 0. -/
  tagged : TcpNamedTagged p.tcp table

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- Every public call is a step of the socket set. -/
theorem PublicCall.socket_step (call : PublicCall p before after) :
    SocketSetStep p.tcp p.udp before.sockets after.sockets := by
  cases call with
  | poll _ _ _ ran => exact .poll ran
  | pollIngressSingle _ _ _ ran => exact .poll_ingress_single ran
  | pollEgress _ _ _ ran => exact .poll_egress ran
  | syncSockets _ ran => exact .sync_sockets ran
  | setAnyIp _ _ _ ran => exact .sync_sockets (StackEffect.set_any_ip_ran ran).2.2
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, syncs⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact .untouched rfl
    · exact .sync_sockets syncs
  | learnNeighbour4 _ _ _ _ ran => exact .unblocked (stack_learn_neighbour4_told ran).2
  | addTcp _ _ ran => exact .add_tcp ran
  | removeTcp _ _ _ _ ran => exact .remove_tcp ran
  | releaseTcp _ _ _ _ ran => exact .release_tcp ran
  | accept _ _ _ _ _ ran => exact .accept ran
  | listen _ _ _ _ _ ran => exact .tcp (.listen ran)
  | connect _ _ _ _ _ _ _ ran => exact .tcp (.connect ran)
  | setTcpOptions _ _ _ _ _ ran => exact .tcp (.set_options ran)
  | closeTcp _ _ _ _ ran => exact .tcp (.close ran)
  | abortTcp _ _ _ _ ran => exact .tcp (.abort ran)
  | takeTcpIcmpError _ _ _ _ ran => exact .tcp (.take_icmp_error ran)
  | takeAbandoned _ _ _ _ ran => exact .tcp (.take_abandoned ran)
  | tcpSendSlice _ _ _ _ _ ran => exact .tcp (.send_slice ran)
  | tcpSendRoom _ _ _ _ _ ran _ => exact .tcp (.send_room ran)
  | tcpSendWritten _ _ _ _ _ ran => exact .tcp (.send_written ran)
  | tcpRecvSlice _ _ _ _ _ _ ran => exact .tcp (.recv_slice ran)
  | tcpConsume _ _ _ _ _ ran => exact .tcp (.consume ran)
  | tcpPeekSlice _ _ _ _ _ _ ran => exact .tcp (.peek_slice ran)
  | addUdp _ _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact .untouched (by rw [← (Library.ok_pair_inj ran).2])
  | removeUdp _ _ _ _ ran =>
    unfold sockets.SocketSet.remove_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact .untouched (by rw [← (Library.ok_pair_inj ran).2])
  | bindUdp _ _ _ _ _ ran => exact .untouched (public_bind_tcp ran)
  | permitBootstrap _ _ _ _ ran => exact .untouched (permit_ipv4_bootstrap_tcp ran)
  | endBootstrap _ _ _ _ ran => exact .untouched (end_ipv4_bootstrap_tcp ran)
  | pollMaintenance _ _ _ ran => exact .poll_maintenance ran
  | _ => exact .untouched rfl

/-- One entry written over one that keeps its naming. -/
private theorem written_kept {one two : p.TcpTable} {handle : sockets.TcpHandle} {slot : Usize}
    {entry next : sockets.TcpEntry} (selected : TcpEntryAt p.tcp one handle slot entry)
    (wrote : TcpEntryWritten p.tcp one two slot entry next) (state : next.state = entry.state)
    (tag : next.tag = entry.tag) (generation : next.generation = entry.generation) : TcpCallKept p.tcp handle one two :=
  ⟨fun refused => (by rw [selected.selected] at refused; cases Library.ok_inj refused),
    .of_meta ⟨by rw [wrote.frame], by rw [wrote.frame], wrote.metaEq state tag generation⟩⟩

/-- A send room that was not given leaves the table, whatever the caller does. -/
private theorem no_room_kept {one : p.TcpTable} {handle : sockets.TcpHandle} {error : sockets.tcp.SendError} {back}
    (run : sockets.tcp_data.TcpSockets.send_room p.tcp one handle = ok (.Err error, back)) (ended) :
    TcpCallKept p.tcp handle one (back ended) := by
  unfold sockets.tcp_data.TcpSockets.send_room at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨fun _ => rfl, .refl _⟩
  | Ok slot =>
    refine ⟨fun refused => (by rw [row] at refused; cases Library.ok_inj refused), ?_⟩
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
    | Ok nm =>
      obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨room, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases room with
        | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .same rfl rfl
        | some pair =>
          obtain ⟨front, second⟩ := pair
          simp only [uncurry_apply_pair] at run
          obtain ⟨empty, _, run⟩ := Library.bind_ok_inv run
          cases empty with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .same rfl rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨entry, _⟩, _, run⟩ := Library.bind_ok_inv run
            cases entry <;> cases (Library.ok_pair_inj run).1

theorem tcp_send_room_answer_kept {one : p.TcpTable} {handle : sockets.TcpHandle} {answer} {back}
    (run : sockets.tcp_data.TcpSockets.send_room p.tcp one handle = ok (answer, back)) (ended) :
    TcpCallKept p.tcp handle one (back ended) := by
  cases answer with
  | Ok _ => exact tcp_send_room_kept p.storage.tcpEntries run _
  | Err _ => exact no_room_kept run _

theorem tcp_take_icmp_error_kept {one two : p.TcpTable} {handle : sockets.TcpHandle} {answer}
    (run : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp one handle = ok (answer, two)) :
    TcpCallKept p.tcp handle one two := by
  obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused p.storage.tcpEntries one handle
  · rw [tcpSockets_take_icmp_error_refused refused] at run
    rw [← (Library.ok_pair_inj run).2]; exact ⟨fun _ => rfl, .refl _⟩
  · obtain ⟨_, run', wrote⟩ := tcpSockets_take_icmp_error_at p.storage.tcpEntries at_
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (run'.symm.trans run)
    exact written_kept at_ wrote rfl rfl rfl

theorem tcp_take_abandoned_kept {one two : p.TcpTable} {handle : sockets.TcpHandle} {answer}
    (run : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp one handle = ok (answer, two)) :
    TcpCallKept p.tcp handle one two := by
  obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused p.storage.tcpEntries one handle
  · rw [tcpSockets_take_abandoned_refused refused] at run
    rw [← (Library.ok_pair_inj run).2]; exact ⟨fun _ => rfl, .refl _⟩
  · obtain ⟨_, run', wrote⟩ := tcpSockets_take_abandoned_at p.storage.tcpEntries at_
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (run'.symm.trans run)
    exact written_kept at_ wrote rfl rfl rfl

/-- `add_tcp` gives an entry a tag and counts it; `remove_tcp` and `release_tcp` take both back.
The other calls name no socket and let none go. -/
private theorem PublicReached.ready_kept (reached : PublicReached p before m)
    (ready : TcpTableReady p.tcp before.sockets.tcp) (call : PublicCall p before after) :
    TcpTableReady p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  cases call with
  | poll _ _ _ ran =>
    exact public_poll_keeps_tcp_table rows entries reached.lower.maxTime reached.lower.timeRead reached.tcp_host_sound
      ready ran
  | pollIngressSingle _ _ _ ran =>
    exact (reached.poll_ingress_single_polled ran).from_start.ready rows entries reached.tcp_host_sound ready
  | pollEgress _ _ _ ran =>
    exact (reached.poll_egress_polled ran).from_start.ready rows entries reached.tcp_host_sound ready
  | syncSockets _ ran =>
    exact (sync_sockets_polled ran).ready rows entries reached.tcp_host_sound ready
  | setAnyIp _ _ _ ran => exact (sync_sockets_polled (StackEffect.set_any_ip_ran ran).2.2).ready rows entries reached.tcp_host_sound ready
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, syncs⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact ready
    · exact (sync_sockets_polled syncs).ready rows entries reached.tcp_host_sound ready
  | learnNeighbour4 _ _ _ _ ran =>
    exact (unblocked_polled (stack_learn_neighbour4_told ran).2).ready rows entries reached.tcp_host_sound ready
  | addTcp _ _ ran => exact ready.add_tcp entries ran
  | removeTcp _ minted _ _ ran => exact ready.remove_tcp entries rows minted ran
  | releaseTcp _ minted _ _ ran => exact ready.release_tcp entries rows minted ran
  | accept _ minted _ _ _ ran => exact ready.accept entries minted ran
  | listen _ minted _ _ _ ran => exact ready.call minted (tcp_listen_kept entries ran)
  | connect _ minted _ _ _ _ _ ran => exact ready.call minted (tcp_connect_kept entries ran)
  | setTcpOptions _ minted _ _ _ ran => exact ready.call minted (tcp_set_options_kept entries ran)
  | closeTcp _ minted _ _ ran => exact ready.call minted (tcp_close_kept entries ran)
  | abortTcp _ minted _ _ ran => exact ready.call minted (tcp_abort_kept entries ran)
  | takeTcpIcmpError _ minted _ _ ran => exact ready.call minted (tcp_take_icmp_error_kept ran)
  | takeAbandoned _ minted _ _ ran => exact ready.call minted (tcp_take_abandoned_kept ran)
  | tcpSendSlice _ minted _ _ _ ran => exact ready.call minted (tcp_send_slice_kept entries ran)
  | tcpSendRoom _ minted _ _ _ ran _ => exact ready.call minted (tcp_send_room_answer_kept ran _)
  | tcpSendWritten _ minted _ _ _ ran => exact ready.call minted (tcp_send_written_kept entries ran)
  | tcpRecvSlice _ minted _ _ _ _ ran => exact ready.call minted (tcp_recv_slice_kept entries ran)
  | tcpConsume _ minted _ _ _ ran => exact ready.call minted (tcp_consume_kept entries ran)
  | tcpPeekSlice _ minted _ _ _ _ ran => exact ready.call minted (tcp_peek_slice_kept entries ran)
  | addUdp _ _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]; exact ready
  | removeUdp _ _ _ _ ran =>
    unfold sockets.SocketSet.remove_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]; exact ready
  | bindUdp _ _ _ _ _ ran => rw [public_bind_tcp ran]; exact ready
  | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact ready
  | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact ready
  | pollMaintenance _ _ _ ran =>
    exact (reached.poll_maintenance_polled ran).from_start.ready rows entries reached.tcp_host_sound ready
  | _ => exact ready

/-- `remove_udp` leaves the TCP table. -/
theorem remove_udp_tcp {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss next : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {handle : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.remove_udp tcp udp ss handle = ok (answer, next)) : next.tcp = ss.tcp := by
  unfold sockets.SocketSet.remove_udp at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rw [← (Library.ok_pair_inj ran).2]

/-- `listen` and `connect` open the row of a named entry; a removed socket's entry is free once TCP
settled its row. No other call numbers a row, frees an entry or writes what it opened. -/
private theorem PublicReached.numbered_kept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) :
    TcpRowsNumbered p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  have live := reached.tcpLive
  have numbered := kept.toTcpRowsNumbered
  have frame := tcpOpenedKept_frame entries before.sockets.tcp fun _ => False
  have start : TcpOpenedKept p.tcp (fun _ => False) before.sockets.tcp before.sockets.tcp := .refl _
  cases call with
  | poll _ _ _ ran =>
    exact (public_poll_tcp_table_polled rows entries reached.lower.maxTime
      reached.lower.timeRead ran).from_start.rows_numbered
      entries p.storage.tcpLayer numbered (frame.polled.poll ran start)
  | pollIngressSingle _ _ _ ran =>
    exact (reached.poll_ingress_single_polled ran).from_start.rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.phase.poll_ingress_single frame.polled.finish_egress_poll ran start)
  | pollEgress _ _ _ ran =>
    exact (reached.poll_egress_polled ran).from_start.rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.poll_egress ran start)
  | syncSockets _ ran =>
    exact (sync_sockets_polled ran).rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.phase.sync_sockets ran start)
  | setAnyIp _ _ _ ran => exact (sync_sockets_polled (StackEffect.set_any_ip_ran ran).2.2).rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.phase.sync_sockets (StackEffect.set_any_ip_ran ran).2.2 start)
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, syncs⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact numbered
    · exact (sync_sockets_polled syncs).rows_numbered entries p.storage.tcpLayer numbered
        (frame.polled.phase.sync_sockets syncs start)
  | learnNeighbour4 _ _ _ _ ran =>
    have told := (stack_learn_neighbour4_told ran).2
    exact (unblocked_polled told).rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.phase.unblocked told start)
  | addTcp _ _ ran => exact live.numbered_add_tcp numbered ran
  | removeTcp _ _ _ _ ran => exact live.numbered_remove_tcp numbered ran
  | releaseTcp _ minted _ _ ran => exact live.numbered_release_tcp kept.ready.entries numbered minted ran
  | accept _ minted _ _ _ ran => exact live.numbered_accept kept.ready numbered minted ran
  | listen _ minted _ _ _ ran => exact live.numbered_listen kept.ready.entries numbered minted ran
  | connect _ minted _ _ _ _ _ ran =>
    exact live.numbered_connect kept.ready.entries numbered minted reached.lower.deviceMtu ran
  | setTcpOptions _ _ _ _ _ ran => exact live.numbered_set_options numbered ran
  | closeTcp _ _ _ _ ran =>
    exact live.numbered_kept numbered (public_tcp_close_ran rows ran) (tcp_close_kept entries ran).kept
      (frame.close ran start)
  | abortTcp _ _ _ _ ran =>
    exact live.numbered_kept numbered (public_tcp_abort_ran rows ran) (tcp_abort_kept entries ran).kept
      (frame.abort ran start)
  | takeTcpIcmpError handle _ _ _ ran =>
    have opened := frame.take_icmp_error ran start
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_icmp_error_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact numbered
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_icmp_error_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact live.numbered_kept numbered (.of_host (by rw [wrote.frame]) (by rw [wrote.frame]))
        (written_kept at_ wrote rfl rfl rfl).kept opened
  | takeAbandoned handle _ _ _ ran =>
    have opened := frame.take_abandoned ran start
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_abandoned_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact numbered
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_abandoned_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact live.numbered_kept numbered (.of_host (by rw [wrote.frame]) (by rw [wrote.frame]))
        (written_kept at_ wrote rfl rfl rfl).kept opened
  | tcpSendSlice _ _ _ _ _ ran =>
    exact live.numbered_kept numbered (public_tcp_send_slice_ran p.storage.tcpBuffers (fun _ _ place =>
      ⟨(open_resolution_rows_ringWf reached.tcp.1 place).1, reached.tcp.1.owned_of_send place⟩) ran)
      (tcp_send_slice_kept entries ran).kept (frame.send_slice ran start)
  | tcpSendRoom _ _ _ _ _ ran length =>
    exact live.numbered_kept numbered (reached.tcp_send_room_calls ran length).ran
      (tcp_send_room_answer_kept ran _).kept
      (frame.send_room ran _ start)
  | tcpSendWritten _ _ _ _ _ ran =>
    exact live.numbered_kept numbered (public_tcp_send_written_calls entries p.storage.tcpBuffers
      (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).1) ran).choose_spec.2.ran
        (tcp_send_written_kept entries ran).kept (frame.send_written ran start)
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    exact live.numbered_kept numbered (public_tcp_recv_slice_ran (fun _ _ place =>
      (open_resolution_rows_ringWf reached.tcp.1 place).2) ran) (tcp_recv_slice_kept entries ran).kept
      (frame.recv_slice ran start)
  | tcpConsume _ _ _ _ _ ran =>
    exact (public_tcp_consume_calls ran).elim fun _ made =>
      live.numbered_kept numbered made.2.ran (tcp_consume_kept entries ran).kept (frame.consume ran start)
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    have same := (StackEffect.tcpSockets_peek_slice_effect.mp ran).frame
    exact live.numbered_kept numbered (.of_host (congrArg (·.host) same) (congrArg (·.now) same))
      (tcp_peek_slice_kept entries ran).kept (frame.peek_slice ran start)
  | addUdp _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact numbered
  | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]; exact numbered
  | bindUdp _ _ _ _ _ ran => rw [public_bind_tcp ran]; exact numbered
  | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact numbered
  | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact numbered
  | pollMaintenance _ _ _ ran =>
    exact (reached.poll_maintenance_polled ran).from_start.rows_numbered entries p.storage.tcpLayer numbered
      (frame.polled.phase.poll_maintenance ran start)
  | _ => exact numbered

/-- Every public call keeps the table. -/
theorem PublicReached.tcpTableKept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) :
    PublicTcpTableKept p after.sockets.tcp :=
  ⟨reached.numbered_kept kept call, reached.ready_kept kept.ready call,
    call.socket_step.keeps_settings_fit p.storage.tcpEntries kept.fit,
    (tcpNamedTagged_frame p.storage.tcpEntries).step (tcpNamedTagged_set p.storage.tcpEntries) call.socket_step
      kept.tagged⟩

/-- A new socket set has it. -/
theorem PublicNetStart.tcpTableKept {state : p.State} (start : PublicNetStart p state) (reached : PublicReached p state m) :
    PublicTcpTableKept p state.sockets.tcp := by
  refine ⟨⟨tcpFreeUnnamed_of_new p.storage.tcpLayer.rows start.tcpNew start.installed start.socketsNew,
      tcpNamedNumbered_of_new p.storage.tcpEntries start.socketsNew,
      tcpSeated_of_new p.storage.tcpEntries p.storage.tcpLayer.rows start.tcpNew start.installed start.socketsNew,
      tcpListens_of_new p.storage.tcpLayer.rows start.tcpNew start.installed start.socketsNew⟩, ?_,
    socketSet_new_tcp_settings_fit p.storage.tcpEntries start.socketsNew,
    socketSet_new_tcp_named_tagged p.storage.tcpEntries start.socketsNew⟩
  exact tcpTableReady_of_new p.storage.tcpLayer.rows p.storage.tcpEntries (deviceMtu := start.tcpHost.device_mtu)
    start.tcpNew start.installed rfl start.socketsNew reached.tcp_host_sound

#print axioms PublicReached.tcpTableKept
#print axioms PublicNetStart.tcpTableKept

end StackGlue.Poll
