import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.AddUdp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollNetTraceAddressesGiven
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicReachedSettings
import StackProofs.Top.Glue.PollPublicReachedSettingsTags
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendLive
import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollReturnsTcpTableListener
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
fit a `Duration`. A new socket set has both, and every public call keeps them. The count goes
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

/-- Every public call is a step of the socket set, or on a listener a run of them. -/
theorem PublicCall.socket_step (call : PublicCall p before after) (tagged : TcpNamedTagged p.tcp before.sockets.tcp) :
    SocketSetStep p.tcp p.udp before.sockets after.sockets := by
  have listener on := SocketSetStep.listener (call.listener_steps on
    (tcpNamedTagged_names p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory) tagged fun _ => id).1
  cases call with
  | poll _ _ _ ran => exact .poll ran
  | pollIngressSingle _ _ _ ran => exact .poll_ingress_single ran
  | pollEgress _ _ _ ran => exact .poll_egress ran
  | applyRoutes _ _ waits ran => exact .sync_sockets (StackEffect.apply_routes_ran waits ran).2
  | setAnyIp _ _ _ ran => exact .sync_sockets (StackEffect.set_any_ip_ran ran).2.2
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact .untouched rfl
    · exact .tell_ip_addrs tells
  | learnNeighbour4 _ _ _ _ ran => exact .unblocked (interface_learn_neighbour4_told ran)
  | addTcp _ _ _ ran => exact .add_tcp ran
  | removeTcp _ _ _ _ ran => exact .remove_tcp ran
  | releaseTcp _ _ _ _ ran => exact .release_tcp ran
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
  | listen _ _ _ _ _ ran => exact .tcp (.listen (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect _ _ _ _ _ _ _ ran => exact .tcp (.connect (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | setTcpOptions _ _ _ _ _ ran => exact .tcp (.set_options (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  | closeTcp _ _ _ _ ran => exact .tcp (.close (StackEffect.tcp_view_close p.tcp ▸ ran))
  | abortTcp _ _ _ _ ran => exact .tcp (.abort (StackEffect.tcp_view_abort p.tcp ▸ ran))
  | takeTcpIcmpError _ _ _ _ ran => exact .tcp (.take_icmp_error (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran))
  | takeAbandoned _ _ _ _ ran => exact .tcp (.take_abandoned (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran))
  | tcpSendSlice _ _ _ _ _ ran => exact .tcp (.send_slice (StackEffect.tcp_view_send_slice p.tcp ▸ ran))
  | tcpSendRoom _ _ _ _ _ ran _ => exact .tcp (.send_room (StackEffect.tcp_view_send_room p.tcp ▸ ran))
  | tcpSendWritten _ _ _ _ _ ran => exact .tcp (.send_written (StackEffect.tcp_view_send_written p.tcp ▸ ran))
  | tcpRecvSlice _ _ _ _ _ _ ran => exact .tcp (.recv_slice (StackEffect.tcp_view_recv_slice p.tcp ▸ ran))
  | tcpConsume _ _ _ _ _ ran => exact .tcp (.consume (StackEffect.tcp_view_consume p.tcp ▸ ran))
  | tcpPeekSlice _ _ _ _ _ _ ran => exact .tcp (.peek_slice (StackEffect.tcp_view_peek_slice p.tcp ▸ ran))
  | addUdp _ _ _ ran =>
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

/-- A call on a listener keeps the rows numbered and the table ready. -/
private theorem PublicReached.listener_kept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) (on : call.onListener = true) :
    TcpRowsNumbered p.tcp after.sockets.tcp ∧ TcpTableReady p.tcp after.sockets.tcp :=
  reached.tcpLive.listener_kept kept.toTcpRowsNumbered kept.ready (call.listener_steps on
    (tcpNamedTagged_names p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory) kept.tagged fun _ => id).1

/-- `add_tcp` gives an entry a tag and counts it; `remove_tcp` and `release_tcp` take both back.
The other calls name no socket and let none go. -/
private theorem PublicReached.ready_kept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) :
    TcpTableReady p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  have ready := kept.ready
  have listener := reached.listener_kept kept call
  cases call with
  | poll _ _ _ ran =>
    exact public_poll_keeps_tcp_table rows entries reached.lower.maxTime reached.lower.timeRead reached.tcp_host_sound
      ready ran
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, _, _, moved⟩ := reached.poll_ingress_single_polled ran
    exact moved.ready rows entries { reached.tcp_host_sound with } (ready.clocked rows reached.tcp_host_sound _ _)
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, moved⟩ := reached.poll_egress_polled ran
    exact moved.ready rows entries { reached.tcp_host_sound with } (ready.clocked rows reached.tcp_host_sound _ _)
  | applyRoutes _ _ waits ran =>
    exact (sync_sockets_polled 0#u64 (StackEffect.apply_routes_ran waits ran).2).ready rows entries reached.tcp_host_sound ready
  | setAnyIp _ _ _ ran =>
    exact (sync_sockets_polled 0#u64 (StackEffect.set_any_ip_ran ran).2.2).ready rows entries reached.tcp_host_sound ready
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, gives, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact ready
    · obtain ⟨_, there⟩ := reached.given gives
      exact (there.tell_ip_addrs_polled 0#u64 tells).ready rows entries { reached.tcp_host_sound with }
        (ready.clocked rows reached.tcp_host_sound _ _)
  | learnNeighbour4 _ _ _ _ ran =>
    exact (unblocked_polled 0#u64 (interface_learn_neighbour4_told ran)).ready rows entries reached.tcp_host_sound ready
  | addTcp _ _ _ ran => exact reached.tcpLive.ready_add_tcp kept.seated.sized ready ran
  | removeTcp _ minted _ _ ran => exact ready.remove_tcp entries rows minted ran
  | releaseTcp _ minted _ _ ran => exact ready.release_tcp entries rows minted ran
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact (listener rfl).2
  | listen _ minted _ _ _ ran =>
    exact ready.call minted (tcp_listen_kept entries (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect _ minted _ _ _ _ _ ran =>
    exact ready.call minted (tcp_connect_kept entries (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | setTcpOptions _ minted _ _ _ ran =>
    exact ready.call minted (tcp_set_options_kept entries (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  | closeTcp _ minted _ _ ran =>
    exact ready.call minted (tcp_close_kept entries (StackEffect.tcp_view_close p.tcp ▸ ran))
  | abortTcp _ minted _ _ ran =>
    exact ready.call minted (tcp_abort_kept entries (StackEffect.tcp_view_abort p.tcp ▸ ran))
  | takeTcpIcmpError _ minted _ _ ran =>
    exact ready.call minted (tcp_take_icmp_error_kept (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran))
  | takeAbandoned _ minted _ _ ran =>
    exact ready.call minted (tcp_take_abandoned_kept (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran))
  | tcpSendSlice _ minted _ _ _ ran =>
    exact ready.call minted (tcp_send_slice_kept entries (StackEffect.tcp_view_send_slice p.tcp ▸ ran))
  | tcpSendRoom _ minted _ _ _ ran _ =>
    exact ready.call minted (tcp_send_room_answer_kept (StackEffect.tcp_view_send_room p.tcp ▸ ran) _)
  | tcpSendWritten _ minted _ _ _ ran =>
    exact ready.call minted (tcp_send_written_kept entries (StackEffect.tcp_view_send_written p.tcp ▸ ran))
  | tcpRecvSlice _ minted _ _ _ _ ran =>
    exact ready.call minted (tcp_recv_slice_kept entries (StackEffect.tcp_view_recv_slice p.tcp ▸ ran))
  | tcpConsume _ minted _ _ _ ran =>
    exact ready.call minted (tcp_consume_kept entries (StackEffect.tcp_view_consume p.tcp ▸ ran))
  | tcpPeekSlice _ minted _ _ _ _ ran =>
    exact ready.call minted (tcp_peek_slice_kept entries (StackEffect.tcp_view_peek_slice p.tcp ▸ ran))
  | addUdp _ _ _ ran =>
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
  have listener := reached.listener_kept kept call
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, moved⟩ := public_poll_tcp_table_polled rows entries reached.lower.maxTime reached.lower.timeRead ran
    exact moved.rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory { numbered with seated := { numbered.seated with } } (frame.polled.poll ran start)
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, _, _, moved⟩ := reached.poll_ingress_single_polled ran
    exact moved.rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory { numbered with seated := { numbered.seated with } }
      (frame.polled.phase.poll_ingress_single frame.polled.finish_poll ran start)
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, moved⟩ := reached.poll_egress_polled ran
    exact moved.rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory { numbered with seated := { numbered.seated with } }
      (frame.polled.poll_egress ran start)
  | applyRoutes _ _ waits ran =>
    have told := (StackEffect.apply_routes_ran waits ran).2
    exact (sync_sockets_polled 0#u64 told).rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory numbered
      (frame.polled.phase.sync_sockets told start)
  | setAnyIp _ _ _ ran =>
    have told := (StackEffect.set_any_ip_ran ran).2.2
    exact (sync_sockets_polled 0#u64 told).rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory numbered
      (frame.polled.phase.sync_sockets told start)
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, gives, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact numbered
    · obtain ⟨_, there⟩ := reached.given gives
      exact (there.tell_ip_addrs_polled 0#u64 tells).rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory { numbered with seated := { numbered.seated with } }
        (frame.polled.phase.tell_ip_addrs tells start)
  | learnNeighbour4 _ _ _ _ ran =>
    have told := interface_learn_neighbour4_told ran
    exact (unblocked_polled 0#u64 told).rows_numbered entries p.storage.tcpLayer p.storage.tcpMemory numbered
      (frame.polled.phase.unblocked told start)
  | addTcp _ _ _ ran => exact live.numbered_add_tcp numbered ran
  | removeTcp _ _ _ _ ran => exact live.numbered_remove_tcp numbered ran
  | releaseTcp _ minted _ _ ran => exact live.numbered_release_tcp kept.ready.entries numbered minted ran
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact (listener rfl).1
  | listen _ minted _ _ _ ran =>
    exact live.numbered_listen kept.ready.entries numbered minted (StackEffect.tcp_view_listen p.tcp ▸ ran)
  | connect _ minted _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    exact live.numbered_connect kept.ready.entries numbered minted reached.lower.deviceMtu ran
  | setTcpOptions _ _ _ _ _ ran =>
    exact live.numbered_set_options numbered (StackEffect.tcp_view_set_options p.tcp ▸ ran)
  | closeTcp _ _ _ _ ran =>
    rw [StackEffect.tcp_view_close] at ran
    exact live.numbered_kept numbered (public_tcp_close_ran rows ran) (tcp_close_kept entries ran).kept
      (frame.close ran start)
  | abortTcp _ _ _ _ ran =>
    rw [StackEffect.tcp_view_abort] at ran
    exact live.numbered_kept numbered (public_tcp_abort_ran rows ran) (tcp_abort_kept entries ran).kept
      (frame.abort ran start)
  | takeTcpIcmpError handle _ _ _ ran =>
    rw [StackEffect.tcp_view_take_icmp_error] at ran
    have opened := frame.take_icmp_error ran start
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_icmp_error_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact numbered
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_icmp_error_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact live.numbered_kept numbered (.of_host (by rw [wrote.frame]) (by rw [wrote.frame]))
        (written_kept at_ wrote rfl rfl rfl).kept opened
  | takeAbandoned handle _ _ _ ran =>
    rw [StackEffect.tcp_view_take_abandoned] at ran
    have opened := frame.take_abandoned ran start
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_abandoned_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact numbered
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_abandoned_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact live.numbered_kept numbered (.of_host (by rw [wrote.frame]) (by rw [wrote.frame]))
        (written_kept at_ wrote rfl rfl rfl).kept opened
  | tcpSendSlice _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_slice] at ran
    exact live.numbered_kept numbered (public_tcp_send_slice_ran p.storage.tcpBuffers (fun _ _ place =>
      ⟨(open_resolution_rows_ringWf reached.tcp.1 place).1, reached.tcp.1.owned_of_send place⟩) ran)
      (tcp_send_slice_kept entries ran).kept (frame.send_slice ran start)
  | tcpSendRoom _ _ _ _ _ ran length =>
    rw [StackEffect.tcp_view_send_room] at ran
    exact live.numbered_kept numbered (reached.tcp_send_room_calls ran length).ran
      (tcp_send_room_answer_kept ran _).kept
      (frame.send_room ran _ start)
  | tcpSendWritten _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_written] at ran
    exact live.numbered_kept numbered (public_tcp_send_written_calls entries p.storage.tcpBuffers
      (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).1) ran).choose_spec.2.ran
        (tcp_send_written_kept entries ran).kept (frame.send_written ran start)
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_recv_slice] at ran
    exact live.numbered_kept numbered (public_tcp_recv_slice_ran (fun _ _ place =>
      (open_resolution_rows_ringWf reached.tcp.1 place).2) ran) (tcp_recv_slice_kept entries ran).kept
      (frame.recv_slice ran start)
  | tcpConsume _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_consume] at ran
    exact (public_tcp_consume_calls ran).elim fun _ made =>
      live.numbered_kept numbered made.2.ran (tcp_consume_kept entries ran).kept (frame.consume ran start)
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_peek_slice] at ran
    have same := (StackEffect.tcpSockets_peek_slice_effect.mp ran).frame
    exact live.numbered_kept numbered (.of_host (congrArg (·.host) same) (congrArg (·.now) same))
      (tcp_peek_slice_kept entries ran).kept (frame.peek_slice ran start)
  | addUdp _ _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact numbered
  | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]; exact numbered
  | bindUdp _ _ _ _ _ ran => rw [public_bind_tcp ran]; exact numbered
  | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact numbered
  | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact numbered
  | _ => exact numbered

/-- Every public call keeps the table. -/
theorem PublicReached.tcpTableKept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) :
    PublicTcpTableKept p after.sockets.tcp :=
  ⟨reached.numbered_kept kept call, reached.ready_kept kept call,
    (call.socket_step kept.tagged).keeps_settings_fit p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory kept.fit,
    (tcpNamedTagged_frame p.storage.tcpEntries).step (tcpNamedTagged_set p.storage.tcpEntries) p.storage.tcpLayer
      p.storage.tcpMemory (call.socket_step kept.tagged) kept.tagged⟩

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
