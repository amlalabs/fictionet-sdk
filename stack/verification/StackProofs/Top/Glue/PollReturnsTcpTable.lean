import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicReachedSettings
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendLive
import StackProofs.Top.Glue.PollNetTraceCall
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollReturnsTcpTableAccept

/-! # What every public call keeps of the TCP table, beside `PublicReached`

`add_tcp` and `options` return only on a table that counts its named sockets and whose stored times
fit a `Duration`. A new socket set has both, and each of the 72 calls keeps them. The count goes
with what `TcpTableReady` says beside it, which the poll's proof already carries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

structure PublicTcpTableKept (p : PublicProfile) (table : p.TcpTable) : Prop where
  ready : TcpTableReady p.tcp table
  fit : TcpTableSettingsFit p.tcp table

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- Every public call is a step of the socket set. -/
private theorem PublicCall.socket_step (call : PublicCall p before after) :
    SocketSetStep p.tcp p.udp before.sockets after.sockets := by
  cases call with
  | poll _ _ _ ran => exact .poll ran
  | pollIngressSingle _ _ _ ran => exact .poll_ingress_single ran
  | pollEgress _ _ _ ran => exact .poll_egress ran
  | syncSockets _ ran => exact .sync_sockets ran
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
  | addUdp _ _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact .untouched (by rw [← (Library.ok_pair_inj ran).2])
  | removeUdp _ _ _ _ ran =>
    unfold sockets.SocketSet.remove_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact .untouched (by rw [← (Library.ok_pair_inj ran).2])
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
  | pollIngressSingle _ _ _ ran => exact reached.poll_ingress_single_ready ready ran
  | pollEgress _ _ _ ran => exact reached.poll_egress_ready ready ran
  | syncSockets _ ran => exact reached.sync_sockets_ready ready ran
  | learnNeighbour4 _ _ _ _ ran => exact reached.unblocked_ready ready (stack_learn_neighbour4_told ran).2
  | addTcp _ _ ran => exact ready.add_tcp entries ran
  | removeTcp _ minted _ _ ran => exact ready.remove_tcp entries rows minted ran
  | releaseTcp _ minted _ _ ran => exact ready.release_tcp entries rows minted ran
  | accept _ minted _ _ _ ran => exact ready.accept entries rows minted ran
  | listen _ minted _ _ _ ran => exact ready.call minted (tcp_listen_kept entries ran)
  | connect _ minted _ _ _ _ _ ran => exact ready.call minted (tcp_connect_kept entries ran)
  | setTcpOptions _ minted _ _ _ ran => exact ready.call minted (tcp_set_options_kept entries ran)
  | closeTcp _ minted _ _ ran => exact ready.call minted (tcp_close_kept entries ran)
  | abortTcp _ minted _ _ ran => exact ready.call minted (tcp_abort_kept entries ran)
  | takeTcpIcmpError handle minted _ _ ran =>
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_icmp_error_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact ready
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_icmp_error_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact ready.call minted (written_kept at_ wrote rfl rfl rfl)
  | takeAbandoned handle minted _ _ ran =>
    obtain refused | ⟨slot, entry, at_⟩ := tcpEntryAt_or_refused entries before.sockets.tcp handle
    · rw [tcpSockets_take_abandoned_refused refused] at ran
      rw [← (Library.ok_pair_inj ran).2]; exact ready
    · obtain ⟨_, ran', wrote⟩ := tcpSockets_take_abandoned_at entries at_
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
      exact ready.call minted (written_kept at_ wrote rfl rfl rfl)
  | tcpSendSlice _ minted _ _ _ ran => exact ready.call minted (tcp_send_slice_kept entries ran)
  | tcpSendRoom _ minted answer _ _ ran _ =>
    cases answer with
    | Ok _ => exact ready.call minted (tcp_send_room_kept entries ran _)
    | Err _ => exact ready.call minted (no_room_kept ran _)
  | tcpSendWritten _ minted _ _ _ ran => exact ready.call minted (tcp_send_written_kept entries ran)
  | tcpRecvSlice _ minted _ _ _ _ ran => exact ready.call minted (tcp_recv_slice_kept ran)
  | tcpConsume _ minted _ _ _ ran => exact ready.call minted (tcp_consume_kept ran)
  | addUdp _ _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]; exact ready
  | removeUdp _ _ _ _ ran =>
    unfold sockets.SocketSet.remove_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]; exact ready
  | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact ready
  | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact ready
  | pollMaintenance _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := public_maintenance_iff.1 ran
    exact ⟨⟨ready.entries.read⟩, ready.resting⟩
  | _ => exact ready

/-- Every public call keeps the table. -/
theorem PublicReached.tcpTableKept (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) :
    PublicTcpTableKept p after.sockets.tcp :=
  ⟨reached.ready_kept kept.ready call, call.socket_step.keeps_settings_fit p.storage.tcpEntries kept.fit⟩

/-- A new socket set has it. -/
theorem PublicNetStart.tcpTableKept {state : p.State} (start : PublicNetStart p state) (reached : PublicReached p state m) :
    PublicTcpTableKept p state.sockets.tcp := by
  refine ⟨?_, socketSet_new_tcp_settings_fit p.storage.tcpEntries start.socketsNew⟩
  exact tcpTableReady_of_new p.storage.tcpLayer.rows p.storage.tcpEntries (deviceMtu := start.tcpHost.device_mtu)
    start.tcpNew start.installed rfl start.socketsNew reached.tcp_host_sound

#print axioms PublicReached.tcpTableKept
#print axioms PublicNetStart.tcpTableKept

end StackGlue.Poll
