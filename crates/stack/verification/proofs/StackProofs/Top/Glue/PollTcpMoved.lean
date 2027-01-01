import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpGrewRan

/-! # How a call that is no poll moves the TCP table

It makes calls of the application, or it tells TCP of an address or a neighbor. That moves the table as a poll does, and
the table reads no time in it, so it may be said at any (`PublicReached.tcp_moved`). A call on a listener is a run of
such calls (`ListenerSteps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- The way of the TCP table in a call that is no poll. -/
def TcpMoved (m : PublicModel p) (before after : p.Sockets) : Prop :=
  (∀ reads, ∃ now micros, TcpTablePolled p.tcp p.udp reads (clockedSockets before now micros).tcp after) ∨
    ∃ calls, TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) before.tcp calls after.tcp

theorem PublicReached.tcp_moved (reached : PublicReached p before m) (call : PublicCall p before after)
    (quiet : call.isPoll = false) (one : call.onListener = false) : TcpMoved m before.sockets after.sockets := by
  have rows := p.storage.tcpLayer.rows
  have entries := p.storage.tcpEntries
  have made {after : p.Sockets} (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True)
      before.sockets.tcp after.tcp) : TcpMoved m before.sockets after :=
    .inr (ran.1.imp fun _ calls => TcpTableRanCalls.grew ⟨calls, ran.2⟩)
  have still {after : p.Sockets} (same : after.tcp.host = before.sockets.tcp.host)
      (now : after.tcp.now = before.sockets.tcp.now := by rfl) : TcpMoved m before.sockets after :=
    made ⟨⟨[], same ▸ .nil _⟩, .inl (congrArg _ same), now⟩
  have read {after : p.Sockets} {kept : Usize → sockets.TcpEntry → sockets.TcpEntry → Prop}
      (took : after.tcp = before.sockets.tcp ∨ ∃ slot entry next, TcpEntryWritten p.tcp before.sockets.tcp after.tcp
        slot entry next ∧ kept slot entry next) : TcpMoved m before.sockets after :=
    still (took.elim (· ▸ rfl) fun ⟨_, _, _, wrote, _⟩ => by rw [wrote.frame]) (took.elim (· ▸ rfl) fun ⟨_, _, _, wrote, _⟩ => by
      rw [wrote.frame])
  cases call with
  | poll | pollIngressSingle | pollEgress => cases quiet
  | openListener | accept | closeListener | abortListener | setListenerOptions => cases one
  | setAnyIp _ _ _ ran => exact .inl fun reads => ⟨_, _, sync_sockets_polled reads (StackEffect.set_any_ip_ran ran).2.2⟩
  | applyRoutes _ _ waits ran =>
    exact .inl fun reads => ⟨_, _, sync_sockets_polled reads (StackEffect.apply_routes_ran waits ran).2⟩
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, gives, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact still rfl
    · obtain ⟨_, there⟩ := reached.given gives
      exact .inl fun reads => ⟨_, _, there.tell_ip_addrs_polled reads tells⟩
  | learnNeighbour4 _ _ _ _ ran =>
    exact .inl fun reads => ⟨_, _, unblocked_polled reads (interface_learn_neighbour4_told ran)⟩
  | addTcp _ _ _ ran =>
    obtain ⟨_, _, _, _, grown, -, -, -, ran⟩ := public_tcp_add_calls p.storage.tcpMemory entries ran
    exact .inr ⟨_, _, _, grown, ran⟩
  | removeTcp _ _ _ _ ran => exact made (public_tcp_remove_ran rows p.storage.tcpMemory ran)
  | releaseTcp _ _ _ _ ran => exact made (public_tcp_release_ran rows p.storage.tcpMemory ran)
  | listen _ _ _ _ _ ran =>
    exact made (public_tcp_listen_ran rows (fun _ _ => trivial) (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect _ _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    exact made (public_tcp_connect_calls rows reached.lower.deviceMtu (fun _ _ => trivial) ran).choose_spec.2.ran
  | setTcpOptions _ _ _ _ _ ran =>
    exact made (public_tcp_set_options_ran (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  | closeTcp _ _ _ _ ran => exact made (public_tcp_close_ran rows (StackEffect.tcp_view_close p.tcp ▸ ran))
  | abortTcp _ _ _ _ ran => exact made (public_tcp_abort_ran rows (StackEffect.tcp_view_abort p.tcp ▸ ran))
  | takeTcpIcmpError _ _ _ _ ran =>
    exact read (TcpIcmpErrorRead.of_run entries (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran)).same_or_written
  | takeAbandoned _ _ _ _ ran =>
    exact read (TcpAbandonedRead.of_run entries (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran)).same_or_written
  | tcpSendSlice _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_slice] at ran
    exact made (public_tcp_send_slice_ran p.storage.tcpBuffers (fun _ _ place =>
      ⟨fun owned => (TcpTop.row_wf_of_rel reached.tcp.1 place owned).1, reached.tcp.1.owned_of_send place⟩) ran)
  | tcpSendRoom _ _ _ _ _ ran length =>
    exact made (reached.tcp_send_room_calls (StackEffect.tcp_view_send_room p.tcp ▸ ran) length).ran
  | tcpSendWritten _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_written] at ran
    exact made (public_tcp_send_written_calls entries p.storage.tcpBuffers
      (fun _ _ place owned => (TcpTop.row_wf_of_rel reached.tcp.1 place owned).1) ran).choose_spec.2.ran
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_recv_slice] at ran
    exact made (public_tcp_recv_slice_ran (fun _ _ place owned =>
      (TcpTop.row_wf_of_rel reached.tcp.1 place owned).2.1) ran)
  | tcpConsume _ _ _ _ _ ran =>
    exact made (public_tcp_consume_calls (StackEffect.tcp_view_consume p.tcp ▸ ran)).choose_spec.2.ran
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_peek_slice] at ran
    have frame := (StackEffect.tcpSockets_peek_slice_effect.mp ran).frame
    exact still (by rw [frame]) (by rw [frame])
  | addUdp _ _ _ ran => exact still (by rw [StackEffect.add_udp_tcp ran]) (by rw [StackEffect.add_udp_tcp ran])
  | bindUdp _ _ _ _ _ ran => exact still (by rw [public_bind_tcp ran]) (by rw [public_bind_tcp ran])
  | removeUdp _ _ _ _ ran => exact still (by rw [remove_udp_tcp ran]) (by rw [remove_udp_tcp ran])
  | permitBootstrap _ _ _ _ ran => exact still (by rw [permit_ipv4_bootstrap_tcp ran]) (by rw [permit_ipv4_bootstrap_tcp ran])
  | endBootstrap _ _ _ _ ran => exact still (by rw [end_ipv4_bootstrap_tcp ran]) (by rw [end_ipv4_bootstrap_tcp ran])
  | _ => exact still rfl

#print axioms PublicReached.tcp_moved

end StackGlue.Poll
