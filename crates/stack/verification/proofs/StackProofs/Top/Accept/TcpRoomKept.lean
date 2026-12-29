import StackProofs.Effect.SocketViewCalls
import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.AddUdp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Effect.Sockets.Unblocked

/-! # A room given on a TCP socket stands over a public call, or is over

`TcpRoomStands.kept_or_over`: a public call that gives the socket no new room leaves the room it has as it is, or
ends it (`TcpRoomOver`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {loan : TcpRoomLoan}

/-- LISTEN leaves the row of a room: it refuses the socket that has it. -/
private theorem listen_frame {table next : p.TcpTable} {handle : sockets.TcpHandle} {endpoint} {answer}
    (stands : TcpRoomStands p.tcp p.storage.tcpLayer loan table)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp table handle endpoint = ok (answer, next)) :
    TcpSlotFrame p.tcp loan.slot table next := by
  by_cases own : handle = loan.handle
  · subst own; exact (stands.listen_refused ran).2
  · exact tcpSockets_listen_other p.storage.tcpLayer p.storage.tcpEntries (stands.other own) ran

/-- A new socket leaves the row of a room, which is held. -/
private theorem add_frame {sockets_ next : p.Sockets} {answer}
    (stands : TcpRoomStands p.tcp p.storage.tcpLayer loan sockets_.tcp)
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp sockets_ = ok (answer, next))
    (fresh : ∀ named, answer = .Ok named → named.row ≠ loan.handle.row) :
    TcpSlotFrame p.tcp loan.slot sockets_.tcp next.tcp := by
  unfold sockets.SocketSet.add_tcp at ran
  obtain ⟨⟨_, _⟩, added, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨_, selected, _⟩ := stands.entry
  exact (tcpSockets_add_keeps_or_names p.storage.tcpEntries selected.slot_eq added).resolve_right
    fun ⟨named, is, row, _⟩ => fresh named is row

private theorem listen_fresh_frame {sockets_ next : p.Sockets} {endpoint options answer}
    (stands : TcpRoomStands p.tcp p.storage.tcpLayer loan sockets_.tcp)
    (ran : ListenFreshRun p.tcp p.udp sockets_ endpoint options answer next)
    (fresh : ∀ named next, sockets.SocketSet.add_tcp p.tcp p.udp sockets_ = ok (.Ok named, next) →
      named.row ≠ loan.handle.row) :
    TcpSlotFrame p.tcp loan.slot sockets_.tcp next.tcp := by
  cases ran with
  | noName => exact .refl _ _
  | full _ add => exact add_frame stands add nofun
  | listening _ add set listen =>
    have frame := (add_frame stands add fun _ is => by cases is; exact fresh _ _ add).trans
      (tcpSockets_set_options_frame p.storage.tcpLayer p.storage.tcpEntries loan.slot set)
    exact frame.trans (listen_frame (stands.of_frame frame) listen)

/-- `sync_sockets` leaves what the room's socket holds. -/
private theorem sync_sockets_frame (slot : Usize) {s : p.Iface} {set synced : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s set = ok synced) : TcpSlotFrame p.tcp slot set.tcp synced.tcp := by
  obtain ⟨needs, _, synced⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false => cases Library.ok_inj synced; exact .refl _ _
  | true => exact sync_sockets_slow_frame p.storage.tcpLayer slot synced

/-- A call that gives the socket of the room no new one keeps it or ends it. `fresh`: a new socket is given no row
that is held. -/
theorem TcpRoomStands.kept_or_over (stands : TcpRoomStands p.tcp p.storage.tcpLayer loan before.sockets.tcp)
    (call : PublicCall p before after) (none_ : ∀ written, shownBy call ≠ .tcpRoom loan.handle (.Ok written))
    (fresh : ∀ named next, sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok named, next) →
      named.row ≠ loan.handle.row) :
    TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  have keep {dialed : Bool} (frame : TcpSlotFrame p.tcp loan.slot before.sockets.tcp after.sockets.tcp dialed) :
      TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp :=
    .inl (stands.of_frame frame)
  have still (same : after.sockets.tcp = before.sockets.tcp) :
      TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp :=
    .inl (same ▸ stands)
  cases call with
  | poll _ _ _ ran => exact .inr (stands.over_by_poll entries ran)
  | pollEgress _ _ _ ran => exact .inr (stands.over_by_poll_egress entries ran)
  | pollIngressSingle _ _ _ ran => exact .inr (stands.over_by_poll_ingress_single entries ran)
  | applyRoutes _ _ waits ran => exact keep (sync_sockets_frame loan.slot (StackEffect.apply_routes_ran waits ran).2)
  | setAnyIp _ _ _ ran => exact keep (sync_sockets_frame loan.slot (StackEffect.set_any_ip_ran ran).2.2)
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact .inl stands
    · exact keep (tell_ip_addrs_frame laws entries loan.slot tells)
  | learnNeighbour4 _ _ _ _ ran =>
    exact keep (socketSet_unblocked_frame laws loan.slot (interface_learn_neighbour4_told ran))
  | addTcp answer next ran => exact keep (add_frame stands ran fun named is => fresh named next (is ▸ ran))
  | removeTcp _ _ _ _ ran =>
    exact (socketSet_remove_tcp_keeps_or_ends laws entries stands ran).imp stands.of_frame (·.2.2)
  | releaseTcp _ _ _ _ ran =>
    exact (socketSet_release_tcp_keeps_or_ends laws entries stands ran).imp stands.of_frame (·.2.2)
  | accept _ _ _ _ _ ran =>
    cases accept_run ran with
    | unarmed _ run | handover _ _ _ _ _ run => exact keep (listen_fresh_frame stands run fresh)
    | port | hopLimit | stale | pending => exact .inl stands
    | relisten _ _ _ _ listen | relistenRefused _ _ _ _ listen => exact keep (listen_frame stands listen)
  | listen _ _ _ _ _ ran => exact keep (listen_frame stands (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect handle _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    by_cases own : handle = loan.handle
    · subst own; exact still (stands.connect_refused ran).2
    · exact keep (tcpSockets_connect_other laws entries (stands.other own) ran)
  | setTcpOptions _ _ _ _ _ ran =>
    exact keep (tcpSockets_set_options_frame laws entries loan.slot (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  | closeTcp handle _ _ _ ran =>
    rw [StackEffect.tcp_view_close] at ran
    by_cases own : handle = loan.handle
    · subst own
      exact .inr (tcpSockets_close_over entries (fun is => tcpSockets_close_known stands.found (is ▸ ran)) ran)
    · exact keep (tcpSockets_close_other laws entries (stands.other own) ran)
  | abortTcp handle _ answer _ ran =>
    rw [StackEffect.tcp_view_abort] at ran
    by_cases own : handle = loan.handle
    · subst own
      cases answer with
      | Ok _ => exact .inr (tcpSockets_abort_over entries ran)
      | Err _ => exact (tcpSockets_abort_refused stands.found ran).elim
    · exact keep (tcpSockets_abort_other laws entries (stands.other own) ran)
  | takeTcpIcmpError _ _ _ _ ran =>
    exact keep (TcpIcmpErrorRead.of_run entries (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran)).frame
  | takeAbandoned _ _ _ _ ran =>
    exact keep (TcpAbandonedRead.of_run entries (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran)).frame
  | tcpSendSlice handle _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_slice] at ran
    by_cases own : handle = loan.handle
    · subst own; exact .inr (tcpSockets_send_slice_over entries stands.given ran)
    · exact keep (tcpSockets_send_slice_other laws entries (stands.other own) ran)
  | tcpSendRoom handle _ answer _ written ran _ =>
    rw [StackEffect.tcp_view_send_room] at ran
    have run := TcpSendRoomCall.of_run entries (written := written) ran
    by_cases own : handle = loan.handle
    · subst own
      cases answer with
      | Ok _ => exact (none_ _ rfl).elim
      | Err _ => exact (stands.room_not_refused run).elim
    · cases answer <;> exact keep (run.other laws (stands.other own))
  | tcpSendWritten handle _ _ _ _ ran =>
    rw [StackEffect.tcp_view_send_written] at ran
    have run := TcpSendWrittenCall.of_run entries ran
    by_cases own : handle = loan.handle
    · subst own; exact .inr run.over
    · exact keep (run.other laws (stands.other own))
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    exact keep (tcpSockets_recv_slice_frame laws entries loan.slot (StackEffect.tcp_view_recv_slice p.tcp ▸ ran))
  | tcpConsume _ _ _ _ _ ran =>
    exact keep (tcpSockets_consume_frame laws entries loan.slot (StackEffect.tcp_view_consume p.tcp ▸ ran))
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    exact keep (tcpSockets_peek_slice_frame entries loan.slot (StackEffect.tcp_view_peek_slice p.tcp ▸ ran))
  | addUdp _ _ ran => exact still (StackEffect.add_udp_tcp ran)
  | removeUdp _ _ _ _ ran => exact still (by rw [(socketSet_remove_udp_closes ran).2])
  | bindUdp _ _ _ _ _ ran => exact still (public_bind_tcp ran)
  | permitBootstrap _ _ _ _ ran => exact still (permit_ipv4_bootstrap_tcp ran)
  | endBootstrap _ _ _ _ ran => exact still (end_ipv4_bootstrap_tcp ran)
  | _ => exact .inl stands

#print axioms TcpRoomStands.kept_or_over

end StackAccept
