import StackProofs.Effect.SocketViewCalls
import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.AddUdp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollReturnsTcpTableListener
import StackProofs.Top.Glue.PollTcpNoRoom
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
  · exact tcpSockets_listen_other p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries (stands.other own) ran

/-- A step of a call on a listener keeps the room, or its entry has no room after it, nor after any later step. -/
private theorem listener_step {m : PublicModel p} {ss next : p.Sockets} (minted : loan.handle.tag ≠ 0#u64)
    (table : TcpTableStands p m ss.tcp) (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss next)
    (was : TcpRoomStands p.tcp p.storage.tcpLayer loan ss.tcp ∨ TcpNoRoom p.tcp (UScalar.cast .Usize loan.handle.row) ss.tcp) :
    TcpRoomStands p.tcp p.storage.tcpLayer loan next.tcp ∨
      TcpNoRoom p.tcp (UScalar.cast .Usize loan.handle.row) next.tcp := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  have memory := p.storage.tcpMemory
  have sized := table.numbered.seated.sized
  rcases was with stands | gone
  · cases step with
    | next _ ran => exact .inl (stands.of_frame (tcpSockets_set_next_frame entries loan.slot ran))
    | add ran =>
      exact .inl (stands.of_frame (socketSet_add_tcp_frame laws memory entries sized
        (table.ready.entries.in_use minted stands.found) ran))
    | setOptions _ ran => exact .inl (stands.of_frame (tcpSockets_set_options_frame laws entries loan.slot ran))
    | listen _ ran => exact .inl (stands.of_frame (listen_frame stands ran))
    | release _ ran =>
      exact (socketSet_release_tcp_keeps_or_ends laws memory entries stands ran).imp stands.of_frame (·.2.2)
    | remove _ ran =>
      exact (socketSet_remove_tcp_keeps_or_ends laws memory entries stands ran).imp stands.of_frame (·.2.2)
  · exact .inr (gone.listener_step entries laws memory sized step)

/-- `sync_sockets` leaves what the room's socket holds. -/
private theorem sync_sockets_frame (slot : Usize) {s : p.Iface} {set synced : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s set = ok synced) : TcpSlotFrame p.tcp slot set.tcp synced.tcp := by
  obtain ⟨needs, _, synced⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false => cases Library.ok_inj synced; exact .refl _ _
  | true => exact sync_sockets_slow_frame p.storage.tcpLayer slot synced

/-- A call that gives the socket of the room no new one keeps it or ends it. A new socket is given no row
in use. -/
theorem TcpRoomStands.kept_or_over {m : PublicModel p}
    (stands : TcpRoomStands p.tcp p.storage.tcpLayer loan before.sockets.tcp) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : loan.handle.tag ≠ 0#u64)
    (call : PublicCall p before after) (none_ : ∀ written, shownBy call ≠ .tcpRoom loan.handle (.Ok written)) :
    TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  have memory := p.storage.tcpMemory
  have keep {dialed : Bool} (frame : TcpSlotFrame p.tcp loan.slot before.sockets.tcp after.sockets.tcp dialed) :
      TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp :=
    .inl (stands.of_frame frame)
  have still (same : after.sockets.tcp = before.sockets.tcp) :
      TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp ∨ TcpRoomOver p.tcp loan after.sockets.tcp :=
    .inl (same ▸ stands)
  have listener on := (TcpTableStands.listener ⟨reached.tcpLive, table.toTcpRowsNumbered, table.ready⟩
    (listener_step minted) (call.listener_steps on (tcpNamedTagged_names entries laws memory) table.tagged fun _ => id).1
    (.inl stands)).2.imp_right TcpNoRoom.over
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
  | addTcp _ _ _ ran =>
    exact keep (socketSet_add_tcp_frame laws memory entries table.seated.sized
      (table.ready.entries.in_use minted stands.found) ran)
  | removeTcp _ _ _ _ ran =>
    exact (socketSet_remove_tcp_keeps_or_ends laws memory entries stands ran).imp stands.of_frame (·.2.2.over)
  | releaseTcp _ _ _ _ ran =>
    exact (socketSet_release_tcp_keeps_or_ends laws memory entries stands ran).imp stands.of_frame (·.2.2.over)
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
  | listen _ _ _ _ _ ran => exact keep (listen_frame stands (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect handle _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    by_cases own : handle = loan.handle
    · subst own; exact still (stands.connect_refused ran).2
    · exact keep (tcpSockets_connect_other laws p.storage.tcpMemory entries (stands.other own) ran)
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
  | addUdp _ _ _ ran => exact still (StackEffect.add_udp_tcp ran)
  | removeUdp _ _ _ _ ran => exact still (by rw [(socketSet_remove_udp_closes ran).2])
  | bindUdp _ _ _ _ _ ran => exact still (public_bind_tcp ran)
  | permitBootstrap _ _ _ _ ran => exact still (permit_ipv4_bootstrap_tcp ran)
  | endBootstrap _ _ _ _ ran => exact still (end_ipv4_bootstrap_tcp ran)
  | _ => exact .inl stands

#print axioms TcpRoomStands.kept_or_over

end StackAccept
