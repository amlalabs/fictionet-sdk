import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpHostRanShut
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # Every public call keeps the names of TCP's log

A connection on TCP's log goes only onward (`TcpTop.NameKept`), whatever the program calls: its row stays with it, or
it is over. `TcpTablePolled.name_kept` says it of a poll, from any table in it on; `PublicReached.name_kept` of any
public call.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {nm : TcpName}

local notation "Rows" => p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem TcpTablePolled.name_kept {table : p.TcpTable} {set : p.Sockets} {reads : U64}
    (moved : TcpTablePolled p.tcp p.udp reads table set) (numbered : nm.generation ≠ 0#u64)
    (counted : ∃ n, (Rows).count table.host.rows = ok n) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host set.tcp.host nm := by
  have frame : TcpRowsFrame p.tcp fun now : p.TcpTable => (∃ n, (Rows).count now.host.rows = ok n) ∧
      TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host now.host nm :=
    { phase := fun held _ ⟨counted, kept⟩ => ⟨held.count ▸ counted, kept.trans (.of_holders held.holders)⟩
      settled := fun ⟨_, settle, _⟩ ⟨counted, kept⟩ =>
        ⟨(TcpTop.settle_others p.storage.tcpLayer settle).count ▸ counted,
          kept.trans (.of_settle p.storage.tcpLayer numbered counted settle)⟩ }
  exact (frame.polled p.storage.tcpLayer p.storage.tcpEntries moved ⟨counted, .refl _⟩).2

theorem PublicReached.name_kept (reached : PublicReached p before m) (call : PublicCall p before after)
    (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project m.tcpLog))) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host after.sockets.tcp.host nm := by
  have rows := p.storage.tcpLayer.rows
  have entries := p.storage.tcpEntries
  have moved {reads : U64} (moved : TcpTablePolled p.tcp p.udp reads before.sockets.tcp after.sockets) :=
    have ⟨numbered, _, counted⟩ := TcpTop.named_number reached.tcp.1 named
    moved.name_kept numbered counted
  have made (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) before.sockets.tcp
      after.sockets.tcp) : TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
        after.sockets.tcp.host nm :=
    ran.1.elim fun _ calls => calls.nameKept reached.tcp.1 named
  have read {kept : Usize → sockets.TcpEntry → sockets.TcpEntry → Prop}
      (took : after.sockets.tcp = before.sockets.tcp ∨ ∃ slot entry next, TcpEntryWritten p.tcp before.sockets.tcp
        after.sockets.tcp slot entry next ∧ kept slot entry next) :
      TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host after.sockets.tcp.host nm := by
    obtain same | ⟨_, _, _, wrote, _⟩ := took
    · rw [same]; exact .refl _
    · rw [wrote.frame]; exact .refl _
  cases up : StackAccept.setsTcpClock (StackAccept.shownBy call) with
  | true => exact moved (reached.tcp_polled call up).choose_spec
  | false =>
    cases call with
    | poll | pollIngressSingle | pollEgress => cases up
    | applyRoutes _ _ waits ran => exact moved (sync_sockets_polled (StackEffect.apply_routes_ran waits ran).2)
    | setAnyIp _ _ _ ran => exact moved (sync_sockets_polled (StackEffect.set_any_ip_ran ran).2.2)
    | setIpAddrs _ answer _ _ ran =>
      obtain rfl : answer = false := up
      obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
      · exact .refl _
      · cases no
    | learnNeighbour4 _ _ _ _ ran => exact moved (unblocked_polled (interface_learn_neighbour4_told ran))
    | addTcp _ _ ran => exact made (public_tcp_add_calls ran).ran
    | removeTcp _ _ _ _ ran => exact made (public_tcp_remove_ran rows ran)
    | releaseTcp _ _ _ _ ran => exact made (public_tcp_release_ran rows ran)
    | accept _ _ _ _ _ ran => exact made (public_tcp_accept_calls rows ran).choose_spec.2.1.ran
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
        ⟨(open_resolution_rows_ringWf reached.tcp.1 place).1, reached.tcp.1.owned_of_send place⟩) ran)
    | tcpSendRoom _ _ _ _ _ ran length =>
      exact made (reached.tcp_send_room_calls (StackEffect.tcp_view_send_room p.tcp ▸ ran) length).ran
    | tcpSendWritten _ _ _ _ _ ran =>
      rw [StackEffect.tcp_view_send_written] at ran
      exact made (public_tcp_send_written_calls entries p.storage.tcpBuffers
        (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).1) ran).choose_spec.2.ran
    | tcpRecvSlice _ _ _ _ _ _ ran =>
      rw [StackEffect.tcp_view_recv_slice] at ran
      exact made (public_tcp_recv_slice_ran (fun _ _ place =>
        (open_resolution_rows_ringWf reached.tcp.1 place).2) ran)
    | tcpConsume _ _ _ _ _ ran =>
      exact made (public_tcp_consume_calls (StackEffect.tcp_view_consume p.tcp ▸ ran)).choose_spec.2.ran
    | tcpPeekSlice _ _ _ _ _ _ ran =>
      rw [StackEffect.tcp_view_peek_slice] at ran
      rw [(StackEffect.tcpSockets_peek_slice_effect.mp ran).frame]; exact .refl _
    | addUdp _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact .refl _
    | bindUdp _ _ _ _ _ ran => rw [public_bind_tcp ran]; exact .refl _
    | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]; exact .refl _
    | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact .refl _
    | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact .refl _
    | _ => exact .refl _

end StackGlue.Poll
