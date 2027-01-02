import StackProofs.Top.Accept.NoSockets
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpRowGiven

/-! # A call without a poll leaves TCP nothing more to reply to, when the program has no socket

A handle that no socket has is refused, and a table that can't have one more leaves its host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {m : PublicModel p} {g : Program}
  {r : Records}

private theorem add_refused {ss after : p.Sockets} {buffers} {e : sockets.Full} (live : TcpTableLive p m ss.tcp)
    (numbered : TcpRowsNumbered p.tcp ss.tcp) (ran : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Err e, after)) :
    after.tcp.host.owed_len = ss.tcp.host.owed_len := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have sized := numbered.seated.sized
  obtain ⟨larger, looked⟩ := StackEffect.add_tcp_refused laws memory p.storage.tcpEntries sized ran
  obtain ⟨_, grown, given, -⟩ := looked.took laws memory sized
  rw [given.only_rows (live.grown grown) (numbered.grown laws p.storage.tcpEntries grown), grown.fields]

theorem StandsWith.owed_kept (stands : StandsWith o s n before m g r) (given : PlacesGiven g) (none_ : g.tcpRows = [])
    (call : PublicCall p before after) (one : call.onListener = false) {step : Step} (said : step.call = shownBy call)
    (leaves : LeavesIp g step) (new : step.call.newTcp = none) :
    after.sockets.tcp.host.owed_len = before.sockets.tcp.host.owed_len := by
  have entries := p.storage.tcpEntries
  have same {h : sockets.TcpHandle} {ts : p.TcpTable} (minted : h.tag ≠ 0#u64) (kept : TcpCallKept p.tcp h before.sockets.tcp ts) :
      ts.host.owed_len = before.sockets.tcp.host.owed_len :=
    congrArg (·.host.owed_len) (kept.refused (stands.table.ready.entries.refuses (stands.tcp_none given none_) minted))
  have stale {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64) {slot} :
      sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h ≠ ok (.Ok slot) := fun row => by
    cases Library.ok_inj (row.symm.trans (stands.table.ready.entries.refuses (stands.tcp_none given none_) minted))
  unfold LeavesIp at leaves
  rw [said] at leaves new
  cases call with
  | poll | pollEgress | pollIngressSingle | setIpAddrs | setRoutes | applyRoutes | setAnyIp | joinGroup4 | leaveGroup4 | joinGroup6
  | leaveGroup6 | setReassemblyTimeout | setReceiveLimit | setHardwareAddr | learnNeighbour4 => cases leaves
  | openListener | accept | closeListener | abortListener | setListenerOptions => cases one
  | addTcp _ answer _ ran =>
    cases answer with
    | Ok => cases new
    | Err => exact add_refused stands.reached.tcpLive stands.table.toTcpRowsNumbered ran
  | removeTcp _ minted _ _ ran =>
    obtain ⟨-, -, rfl⟩ | ⟨_, _, row, -⟩ := StackEffect.socketSet_remove_tcp_iff.mp ran
    · rfl
    · exact (stale minted row).elim
  | releaseTcp _ minted _ _ ran =>
    obtain ⟨-, -, rfl⟩ | ⟨_, _, row, -⟩ := StackEffect.socketSet_release_tcp_iff.mp ran
    · rfl
    · exact (stale minted row).elim
  | listen _ minted _ _ _ ran => exact same minted (tcp_listen_kept entries (StackEffect.tcp_view_listen p.tcp ▸ ran))
  | connect _ minted _ _ _ _ _ ran => exact same minted (tcp_connect_kept entries (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | setTcpOptions _ minted _ _ _ ran => exact same minted (tcp_set_options_kept entries (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  | closeTcp _ minted _ _ ran => exact same minted (tcp_close_kept entries (StackEffect.tcp_view_close p.tcp ▸ ran))
  | abortTcp _ minted _ _ ran => exact same minted (tcp_abort_kept entries (StackEffect.tcp_view_abort p.tcp ▸ ran))
  | takeTcpIcmpError _ minted _ _ ran =>
    exact same minted (tcp_take_icmp_error_kept (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran))
  | takeAbandoned _ minted _ _ ran => exact same minted (tcp_take_abandoned_kept (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran))
  | tcpSendSlice _ minted _ _ _ ran => exact same minted (tcp_send_slice_kept entries (StackEffect.tcp_view_send_slice p.tcp ▸ ran))
  | tcpSendRoom _ minted _ _ _ ran _ =>
    exact same minted (tcp_send_room_answer_kept (StackEffect.tcp_view_send_room p.tcp ▸ ran) _)
  | tcpSendWritten _ minted _ _ _ ran =>
    exact same minted (tcp_send_written_kept entries (StackEffect.tcp_view_send_written p.tcp ▸ ran))
  | tcpRecvSlice _ minted _ _ _ _ ran => exact same minted (tcp_recv_slice_kept entries (StackEffect.tcp_view_recv_slice p.tcp ▸ ran))
  | tcpConsume _ minted _ _ _ ran => exact same minted (tcp_consume_kept entries (StackEffect.tcp_view_consume p.tcp ▸ ran))
  | tcpPeekSlice _ minted _ _ _ _ ran => exact same minted (tcp_peek_slice_kept entries (StackEffect.tcp_view_peek_slice p.tcp ▸ ran))
  | addUdp _ _ _ ran => rw [StackEffect.add_udp_tcp ran]
  | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]
  | bindUdp _ _ _ _ _ ran => rw [public_bind_tcp ran]
  | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]
  | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]
  | _ => rfl

end StackAccept
