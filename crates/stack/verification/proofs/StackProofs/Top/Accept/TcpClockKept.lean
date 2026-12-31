import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicUdpBindTable

/-! # No call but a poll and a list of addresses moves TCP's clock or takes a mark back

`sockets.tcp.now` is the time the TCP table gives the TCP layer in every socket call
(`crates/stack/src/sockets/tcp.rs`). The three polls and a list of addresses that is
taken write it (`TcpClock.lean`). Here: every other public call
gives back a state whose TCP table keeps the one it had (`TableKept`), its clock with it.

The calls that give back the sockets, or the TCP table, are read from `SocketSetKept` and
`TcpTableKept`, and a call on a listener is a run of such calls. Every other call gives back the interface, the stack, the UDP table or nothing: the
state after holds the TCP table of the state before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept StackEffect.Kept

set_option autoImplicit false

namespace StackAcceptJoin

/-- So does each step of a call on a listener. -/
private theorem listener_kept {p : PublicProfile} {known : sockets.TcpHandle → Prop} {ss after : p.Sockets}
    (steps : ListenerSteps p.tcp p.udp known ss after) : TableKept p.tcp ss.tcp after.tcp := by
  induction steps with
  | refl => exact .refl _
  | tail _ step kept =>
    cases step with
    | next _ ran => rw [set_next_only ran]; exact kept
    | add ran => exact (add_tcp_leaves kept).of_run ran
    | setOptions _ ran => exact (set_options_leaves kept).of_run ran
    | listen _ ran => exact (listen_leaves kept).of_run ran
    | release _ ran => exact (release_tcp_leaves kept).of_run ran
    | remove _ ran => exact (remove_tcp_leaves kept).of_run ran

/-- What a public call that does not set TCP's clock keeps of the TCP table. -/
theorem tcpTable_kept {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (other : setsTcpClock (shownBy call) = false) : TableKept p.tcp before.sockets.tcp after.sockets.tcp := by
  have listener on := listener_kept (call.listener_steps on .any trivial fun _ _ => trivial).1
  cases call with
  | poll | pollIngressSingle | pollEgress => cases other
  | applyRoutes _ _ waits ran => exact (sync_sockets_leaves (.refl _)).of_run (StackEffect.apply_routes_ran waits ran).2
  | setAnyIp _ _ _ ran => exact (sync_sockets_leaves (.refl _)).of_run (StackEffect.set_any_ip_ran ran).2.2
  | setIpAddrs _ answer _ _ ran =>
    obtain rfl : answer = false := other
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact .refl _
    · cases no
  | learnNeighbour4 _ _ _ _ ran =>
    let ⟨_, took, _⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    exact learn_neighbour4_leaves took
  | addTcp _ _ _ ran => exact (add_tcp_leaves (.refl _)).of_run ran
  | removeTcp _ _ _ _ ran => exact (remove_tcp_leaves (.refl _)).of_run ran
  | releaseTcp _ _ _ _ ran => exact (release_tcp_leaves (.refl _)).of_run ran
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
  | listen _ _ _ _ _ ran => exact (listen_leaves (.refl _)).of_run (StackEffect.tcp_view_listen p.tcp ▸ ran)
  | connect _ _ _ _ _ _ _ ran => exact (connect_leaves (.refl _)).of_run (StackEffect.tcp_view_connect p.tcp ▸ ran)
  | setTcpOptions _ _ _ _ _ ran =>
    exact (set_options_leaves (.refl _)).of_run (StackEffect.tcp_view_set_options p.tcp ▸ ran)
  | closeTcp _ _ _ _ ran => exact (close_leaves (.refl _)).of_run (StackEffect.tcp_view_close p.tcp ▸ ran)
  | abortTcp _ _ _ _ ran => exact (abort_leaves (.refl _)).of_run (StackEffect.tcp_view_abort p.tcp ▸ ran)
  | takeTcpIcmpError _ _ _ _ ran =>
    exact (take_icmp_error_leaves (.refl _)).of_run (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran)
  | takeAbandoned _ _ _ _ ran =>
    exact (take_abandoned_leaves (.refl _)).of_run (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran)
  | tcpSendSlice _ _ _ _ _ ran =>
    exact (send_slice_leaves (.refl _)).of_run (StackEffect.tcp_view_send_slice p.tcp ▸ ran)
  | tcpSendRoom _ _ _ _ _ ran _ =>
    exact (send_room_leaves (.refl _)).of_run (StackEffect.tcp_view_send_room p.tcp ▸ ran) _
  | tcpSendWritten _ _ _ _ _ ran =>
    exact (send_written_leaves (.refl _)).of_run (StackEffect.tcp_view_send_written p.tcp ▸ ran)
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    exact (recv_slice_leaves (.refl _)).of_run (StackEffect.tcp_view_recv_slice p.tcp ▸ ran)
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    exact (peek_slice_leaves (.refl _)).of_run (StackEffect.tcp_view_peek_slice p.tcp ▸ ran)
  | tcpConsume _ _ _ _ _ ran => exact (consume_leaves (.refl _)).of_run (StackEffect.tcp_view_consume p.tcp ▸ ran)
  | addUdp _ _ _ ran => exact (add_udp_leaves (.refl _)).of_run ran
  | bindUdp _ _ _ _ _ ran => obtain ⟨_, _, _, _, _, rfl⟩ := public_bind_of_run ran; exact .refl _
  | removeUdp _ _ _ _ ran => exact (remove_udp_leaves (.refl _)).of_run ran
  | permitBootstrap _ _ _ _ ran => exact (permit_ipv4_bootstrap_leaves (.refl _)).of_run ran
  | endBootstrap _ _ _ _ ran => exact (end_ipv4_bootstrap_leaves (.refl _)).of_run ran
  | pollAt | pollDelay | setRoutes | joinGroup4 | joinGroup6 | leaveGroup4
  | leaveGroup6 | setReceiveLimit | setReassemblyTimeout | setHardwareAddr | sourceFor | readNow | readAddressing | readIpAddrs | readRoutes | readHardwareAddr
  | readMedium | readReceiveLimit | readReassemblyTimeout | readAnyIp | hasGroup4 | hasGroup6 | udpMaxSizes
  | tcpStatus | tcpOptions | listenerStatus | listenerOptions | tcpPeek | closeUdp | setUdpOptions
  | takeUdpError | udpSendSlice | udpSendRoom | udpSendWritten | giveUpUdpRoom | udpRecv | udpRecvSlice | udpStatus
  | udpOptions | udpPeek | udpPeekOptions | udpPeekSlice => exact .refl _

/-- A public call that does not set the clock of TCP leaves the clock of the TCP table where it was. -/
theorem tcpClock_kept {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (other : setsTcpClock (shownBy call) = false) : after.sockets.tcp.now = before.sockets.tcp.now :=
  (tcpTable_kept call other).clock

end StackAcceptJoin
