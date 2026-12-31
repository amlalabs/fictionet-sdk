import StackProofs.Top.Glue.PollEgressIdle
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollBareIpLoopbackEgress
import StackProofs.Top.Glue.PollBareIpLoopbackUdpDelivery
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Top.Glue.TcpPullQuiet

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

private theorem no_udp_waiting (ss : AppVecSockets) (a b : Row)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize) :
    sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok false := by
  have count : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize :=
    (owned_two_rows.mpr rows).count
  have first := owned_udp_layer_row_at ss.udp.udp 0#usize a (by rw [rows]; rfl)
  have second := owned_udp_layer_row_at ss.udp.udp 1#usize b (by rw [rows]; rfl)
  have readFirst : udpMemory.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss.udp.udp.rows 0#usize = ok (some a) := first
  have readSecond : udpMemory.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss.udp.udp.rows 1#usize = ok (some b) := second
  have lenA : sockets.udp.UdpSockets.tx_len udpMemory ss.udp 0#usize = ok 0#usize := by
    simp only [sockets.udp.UdpSockets.tx_len, readFirst, Std.bind_ok, emptyA]
  have lenB : sockets.udp.UdpSockets.tx_len udpMemory ss.udp 1#usize = ok 0#usize := by
    simp only [sockets.udp.UdpSockets.tx_len, readSecond, Std.bind_ok, emptyB]
  have last : sockets.udp.UdpSockets.first_waiting_loop udpMemory ss.udp 2#usize 2#usize =
      ok core.num.Usize.MAX := by rw [sockets.udp.UdpSockets.first_waiting_loop]; simp
  have middle : sockets.udp.UdpSockets.first_waiting_loop udpMemory ss.udp 2#usize 1#usize =
      ok core.num.Usize.MAX := by
    rw [sockets.udp.UdpSockets.first_waiting_loop]
    simp [lenB, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, last]
  have find : sockets.udp.UdpSockets.first_waiting udpMemory ss.udp = ok core.num.Usize.MAX := by
    unfold sockets.udp.UdpSockets.first_waiting
    rw [count, Std.bind_ok, sockets.udp.UdpSockets.first_waiting_loop]
    simp [lenA, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, middle]
  by_cases zero : ss.udp.count = 0#usize
  · simp [sockets.udp.UdpSockets.waiting, zero]
  · simp [sockets.udp.UdpSockets.waiting, zero, count, find]

/-- After the receive, maintenance sees two empty UDP send queues and keeps
the receiver's newly written queue intact. -/
theorem bare_ip_loopback_pull_after_receive {im : IpMemory} (s : ifaceOn! lm im) (ss : AppVecSockets)
    (a b : Row) (rows : ss.udp.udp.rows.slice.val = [a, b]) (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize)
    (noError : ss.udp.udp.send_error = none) (noReports : ss.tcp.host.reports_owed = false) (noneDeferred : ss.tcp.host.deferred_mask = 0#u8)
    (noNotices : s.stack.link.owed_up_len = 0#usize) (linkLater : s.stack.last_now < s.stack.link_due)
    (sixCurrent : s.stack.ip.host.six.changes = s.stack.generation) :
    iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory s ss =
      ok (true, s, { ss with udp_quiet := true }) := by
  have waiting := no_udp_waiting ss a b rows emptyA emptyB
  have tcpPull : sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory ss.tcp s.stack.last_now =
      ok (false, ss.tcp) := tcp_pull_reports_quiet noReports (.inl noneDeferred)
  have transports : sockets.upper.SocketSet.pull_transports vecTcpSocketsMemory udpMemory ss s.stack.last_now =
      ok { ss with udp_quiet := true } :=
    StackEffect.socketSet_pull_transports_iff.mpr
      ⟨_, StackEffect.socketSet_pull_tcp_iff.mpr ⟨_, _, tcpPull, rfl⟩, .inl ⟨noError, waiting, by simp⟩⟩
  have sync6 : Stack.sync6 lm.mem im.mem s.stack = ok (false, s.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    simp [sixCurrent]
  have maintenance : Stack.poll_maintenance_now lm.mem im.mem (socketUpper vecTcpSocketsMemory udpMemory)
        s.stack ss = ok (false, s.stack, { ss with udp_quiet := true }) := by
    rw [poll_maintenance_now_eq]
    simp [noNotices, not_le.mpr linkLater, transports, sync6]
  rw [pull_phase_eq vecTcpSocketsMemory udpMemory s ss maintenance]
  rfl

/-- With UDP send queues empty, the second poll runs the idle TCP turn,
installs its distant wake and returns the receive change. -/
theorem bare_ip_loopback_finish_after_receive {im : IpMemory} (start : ifaceOn! lm im)
    (ss : AppVecSockets) (stamp : time.Instant) (lower : BareIpLoopbackLowerIdle start.stack)
    (first : start.stack.turn = .First) (idle : OwnedTcpIdle ss.tcp.host)
    (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = false)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (noReports : ss.tcp.host.reports_owed = false) (unswept : ss.udp.leaving = 0#usize) :
    iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      start stamp ⟨[], none⟩ ss true true = ok (.SocketStateChanged, { start with local_turns := 0#u8 }, ⟨[], none⟩,
        { ss with tcp := { ss.tcp with
          now := start.stack.last_now
          due_at := fictionet_layer_tcp.seq.FAR
          input := false
          touched := false
          called := false
          reported := false }, arrived_changed := false }) := by
  generalize begun : { start with local_turns := 0#u8 } = s
  have same : s.stack = start.stack := by rw [← begun]
  rw [← same] at lower first ⊢
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := s.stack.last_now } }
  let tcpAfter := { clocked.tcp with due_at := fictionet_layer_tcp.seq.FAR, input := false, touched := true }
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp s.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, clocked, due]
  have idleStep : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked = ok (.Nothing, s, ⟨[], none⟩, clocked) :=
    tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory) (udpMem := udpMemory)
      true s clocked stamp ⟨[], none⟩ clocked.tcp.host (idle.prepare s.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := OwnedTcpIdle.egress_done (ss := clocked) idle input
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked false true =
      ok (.Nothing, s, ⟨[], none⟩, { clocked with tcp := tcpAfter }, true) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp [idleStep, tcpDone]
  have chooseTcp : tx.Stack.tcp_first lm.mem im.mem s.stack = ok true := by simp [StackEffect.Tx.tcp_first_eq, first]
  have turnRun : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked (true, false) true =
      ok (.Nothing, s, ⟨[], none⟩, { clocked with tcp := tcpAfter }, true) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn]
  have readTime : Stack.impl.last_now lm.mem im.mem s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true true false lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ ss true =
      ok ((true, false), s, ⟨[], none⟩, { ss with tcp := tcpAfter }) := by
    have exactTurn : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, false) true =
        ok (.Nothing, s, ⟨[], none⟩, { ss with tcp := tcpAfter }, true) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    have owes : StackEffect.owesNow s.stack = ok false :=
      StackEffect.owesNow_empty lower.icmpEmpty lower.noNotices
    simp [readTime, dueAtClock, clocked, exactTurn, StackEffect.quiet_unasked lower.lookups owes]
  have phase := (egress_until_blocked_idle lower.inside
    (lower.drain bareIpLoopbackDevice s stamp ⟨[], none⟩ true)).trans scheduled
  simp [iface.InterfaceOf.finish_frame_cycle, iface.egress.InterfaceOf.egress_loop, begun,
    iface.egress.InterfaceOf.egress_for_queues, phase, tcpAfter, clocked, StackEffect.last_now_eq, end_egress_poll_quiet,
    noReports, idle.deferred, StackEffect.socketSet_finish_egress_poll_unswept, unswept,
    sockets.upper.SocketSet.finish_tcp_poll, pending, room, StackEffect.poll_result_of_eq]

end StackGlue.Poll
