import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Top.Glue.PollBareIpLoopbackLowerIdle
import StackProofs.Top.Glue.PollBareIpLoopbackTcpIdle
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Top.Glue.PollUdpSentOwes
import StackProofs.Top.Glue.PollBareIpLoopbackMaintenance
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

private theorem two_rows_empty {u : AppVecUdpState} {a b : Row} (rows : u.rows.slice.val = [a, b])
    (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize) (i : Usize) (row : Row) (bound : i < 2#usize)
    (call : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row)) : row.tx.len = 0#usize := by
  have read : i.val = 0 ∨ i.val = 1 := by
    have small : i.val < 2 := bound
    omega
  rcases read with zero | one
  · have index : i = 0#usize := UScalar.eq_of_val_eq zero
    have first := owned_udp_layer_row_at u 0#usize a (by rw [rows]; rfl)
    rw [index, first] at call
    obtain rfl := Option.some.inj (Result.ok_injective call.symm)
    exact emptyA
  · have index : i = 1#usize := UScalar.eq_of_val_eq one
    have second := owned_udp_layer_row_at u 1#usize b (by rw [rows]; rfl)
    rw [index, second] at call
    obtain rfl := Option.some.inj (Result.ok_injective call.symm)
    exact emptyB

/-- With both send queues empty UDP asks for no poll. -/
theorem bare_ip_loopback_empty_udp_wake {u : AppVecUdpState} {a b : Row} (rows : u.rows.slice.val = [a, b])
    (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem u = ok core.num.U64.MAX :=
  udp_wake_max_of_empty_rows mem (vecUdpStorageLaws .Off).rows (owned_udp_layer_two_rows u a b rows)
    (two_rows_empty rows emptyA emptyB)

theorem bare_ip_loopback_empty_udp_step {R MB : Usize} (s : iface.InterfaceOf R MB)
    (ss : AppVecSockets) (stamp : time.Instant) (dev : BareIpLoopbackState) (a b : Row)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (emptyA : a.tx.len = 0#usize)
    (emptyB : b.tx.len = 0#usize) (deferred : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (cleared : ss.udp.udp.chosen = core.num.Usize.MAX) :
    iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp dev ss = ok (.Nothing, s, dev, ss) := by
  have count := owned_udp_layer_two_rows ss.udp.udp a b rows
  have prepare := udp_empty_rows_prepare_none mem (vecUdpStorageLaws .Off).rows ss.udp.udp
    s.stack.last_now 2#usize count (two_rows_empty rows emptyA emptyB) (Or.inl deferred)
  have same : ({ ss.udp.udp with chosen := core.num.Usize.MAX } : AppVecUdpState) = ss.udp.udp := by
    rw [← cleared]
  rw [same] at prepare
  exact udp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
    (udpMem := udpMemory) true s ss stamp dev ss.udp.udp prepare

/-- The actual scheduler takes its idle TCP turn, sends one UDP datagram, and
stops after the next UDP prepare reports an empty send queue. -/
theorem bare_ip_loopback_egress_sends_one {R MB : Usize} (s next : iface.InterfaceOf R MB)
    (ss sent : AppVecSockets) (stamp : time.Instant) (frame : Slice U8)
    (lower : BareIpLoopbackLowerIdle s.stack) (first : s.stack.turn = .First)
    (last : next.stack.lookups = .Last)
    (tcpIdle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64)
    (input : ss.tcp.input = true) (noError : ss.udp.udp.send_error = none)
    (waiting : sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true)
    (send : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, sent))
    (empty : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      next stamp ⟨[frame], none⟩ sent = ok (.Nothing, next, ⟨[frame], none⟩, sent))
    (rests : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake (vecUdpMemory .Off) sent.udp.udp =
      ok core.num.U64.MAX) :
    iface.egress.InterfaceOf.egress_loop true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (true, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with now := s.stack.last_now, input := false, touched := true } }) := by
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := s.stack.last_now } }
  let tcpAfter := { clocked.tcp with input := false, touched := true }
  have dueBefore : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory ss.tcp s.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, due]
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp s.stack.last_now = ok true :=
    dueBefore
  have idleStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked = ok (.Nothing, s, ⟨[], none⟩, clocked) := by
    exact tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
      (udpMem := udpMemory) true s clocked stamp ⟨[], none⟩ clocked.tcp.host (tcpIdle.prepare s.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := by
    have started : clocked.tcp.input = true := input
    simp [sockets.tcp.TcpSockets.egress_done, started, tcpAfter]
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked true false =
      ok (.Nothing, s, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp [idleStep, tcpDone]
  have write := udp_step_with_tcp true send tcpAfter
  have drained := udp_step_with_tcp true empty tcpAfter
  have afterDatagram : iface.egress.InterfaceOf.udp_turn_loop true bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory { sent with tcp := tcpAfter } next stamp ⟨[frame], none⟩ false true =
      ok (next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true, .Nothing) := by
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp [drained]
  have udpTurn : iface.egress.InterfaceOf.udp_turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } false false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    have actual : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } =
        ok (.Sent, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := write
    unfold iface.egress.InterfaceOf.udp_turn
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp [actual, afterDatagram]
  have chooseTcp : tx.Stack.tcp_first s.stack = ok true := by simp [StackEffect.Tx.tcp_first_eq, first]
  have turnRun : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked (true, true) false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn, udpTurn]
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true false false bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ ss false =
      ok ((true, false), next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := by
    have readTime : Stack.impl.last_now s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
    have exactTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, true) false =
        ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    simp [readTime, dueAtClock, clocked, noError, waiting, exactTurn,
      StackEffect.quiet_last (set := { sent with tcp := tcpAfter }) last
      (StackEffect.goesOn_later (udp := udpMemory)
        (udp_step_sent_owes_nothing send lower.icmpEmpty lower.noNotices) rests (by decide))]
  have readTime : Stack.impl.last_now s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
  have drain := lower.drain bareIpLoopbackDevice s stamp ⟨[], none⟩ false
  simp [iface.egress.InterfaceOf.egress_loop, iface.egress.InterfaceOf.egress_with_udp,
    iface.egress.InterfaceOf.egress_for_queues, iface.egress.InterfaceOf.egress_until_blocked,
    readTime, dueBefore, drain, scheduled, tcpAfter, clocked]

/-- After egress reports a changed socket state, the facade clears its call and
report flags and returns the transmitted frame with the completed poll. -/
theorem bare_ip_loopback_finish_sent {R MB : Usize} (s next : iface.InterfaceOf R MB)
    (ss sent : AppVecSockets) (stamp : time.Instant) (frame : Slice U8)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (noReports : ss.tcp.host.reports_owed = false) (noneDeferred : ss.tcp.host.deferred_mask = 0#u8)
    (egress : iface.egress.InterfaceOf.egress_loop true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (true, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with now := s.stack.last_now, input := false, touched := true } })) :
    iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (.SocketStateChanged, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with
          now := s.stack.last_now
          input := false
          touched := false
          called := false
          reported := false }, arrived_changed := false }) := by
  simp [iface.InterfaceOf.finish_frame_cycle, egress, StackEffect.last_now_eq, end_egress_poll_quiet, noReports,
    noneDeferred, sockets.upper.SocketSet.finish_egress_poll, pending, room, StackEffect.poll_result_of_eq]

end StackGlue.Poll
