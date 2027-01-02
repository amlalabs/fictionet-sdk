import StackProofs.Top.Glue.PollEgressIdle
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
import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import UdpLayer.Top.Returns
import UdpLayer.Top.Wake

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- With both send queues empty UDP asks for no poll. -/
theorem bare_ip_loopback_empty_udp_wake {u : AppVecUdpState} {a b : Row} (rows : u.rows.slice.val = [a, b])
    (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem u = ok core.num.U64.MAX :=
  UdpLayerTop.wake_idle mem (vecUdpStorageLaws .Off).rows (owned_two_rows.2 rows).count
    ((owned_two_rows.2 rows).none_queued emptyA emptyB)

theorem bare_ip_loopback_empty_udp_step {im : IpMemory} (s : ifaceOn! lm im)
    (ss : AppVecSockets) (stamp : fictionet_core.Time) (dev : BareIpLoopbackState) (a b : Row)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (emptyA : a.tx.len = 0#usize)
    (emptyB : b.tx.len = 0#usize) (deferred : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (cleared : ss.udp.udp.chosen = core.num.Usize.MAX) :
    iface.egress.InterfaceOf.udp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp dev ss = ok (.Nothing, s, dev, ss) := by
  have two := owned_two_rows.2 rows
  have prepare := UdpLayerTop.udp_prepare_idle (mem := mem) (vecUdpStorageLaws .Off).rows two.count
    (two.none_queued emptyA emptyB) deferred s.stack.last_now
  have same : ({ ss.udp.udp with chosen := core.num.Usize.MAX } : AppVecUdpState) = ss.udp.udp := by
    rw [← cleared]
  rw [same] at prepare
  exact udp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
    (udpMem := udpMemory) true s ss stamp dev ss.udp.udp prepare

/-- The actual scheduler takes its idle TCP turn, sends one UDP datagram, and
stops after the next UDP prepare reports an empty send queue. -/
theorem bare_ip_loopback_egress_sends_one {im : IpMemory} (s next : ifaceOn! lm im)
    (ss sent : AppVecSockets) (stamp : fictionet_core.Time) (frame : Slice U8)
    (lower : BareIpLoopbackLowerIdle s.stack) (first : s.stack.turn = .First)
    (last : next.stack.lookups = .Last) (away : ∀ address, tx.Stack.turns_back lm.mem im.mem s.stack address = ok false)
    (awayNext : ∀ address, tx.Stack.turns_back lm.mem im.mem next.stack address = ok false)
    (tcpIdle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64)
    (input : ss.tcp.input = true) (noError : ss.udp.udp.send_error = none)
    (waiting : sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true)
    (send : iface.egress.InterfaceOf.udp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, sent))
    (empty : iface.egress.InterfaceOf.udp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      next stamp ⟨[frame], none⟩ sent = ok (.Nothing, next, ⟨[frame], none⟩, sent))
    (rests : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake (vecUdpMemory .Off) sent.udp.udp =
      ok core.num.U64.MAX) :
    iface.egress.InterfaceOf.egress_with_udp true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false = ok (true, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with now := s.stack.last_now, input := false, touched := true } }) := by
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := s.stack.last_now } }
  let tcpAfter := { clocked.tcp with input := false, touched := true }
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp s.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, clocked, due]
  have idleStep : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked = ok (.Nothing, s, ⟨[], none⟩, clocked) := by
    exact tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
      (udpMem := udpMemory) true s clocked stamp ⟨[], none⟩ clocked.tcp.host (tcpIdle.prepare s.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := by
    have started : clocked.tcp.input = true := input
    simp [sockets.tcp.TcpSockets.egress_done, started, tcpAfter]
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked true false =
      ok (.Nothing, s, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp [idleStep, tcpDone]
  have write := udp_step_with_tcp true away send tcpAfter
  have drained := udp_step_with_tcp true awayNext empty tcpAfter
  have afterDatagram : iface.egress.InterfaceOf.udp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory { sent with tcp := tcpAfter } next stamp ⟨[frame], none⟩ false true =
      ok (next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true, .Nothing) := by
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp [drained]
  have udpTurn : iface.egress.InterfaceOf.udp_turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } false false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    have actual : iface.egress.InterfaceOf.udp_step true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } =
        ok (.Sent, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := write
    unfold iface.egress.InterfaceOf.udp_turn
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp [actual, afterDatagram]
  have chooseTcp : tx.Stack.tcp_first lm.mem im.mem s.stack = ok true := by simp [StackEffect.Tx.tcp_first_eq, first]
  have turnRun : iface.egress.InterfaceOf.turn true false lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ clocked (true, true) false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn, udpTurn]
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true false false lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ ss false =
      ok ((true, false), next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := by
    have owes : StackEffect.owesNow next.stack = ok false :=
      (udp_step_sent_stays_or_owes_nothing send lower.owesNone lower.noNotices).resolve_left fun stays => nomatch stays.2
    have readTime : Stack.impl.last_now lm.mem im.mem s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
    have exactTurn : iface.egress.InterfaceOf.turn true false lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, true) false =
        ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    simp [readTime, dueAtClock, clocked, noError, waiting, exactTurn,
      StackEffect.quiet_last (s := next) (set := { sent with tcp := tcpAfter }) last
      (StackEffect.goesOn_later (udp := udpMemory)
        owes rests (by decide))]
  have phase := (egress_until_blocked_idle lower.inside
    (lower.drain bareIpLoopbackDevice s stamp ⟨[], none⟩ false)).trans scheduled
  simp [iface.egress.InterfaceOf.egress_with_udp, iface.egress.InterfaceOf.egress_for_queues, phase, tcpAfter, clocked]

/-- After egress reports a changed socket state, the facade clears its call and
report flags and returns the transmitted frame with the completed poll. -/
theorem bare_ip_loopback_finish_sent {im : IpMemory} (s next : ifaceOn! lm im)
    (ss sent : AppVecSockets) (stamp : fictionet_core.Time) (frame : Slice U8)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (noReports : ss.tcp.host.reports_owed = false) (noneDeferred : ss.tcp.host.deferred_mask = 0#u8)
    (unswept : sent.udp.leaving = 0#usize)
    (due : ss.tcp.due_at = 0#u64)
    (egress : iface.egress.InterfaceOf.egress_with_udp true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      (loopBegun s) stamp ⟨[], none⟩ ss false = ok (true, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with now := s.stack.last_now, input := false, touched := true } })) :
    iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (.SocketStateChanged, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with
          now := s.stack.last_now
          input := false
          touched := false
          called := false
          reported := false }, arrived_changed := false }) := by
  simp [iface.InterfaceOf.finish_frame_cycle, iface.egress.InterfaceOf.egress_loop, sockets.tcp.TcpSockets.egress_due, due,
    egress, StackEffect.last_now_eq, end_egress_poll_quiet, noReports, noneDeferred,
    StackEffect.socketSet_finish_egress_poll_unswept, unswept, sockets.upper.SocketSet.finish_tcp_poll, pending, room,
    StackEffect.poll_result_of_eq]

end StackGlue.Poll
