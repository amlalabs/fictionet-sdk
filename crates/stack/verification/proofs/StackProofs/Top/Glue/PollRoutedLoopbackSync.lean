import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollRoutedLoopbackPolled
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: socket synchronization and frame cycle

The slow socket synchronization of the routed loopback on a socket set whose
two UDP rows are equal, unbound and empty, and the frame cycle that follows:
the lower drain moves the IP clock, the idle TCP turn finds nothing and the
poll reports no change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

private abbrev udpMem := vecUdpMemory .Off
private abbrev udpSockMem := vecUdpSocketsMemory .Off
/-- A UDP row of the standard owned socket set. -/
abbrev RoutedUdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
  (alloc.vec.Vec U8)

/-- A UDP row after the source check of the routed loopback's synchronization:
unbound, IPv4 source held, IPv6 source unchecked. -/
def routedCheckedRow (x : RoutedUdpRow) : RoutedUdpRow := { x with address := none, checked4 := .Held, checked6 := .Unchecked }

/-- The slow socket synchronization on the routed loopback with two equal
unbound, empty UDP rows: the UDP source, addresses, sizes and checked rows are
installed, the TCP host takes the device MTU, and the generation is copied
with the bootstrap bit clear. -/
theorem routed_sync_rows (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (x : RoutedUdpRow)
    (hSources : ifc.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (hSizes : ifc.stack.sizes = (1480#usize, 1460#usize))
    (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hClear : (ss.config_gen &&& 9223372036854775808#u64) = 0#u64)
    (hUdpDef : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (hRows : ss.udp.udp.rows.slice.val = [x, x]) (hxAddr : x.address = none) (hxTx : x.tx.len = 0#usize) :
    ∃ (rows : alloc.vec.Vec RoutedUdpRow) (gen : U64),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpSockMem ifc ss =
        ok { ss with
          tcp := { ss.tcp with
            host := { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu }
            due_at := 0#u64
            input := true
            touched := true },
          udp := { ss.udp with
            udp := { ss.udp.udp with
              source4 := bareIpLoopbackCidr.address
              source6 := 0#u128
              addresses := ifc.stack.addresses
              size4_max := 1480#usize
              size6_max := 1460#usize
              rows } },
          config_gen := gen } ∧
      facade.aux_gen_set ifc.stack.config_gen false = ok gen ∧
      rows.slice.val = [routedCheckedRow x, routedCheckedRow x] := by
  have checked := bare_ip_loopback_check_empty_send x ifc.stack.addresses hxAddr hxTx
  obtain ⟨rows, gen, run, now_, genCall, _⟩ := bare_ip_loopback_sync_pair ifc ss x x _ _ hSources hSizes hRows hTcpDef
    hUdpDef (tcp_loopback_has_aux_flag_false_of_clear _ hClear) checked checked
  exact ⟨rows, gen, run, genCall, now_⟩

/-- The frame cycle of the routed loopback's first poll: the drain moves the
IP clock, the TCP turn finds nothing, and the poll reports a change only if an
arrival or a failed lookup marked the sockets before it. -/
theorem routed_finish (s : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ss : AppVecSockets) (stamp : time.Instant) (ready : RoutedLoopbackReady r0 r1 s.stack)
    (idle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = true)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (called : ss.tcp.called = false) (reported : ss.tcp.reported = false)
    (noReports : ss.tcp.host.reports_owed = false) :
    iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      s stamp ⟨[], none⟩ ss false true =
        ok (if ss.arrived_changed then .SocketStateChanged else .None, routedPolled s, ⟨[], none⟩,
          { ss with
            tcp := { ss.tcp with
              now := s.stack.last_now
              input := false
              touched := false
              called := false
              reported := false }
            arrived_changed := false }) := by
  let polled := routedPolled s
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := polled.stack.last_now } }
  let tcpAfter := { clocked.tcp with input := false, touched := true }
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp
      polled.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, clocked, due]
  have idleStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked = ok (.Nothing, polled, ⟨[], none⟩, clocked) :=
    tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory) (udpMem := udpSockMem)
      true polled clocked stamp ⟨[], none⟩ clocked.tcp.host (idle.prepare polled.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := by
    simp [sockets.tcp.TcpSockets.egress_done, clocked, input, tcpAfter]
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked false false =
      ok (.Nothing, polled, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp [idleStep, tcpDone]
  have chooseTcp : tx.Stack.tcp_first polled.stack = ok true := by
    simp [StackEffect.Tx.tcp_first_eq, polled, ready.turn]
  have turnRun : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked (true, false) false =
      ok (.Nothing, polled, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn]
  have readTime : Stack.impl.last_now polled.stack = ok polled.stack.last_now := StackEffect.last_now_eq _
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem polled stamp ⟨[], none⟩ ss false =
      ok ((false, false), polled, ⟨[], none⟩, { ss with tcp := tcpAfter }) := by
    have exactTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        polled stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, false) false =
        ok (.Nothing, polled, ⟨[], none⟩, { ss with tcp := tcpAfter }, false) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    have owes : StackEffect.owesNow polled.stack = false :=
      StackEffect.owesNow_empty ready.icmpEmpty ready.noNotices
    simp [readTime, dueAtClock, clocked, exactTurn, StackEffect.quiet_unasked (s := polled) ready.lookups owes]
  have drain := routed_loopback_lower_drain s r0 r1 ready stamp ⟨[], none⟩ false
  simp [iface.InterfaceOf.finish_frame_cycle, iface.egress.InterfaceOf.egress_loop,
    iface.egress.InterfaceOf.egress_for_queues, iface.egress.InterfaceOf.egress_until_blocked,
    drain, scheduled, tcpAfter, clocked, StackEffect.last_now_eq, end_egress_poll_quiet, noReports, idle.deferred,
    sockets.upper.SocketSet.finish_egress_poll, pending, room, called, reported, StackEffect.poll_result_of_eq, polled]

end StackGlue.Poll
