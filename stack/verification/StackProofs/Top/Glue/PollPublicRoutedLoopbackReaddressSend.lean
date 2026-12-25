import StackProofs.Top.Glue.PollPublicRoutedLoopbackReaddress
import StackProofs.Top.Glue.PollRoutedLoopbackSettledUdp
import StackProofs.Top.Glue.PollRoutedLoopbackTransmit
import AddressOctets
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Top.Glue.PollReceivePrep

/-! # Routed bare-IP loopback: a UDP send after the equal-prefix rows reverse

The same interface and socket set go through three actual polls. The first is
the quiet poll of the tie `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/24
via 203.0.113.3]`; the second, after `set_addressing`, installs the reversed
rows at `routes_due` (`routed_loopback_readdress_tie`). On the socket set the
second poll returned, the actual `add_udp` pair, two binds and one send queue
a datagram for `198.51.100.7`, and the third poll, on the interface the second
returned, sends it as one IPv4 frame. IP's header answer names `203.0.113.3`;
before the replacement the native next hop was `203.0.113.1`. The third poll
finds the socket set's generation current, so it runs no synchronization. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Everything the send after the replacement returns: the socket calls on
the socket set `out'` the second poll returned, the third poll from exactly
the interface `s` the second poll returned, IP's header answer through `hop`,
the socket rows and entries after the send, and the exact IPv4 frame the
device received. -/
def RoutedReaddressedSend (hop : U32) (stamp : time.Instant) (portA portB : U16) (data : Slice U8)
    (s : iface.InterfaceOf R0 MB0) (out' s₁ s₂ s₃ s₄ queued final : AppVecSockets)
    (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram) : Prop :=
  sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory out' = ok (.Ok a, s₁) ∧
  sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory s₁ = ok (.Ok b, s₂) ∧ a ≠ b ∧
  ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧ ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
  (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 → data.length ≤ (udpLimits st).1.val →
        ownedUdpSend s₄ st a data ⟨⟨.V4 routedPeerOctets, portB⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ = ok (.Ok (), queued)) ∧
  queued.config_gen = s.stack.config_gen ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
    ok (.SocketStateChanged, s, ⟨[frame], none⟩, final) ∧
  (∃ (len : Usize) (bytes : U32), len.val = 8 + data.length ∧ bytes.val = 28 + data.length ∧
    fictionet_layer_ip.Host.header_for (ipMem R0 MB0) s.stack.ip.host (routedUdpHeader len).requested =
      ok (.Now (routedFrameHeader hop bytes))) ∧
  queued.udp.entries = s₂.udp.entries ∧ final.udp.entries = s₂.udp.entries ∧
  final.config_gen = s.stack.config_gen ∧
  (∃ sending sender other : RoutedUdpRow,
    queued.udp.udp.rows.slice.val = [sending, other] ∧ sending.tx.len = 1#usize ∧
    final.udp.udp.rows.slice.val = [sender, other] ∧ sender = { sending with tx := sender.tx } ∧
    sender.tx.len = 0#usize ∧ sender.port = portA ∧
    other.port = portB ∧ other.tx.len = 0#usize ∧ other.rx.len = 0#usize) ∧
  frame.length = 28 + data.length ∧ Ipv4Encodes packet (octs frame.val) ∧
  packet.header.ihl.toNat = 5 ∧ packet.header.totalLength.toNat = frame.length ∧
  packet.header.df = true ∧ packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
  packet.header.ttl.toNat = 64 ∧ packet.header.protocol.toNat = 17 ∧
  packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧ packet.header.dst.toNat = routedPeer4.val ∧
  packet.payload = octs (frame.val.drop 20) ∧ (frame.val.drop 20).drop 8 = data.val ∧
  Udp.Encodes { addrs := routedUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩ packet.payload

/-- The frame cycle of a later poll with one datagram waiting: the lower
drain moves the IP clock, the idle TCP turn finds nothing and puts its wake
far away, and the one datagram goes out. -/
private theorem finish_sent (s next : iface.InterfaceOf R0 MB0) (r0 r1 : fictionet_layer_ip.routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 s.stack)
    (ss sent : AppVecSockets) (stamp : time.Instant) (frame : Slice U8)
    (idle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = false)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (noError : ss.udp.udp.send_error = none)
    (waiting : sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true)
    (send : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      (routedPolled s) stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, sent))
    (empty : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      next stamp ⟨[frame], none⟩ sent = ok (.Nothing, next, ⟨[frame], none⟩, sent))
    (rests : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake (vecUdpMemory .Off) sent.udp.udp =
      ok core.num.U64.MAX) :
    iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (.SocketStateChanged, next, ⟨[frame], none⟩,
        { sent with
          tcp := { ss.tcp with
            now := s.stack.last_now
            due_at := fictionet_layer_tcp.seq.FAR
            input := false
            touched := false
            called := false
            reported := false }
          arrived_changed := false }) := by
  let polled := routedPolled s
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := polled.stack.last_now } }
  let tcpAfter := { clocked.tcp with due_at := fictionet_layer_tcp.seq.FAR, input := false, touched := true }
  have dueBefore : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory ss.tcp s.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, due]
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp polled.stack.last_now =
      ok true := dueBefore
  have idleStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      polled stamp ⟨[], none⟩ clocked = ok (.Nothing, polled, ⟨[], none⟩, clocked) :=
    tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory) (udpMem := udpMemory)
      true polled clocked stamp ⟨[], none⟩ clocked.tcp.host (idle.prepare polled.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false = ok tcpAfter :=
    OwnedTcpIdle.egress_done (ss := clocked) idle input
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      polled stamp ⟨[], none⟩ clocked true false =
      ok (.Nothing, polled, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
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
      polled stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } false false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    have actual : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        polled stamp ⟨[], none⟩ { clocked with tcp := tcpAfter } =
        ok (.Sent, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := write
    unfold iface.egress.InterfaceOf.udp_turn
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp [actual, afterDatagram]
  have chooseTcp : tx.Stack.tcp_first polled.stack = ok true := by
    simp [StackEffect.Tx.tcp_first_eq, polled, ready.turn]
  have turnRun : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      polled stamp ⟨[], none⟩ clocked (true, true) false =
      ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn, udpTurn]
  have readTime : Stack.impl.last_now polled.stack = ok polled.stack.last_now := StackEffect.last_now_eq _
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true false false bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory polled stamp ⟨[], none⟩ ss false =
      ok ((true, false), next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := by
    have exactTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        polled stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, true) false =
        ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    simp [readTime, dueAtClock, clocked, noError, waiting, exactTurn, StackEffect.quiet_eq,
      StackEffect.goesOn_later (udp := udpMemory) (udp_step_sent_owes_nothing send ready.icmpEmpty ready.noNotices)
        rests (by decide)]
  have readTimeBefore : Stack.impl.last_now s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
  have drain := routed_loopback_lower_drain s r0 r1 ready stamp ⟨[], none⟩ false
  simp [iface.InterfaceOf.finish_frame_cycle, iface.egress.InterfaceOf.egress_loop,
    iface.egress.InterfaceOf.egress_with_udp, iface.egress.InterfaceOf.egress_for_queues,
    iface.egress.InterfaceOf.egress_until_blocked, readTimeBefore, dueBefore, drain, scheduled, tcpAfter,
    clocked, polled, sockets.upper.SocketSet.finish_egress_poll, pending, room, StackEffect.poll_result_of_eq]

/-- The actual socket calls and the actual poll on a routed loopback
interface and a socket set that an earlier poll synchronized at the same
clock and generation. -/
private theorem settled_send (hop : U32) (r0 r1 : fictionet_layer_ip.routes.Route4)
    (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (stamp : time.Instant)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (polled : routedPolled s = s)
    (hops : RoutedHops [r0, r1] hop s.stack.ip.host)
    (clock : s.now = stamp) (unchanged : s.changed = false)
    (settled : RoutedSettledSockets ss) (synced : RoutedSyncedSockets ss) (unused : RoutedUnusedUdp ss)
    (current : ss.config_gen = s.stack.config_gen)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ (s₁ s₂ s₃ s₄ queued final : AppVecSockets) (a b : sockets.UdpHandle) (frame : Slice U8)
      (packet : Ipv4Datagram),
      RoutedReaddressedSend hop stamp portA portB data s ss s₁ s₂ s₃ s₄ queued final a b frame packet := by
  have hostReady : RoutedHostReady s.stack.ip.host hop :=
    ⟨ready.v4Len, ready.v4Head, ready.config, ready.last4, ready.noRedirect, ready.routes4Len,
      ready.noPmtu4, ready.payloadLimit, hops.2.2.1⟩
  have destination : core.num.U32.from_be_bytes routedPeerOctets ≠ 0#u32 := by
    unfold routedPeerOctets
    rw [AddressOctets.u32_from_to]
    unfold routedPeer4
    decide
  -- the socket calls
  obtain ⟨s₁, s₂, s₃, s₄, queued, a, b, rowA, rowB, m, met, pay, addA, addB, distinct, bindA, bindB, send,
      rows, atA, atB, view, loc, remote, toPort, len, held, octets, _, emptyRxB, emptyTxB, entries, count,
      frameQueued⟩ :=
    routed_settled_udp_send ss synced unused portA portB nonzeroA nonzeroB distinctPorts routedPeerOctets destination data fits
  have tcpSame : queued.tcp = ss.tcp := by rw [frameQueued]
  have genSame : queued.config_gen = s.stack.config_gen := by rw [frameQueued]; exact current
  have udpSame : queued.udp.udp = { ss.udp.udp with rows := queued.udp.udp.rows } :=
    congrArg (fun set : AppVecSockets => set.udp.udp) frameQueued
  have source4 : queued.udp.udp.source4 = bareIpLoopbackCidr.address := by rw [udpSame]; exact synced.source4
  have size4 : queued.udp.udp.size4_max = 1480#usize := by rw [udpSame]; exact synced.size4
  have size6 : queued.udp.udp.size6_max = 1460#usize := by rw [udpSame]; exact synced.size6
  have noError : queued.udp.udp.send_error = none := by rw [udpSame]; exact settled.udpError
  have noDeferred : queued.udp.udp.deferred_at = core.num.U64.MAX := by rw [udpSame]; exact settled.udpDeferred
  have length : m.len.val ≤ 1472 := by
    rw [len]
    change data.length ≤ 1472
    omega
  have oneQueued : rowA.tx.len = 1#usize := UScalar.eq_of_val_eq view.len
  have names : queued.udp.count ≠ 0#usize := by rw [count]; decide
  -- the pull phase
  have maintenance := bare_ip_loopback_pull_phase s (clockedSockets queued s.stack.last_now) rowA rowB m met pay rows names emptyTxB view
    ⟨portA, 0#u8, none, .Want, held⟩
    (by rw [size4, size6]; exact bare_ip_loopback_ipv4_fits m routedPeerOctets remote length)
    noError noDeferred (by change queued.tcp.host.reports_owed = false; rw [tcpSame]; exact settled.reports) ready.noNotices ready.linkLater ready.sixCurrent
  have maintenance2 := bare_ip_loopback_pull_phase s { clockedSockets queued s.stack.last_now with udp_quiet := false }
    rowA rowB m met pay rows names emptyTxB view
    ⟨portA, 0#u8, none, .Want, held⟩
    (by rw [size4, size6]; exact bare_ip_loopback_ipv4_fits m routedPeerOctets remote length)
    noError noDeferred (by change queued.tcp.host.reports_owed = false; rw [tcpSame]; exact settled.reports) ready.noNotices ready.linkLater ready.sixCurrent
  -- the send inside the frame cycle
  obtain ⟨packetLen, packetSize, prepare⟩ :=
    routed_loopback_udp_prepare queued.udp.udp rowA rowB m met pay s.stack.last_now rows emptyTxB view
      noError noDeferred source4 ⟨size4, size6⟩ portA held loc remote length
  have packetLength : packetLen.val = 8 + data.length := by
    rw [packetSize]; exact congrArg (fun l => 8 + l.val) len
  have lengthFits : packetLen.val ≤ 1480 := by omega
  obtain ⟨bytes, bytesValue, hostHeader, _⟩ :=
    routed_loopback_ipv4_header s.stack.ip hop hostReady packetLen lengthFits
  obtain ⟨total, totalLength, plan⟩ :=
    routed_loopback_udp_plan s.stack queued.udp.udp hop hostReady packetLen lengthFits prepare
  obtain ⟨afterSend, sent, sender, frame, packet, sentStep, sentRows, drained, _, sentRow, sentEntries,
    sentGen, sentUdp, nextFrame, frameSize, framing, ihl, ipLength, df, mf, offset, ttl, proto, src, dst,
    packetBytes, frameBytes, udpWire⟩ :=
    routed_loopback_udp_step_sent s { clockedSockets queued s.stack.last_now with udp_quiet := false } stamp rowA rowB
      m met pay packetLen total hop hostReady plan rows view source4 portA held loc remote
      packetSize lengthFits totalLength
  have sameClock : Machines.callNow s.stack.last_now = s.stack.ip.host.now :=
    congrArg (fun i : iface.InterfaceOf R0 MB0 => i.stack.ip.host.now) polled
  have afterSame : afterSend = s := by
    rw [nextFrame, sameClock]
    simp [← ready.last4, ← ready.last4Until, ← ready.turn]
  rw [afterSame] at sentStep
  have entireFrame : frame.length = 28 + data.length := by
    have size : frame.length = total.val := congrArg UScalar.val frameSize
    omega
  have waiting : sockets.udp.UdpSockets.waiting udpMemory queued.udp = ok true :=
    bare_ip_loopback_udp_waiting queued rowA rowB rows names (by rw [oneQueued]; decide)
  have quietStep := bare_ip_loopback_empty_udp_step s sent stamp ⟨[frame], none⟩ sender rowB
    sentRows drained emptyTxB (by rw [sentUdp]; exact noDeferred) (by rw [sentUdp])
  have finish := finish_sent s s r0 r1 ready { clockedSockets queued s.stack.last_now with udp_quiet := false } sent stamp frame
    (by change OwnedTcpIdle queued.tcp.host; rw [tcpSame]; exact settled.idle)
    (by change queued.tcp.due_at = _; rw [tcpSame]; exact synced.due)
    (by change queued.tcp.input = _; rw [tcpSame]; exact synced.input)
    (by change queued.tcp.pending = _; rw [tcpSame]; exact settled.pending)
    (by change queued.tcp.room_given = _; rw [tcpSame]; exact settled.room)
    noError waiting (by rw [polled]; exact sentStep) quietStep
    (bare_ip_loopback_empty_udp_wake sentRows drained emptyTxB)
  -- the third poll: the generation is current, so no synchronization runs
  have received : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory s stamp ⟨[], none⟩ { clockedSockets queued s.stack.last_now with udp_quiet := false } =
      ok (false, s, ⟨[], none⟩, { clockedSockets queued s.stack.last_now with udp_quiet := false }) := by
    unfold iface.ingress.InterfaceOf.receive_frames
    exact (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory stamp s ⟨[], none⟩ { clockedSockets queued s.stack.last_now with udp_quiet := false } false _).mpr (.stop rfl)
  have effective : iface.InterfaceOf.advance_time s stamp = ok (stamp, s) := by
    unfold iface.InterfaceOf.advance_time
    simp [clock, StackTime.total_micros_eq]
  let final : AppVecSockets := { sent with
    tcp := { queued.tcp with
      now := s.stack.last_now
      due_at := fictionet_layer_tcp.seq.FAR
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  have equal : (queued.config_gen != s.stack.config_gen) = false := by rw [genSame]; simp
  have pollRun : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp
      ⟨[], none⟩ queued = ok (.SocketStateChanged, s, ⟨[frame], none⟩, final) := by
    rw [poll_dispatch, ready.medium]
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s s s stamp stamp ⟨[], none⟩ queued effective (by simp [unchanged])]
    simp only [equal, Bool.false_eq_true, ↓reduceIte]
    apply thenOk maintenance
    apply thenOk received
    simp only [maintenance2, Std.bind_ok, Std.uncurry_apply_pair]
    exact finish
  have isUdp : packet.header.protocol.toNat = 17 := by
    rw [proto]
    unfold PROTOCOL
    rfl
  rw [octets] at frameBytes udpWire
  rw [toPort] at udpWire
  exact ⟨s₁, s₂, s₃, s₄, queued, final, a, b, frame, packet, addA, addB, distinct, bindA, bindB, send, genSame,
    pollRun, ⟨packetLen, bytes, packetLength, by rw [bytesValue, packetLength]; omega, hostHeader⟩,
    entries, sentEntries.trans entries, sentGen.trans genSame,
    ⟨rowA, sender, rowB, rows, oneQueued, sentRows, sentRow, drained, by rw [sentRow]; exact atA, atB,
      emptyTxB, emptyRxB⟩,
    entireFrame, framing, ihl, ipLength.trans (congrArg UScalar.val frameSize).symm, df, mf, offset, ttl,
    isUdp, src, dst, packetBytes, frameBytes, udpWire⟩

/-- After the equal-prefix rows are reversed on the reached interface, a
datagram for `198.51.100.7` queued on the same reached socket set leaves in
the next actual poll, as one exact IPv4 frame through `203.0.113.3`. The
replacement's own readbacks (`RoutedReaddressTie`) give the earlier next hop
`203.0.113.1` and the changed configuration generation. -/
theorem routed_loopback_readdress_tie_send
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (_nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh configured restaged reconfigured : iface.InterfaceOf R0 MB0)
      (ss out out' s₁ s₂ s₃ s₄ queued final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram),
      RoutedReaddressTie sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
        fresh configured restaged reconfigured ss out out' ∧
      RoutedReaddressedSend routedHopTwin stamp portA portB data reconfigured out'
        s₁ s₂ s₃ s₄ queued final a b frame packet := by
  obtain ⟨fresh, configured, restaged, reconfigured, ss, out, out', tie, ready, polled, settled, synced,
    unused, current⟩ :=
    routed_loopback_readdress_tie_settled sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
  have facts := tie
  obtain ⟨_, _, _, _, _, _, _, _, _, hops, _, unchanged, clock, _⟩ := facts
  obtain ⟨s₁, s₂, s₃, s₄, queued, final, a, b, frame, packet, sent⟩ :=
    settled_send routedHopTwin routedRowTwin routedRowWide reconfigured out' stamp ready polled hops clock
      unchanged settled synced unused current portA portB nonzeroA nonzeroB differentPorts data fits
  exact ⟨fresh, configured, restaged, reconfigured, ss, out, out', s₁, s₂, s₃, s₄, queued, final, a, b,
    frame, packet, tie, sent⟩

#print axioms routed_loopback_readdress_tie_send

end StackGlue.Poll
