import StackProofs.Top.Glue.PollRoutedLoopbackUdpWire
import StackProofs.Top.Glue.PollRoutedLoopbackPolled
import StackProofs.Top.Glue.PollBareIpLoopbackEgress
import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollTurnLending
import UdpLayer.Lemmas.Rfc.RangeMut
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: UDP egress step and egress loop

The routed versions of `PollBareIpLoopbackTransmit` and of
`bare_ip_loopback_egress_sends_one`. The UDP step serializes the datagram to
the peer into the device's transmit slice and wraps it in IPv4; the egress
loop first runs the routed lower drain (the IP clock moves), takes the idle
TCP turn, sends the one datagram and stops when UDP has nothing more. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerRfc FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem set_suffix {buf suffix : Slice U8} (sameLength : 20 + suffix.length = buf.length) :
    (buf.setSlice! 20 suffix.val).val = buf.val.take 20 ++ suffix.val := by
  rw [Slice.setSlice!_val]
  have size : 20 + suffix.val.length = buf.val.length := sameLength
  have used : min suffix.val.length (buf.val.length - 20) = suffix.val.length := by omega
  simp only [List.setSlice!, used, List.take_length, size, List.drop_length, List.append_nil]

private theorem whole_prefix (buf : Slice U8) (total : Usize) (full : buf.len = total) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) buf
      { «end» := total } = ok (buf, fun frame => buf.setSlice! 0 frame.val) := by
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  have size : total.val = buf.val.length := congrArg UScalar.val full.symm
  rw [ite_eq_left (le_of_eq size)]
  congr 1
  apply Prod.ext
  · apply Slice.ext
    simp [List.slice, size]
  · rfl

private theorem whole_writeback (buf frame : Slice U8) (full : frame.length = buf.length) :
    buf.setSlice! 0 frame.val = frame := by
  apply Slice.ext
  rw [Slice.setSlice!_val]
  have size : frame.val.length = buf.val.length := full
  simp [List.setSlice!, size]

/-- The selected routed UDP egress step serializes the exact datagram to the
peer into the actual device's transmit slice and hands the resulting IPv4
frame to the device. It consumes exactly the first row's queued entry. -/
theorem routed_loopback_udp_step_sent
    (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (stamp : time.Instant)
    (a b : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8) (len total : Usize)
    (hop : U32) (ready : RoutedHostReady s.stack.ip.host hop)
    (plan : tx.Stack.prepare_udp_ip mem s.stack ss.udp.udp =
      ok (.Emit ⟨20#usize, total, (routedUdpHeader len).requested⟩,
        { s.stack with turn := .Second }, { ss.udp.udp with chosen := 0#usize }))
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (src : resolved m.local ss.udp.udp.source4 ss.udp.udp.source6 =
      ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)))
    (srcPort : U16) (held : m.entry = .Outbound srcPort .Held 0#u8 none .Want)
    (remote : m.remote = .V4 routedPeerOctets)
    (length : len.val = 8 + m.len.val) (fits : len.val ≤ 1480) (frameSize : total.val = 20 + len.val) :
    ∃ (next : iface.InterfaceOf R0 MB0) (out : AppVecSockets) (a' : Row) (frame : Slice U8) (packet : Ipv4Datagram),
      iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, out) ∧
      out.udp.udp.rows.slice.val = [a', b] ∧ a'.tx.len = 0#usize ∧ a'.rx = a.rx ∧ a' = { a with tx := a'.tx } ∧
      out.udp.entries = ss.udp.entries ∧ out.config_gen = ss.config_gen ∧
      out.udp.udp = { ss.udp.udp with rows := out.udp.udp.rows, chosen := core.num.Usize.MAX, turn := 1#usize } ∧
      next = { s with stack := { s.stack with turn := .First, ip := { s.stack.ip with
          host := { s.stack.ip.host with
            now := max (Machines.callNow s.stack.last_now) s.stack.ip.host.now
            last4 := (0#u32, none)
            last4_until := core.num.U64.MAX } } } } ∧ frame.len = total ∧
      Ipv4Encodes packet (octs frame.val) ∧ packet.header.ihl.toNat = 5 ∧
      packet.header.totalLength.toNat = total.val ∧ packet.header.df = true ∧
      packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
      packet.header.ttl.toNat = 64 ∧ packet.header.protocol.toNat = PROTOCOL.val ∧
      packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      packet.header.dst.toNat = routedPeer4.val ∧
      packet.payload = octs (frame.val.drop 20) ∧
      (frame.val.drop 20).drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := routedUdpAddresses }
        ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ packet.payload := by
  obtain ⟨buf, put, given, givenLen, send⟩ := bare_ip_loopback_transmit stamp total
  have lent := lent_exact_grant (driver := bareIpLoopbackDevice) ⟨[], none⟩ stamp total buf put given givenLen
  have enough : total.val ≤ buf.length := le_of_eq (congrArg UScalar.val givenLen.symm)
  have headerFits : (20#usize : Usize) ≤ total := by change 20 ≤ total.val; omega
  let range : core.ops.range.Range Usize := ⟨20#usize, total⟩
  obtain ⟨payload, putPayload, window, windowSpec⟩ := range_mut_spec range buf headerFits enough
  have windowRun : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := 20#usize, «end» := total } =
      ok (payload, putPayload) := window
  have room : payload.length = len.val := by
    have exactLength : payload.length = total.val - 20 := windowSpec.length
    omega
  let pre : AppVecUdpState := { ss.udp.udp with chosen := 0#usize }
  obtain ⟨afterUdp, a', udpWire, emit, afterRows, empty, emptyRx, socketFrame, udpFrame, udpSize, udpData, udpEncoded⟩ :=
    routed_loopback_udp_emit pre a b m met pay payload len s.stack.last_now rows rfl view src
      srcPort held remote length room fits
  let mid := putPayload udpWire
  have assembled : mid.val = buf.val.take 20 ++ udpWire.val := by
    change (putPayload udpWire).val = _
    rw [windowSpec.write]
    apply set_suffix
    change 20 + udpWire.length = buf.len.val
    rw [udpSize, givenLen, frameSize]
  have midLength : mid.length = total.val := by
    change mid.val.length = _
    rw [assembled, List.length_append, List.length_take, Nat.min_eq_left (le_trans (by omega) enough)]
    exact (congrArg (20 + ·) udpSize).trans frameSize.symm
  have midBody : mid.val.drop 20 = udpWire.val := by
    rw [assembled]
    apply List.drop_left'
    rw [List.length_take, Nat.min_eq_left (le_trans (by omega) enough)]
  have wrapRoom : 20 ≤ mid.length ∧ mid.length ≤ 65535 := by omega
  obtain ⟨ip', frame, packet, wrap, ipFrame, packetSize, wireData, encoded, ihl, ipLength, df, mf, off, ttl, proto,
    src, dst, packetData⟩ := routed_loopback_ipv4_wrap s.stack.ip hop ready s.stack.last_now len mid wrapRoom
  have frameBody := wireData.trans midBody
  have ipBytes : frame.len = total := UScalar.eq_of_val_eq (packetSize.trans midLength)
  have putFrame : mid.setSlice! 0 frame.val = frame := whole_writeback mid frame packetSize
  let txPlan : tx.IpPlan := ⟨20#usize, total, (routedUdpHeader len).requested⟩
  let stack' : Stack R0 MB0 := { s.stack with ip := ip', turn := .First }
  have serialized : tx.Stack.emit_udp_ip mem { s.stack with turn := .Second } pre txPlan buf =
      ok (stack', afterUdp, frame) := by
    unfold tx.Stack.emit_udp_ip
    simp only [txPlan, headerFits, givenLen, le_refl, decide_true, Bool.and_self, ↓reduceIte]
    apply thenOk windowRun
    apply thenOk emit
    exact thenOk (whole_prefix mid total (UScalar.eq_of_val_eq midLength))
      (thenOk wrap (congrArg (fun bytes => ok (stack', afterUdp, bytes)) putFrame))
  let txSockets : AppVecSockets := { ss with udp := { ss.udp with udp := pre } }
  let out : AppVecSockets := { ss with udp := { ss.udp with udp := afterUdp } }
  have sent : iface.egress.InterfaceOf.send_udp_ip bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      { s.stack with turn := .Second } txSockets txPlan stamp ⟨[], none⟩ =
      ok (true, stack', out, ⟨[frame], none⟩) :=
    StackEffect.Tx.SendUdpIp.run (.sent lent serialized (send frame))
  have delivered : packet.payload = octs (frame.val.drop 20) := by rw [packetData, wireData]
  refine ⟨{ s with stack := stack' }, out, a', frame, packet, ?_, afterRows, empty, emptyRx, socketFrame, rfl, rfl, udpFrame, ?_,
    ipBytes, encoded, ihl, ipLength.trans midLength, df, mf, off, ttl, proto, src, dst, delivered, ?_, ?_⟩
  · unfold iface.egress.InterfaceOf.udp_step
    exact thenOk plan (thenOk sent rfl)
  · simp only [stack' , ipFrame]
  · rw [frameBody]
    exact udpData
  · rw [delivered, frameBody]
    exact udpEncoded

#print axioms routed_loopback_udp_step_sent

/-- The actual scheduler on the routed loopback: the lower drain moves the IP
clock, the idle TCP turn finds nothing, one UDP datagram goes out, and the
loop stops after the next UDP prepare reports an empty send queue. -/
theorem routed_loopback_egress_sends_one (s next : iface.InterfaceOf R0 MB0) (r0 r1 : fictionet_layer_ip.routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (last : next.stack.lookups = .Last)
    (ss sent : AppVecSockets) (stamp : time.Instant) (frame : Slice U8)
    (tcpIdle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64)
    (input : ss.tcp.input = true) (noError : ss.udp.udp.send_error = none)
    (waiting : sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true)
    (send : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      (routedPolled s) stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, sent))
    (empty : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      next stamp ⟨[frame], none⟩ sent = ok (.Nothing, next, ⟨[frame], none⟩, sent))
    (rests : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake (vecUdpMemory .Off) sent.udp.udp =
      ok core.num.U64.MAX) :
    iface.egress.InterfaceOf.egress_loop true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      s stamp ⟨[], none⟩ ss false false = ok (true, next, ⟨[frame], none⟩,
        { sent with tcp := { ss.tcp with now := s.stack.last_now, input := false, touched := true } }) := by
  let polled := routedPolled s
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := polled.stack.last_now } }
  let tcpAfter := { clocked.tcp with input := false, touched := true }
  have dueBefore : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory ss.tcp s.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, due]
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp polled.stack.last_now =
      ok true :=
    dueBefore
  have idleStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      polled stamp ⟨[], none⟩ clocked = ok (.Nothing, polled, ⟨[], none⟩, clocked) := by
    exact tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
      (udpMem := udpMemory) true polled clocked stamp ⟨[], none⟩ clocked.tcp.host
      (tcpIdle.prepare polled.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := by
    have started : clocked.tcp.input = true := input
    simp [sockets.tcp.TcpSockets.egress_done, started, tcpAfter]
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
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true false false bareIpLoopbackDevice
      vecTcpSocketsMemory udpMemory polled stamp ⟨[], none⟩ ss false =
      ok ((true, false), next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }) := by
    have readTime : Stack.impl.last_now polled.stack = ok polled.stack.last_now := StackEffect.last_now_eq _
    have exactTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        polled stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, true) false =
        ok (.Nothing, next, ⟨[frame], none⟩, { sent with tcp := tcpAfter }, true) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    simp [readTime, dueAtClock, clocked, noError, waiting, exactTurn,
      StackEffect.quiet_last (set := { sent with tcp := tcpAfter }) last
      (StackEffect.goesOn_later (udp := udpMemory)
        (udp_step_sent_owes_nothing send ready.icmpEmpty ready.noNotices) rests (by decide))]
  have readTime : Stack.impl.last_now s.stack = ok s.stack.last_now := StackEffect.last_now_eq _
  have drain := routed_loopback_lower_drain s r0 r1 ready stamp ⟨[], none⟩ false
  simp [iface.egress.InterfaceOf.egress_loop, iface.egress.InterfaceOf.egress_with_udp,
    iface.egress.InterfaceOf.egress_for_queues, iface.egress.InterfaceOf.egress_until_blocked,
    readTime, dueBefore, drain, scheduled, tcpAfter, clocked, polled]

#print axioms routed_loopback_egress_sends_one

end StackGlue.Poll
