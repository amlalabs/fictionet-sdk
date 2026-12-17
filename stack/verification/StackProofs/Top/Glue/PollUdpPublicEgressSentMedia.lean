import StackProofs.Top.Glue.PollNativeUdpTransportDeviceRoute
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerNetwork
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState

/-! # The lower layers and the device after a UDP step that sent

On bare IP the packet goes straight to the device. On Ethernet it goes through
Link. Either way IP's history gains the send of this request and the clock IP
read back, and the device gets one write. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link (Link)
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- The native writes of a UDP step that sent. After the medium it names the SEND
UDP prepared, the UDP state `prepare` left, the datagram, IP's header, the IP
packet, what crossed Link, and the write the device got. -/
inductive UdpPublicSentMedia (driver : device.Device D) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D) (set set' : Sockets) : Bool →
    layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) → UdpState → Slice U8 →
    layer.Header (fictionet_interface_packets.Frame U32) → Slice U8 → List PollLinkEv →
    DeviceTransmitFrame D → Prop
  | bareIp {v : IpUdpValues D UM U P Rows Addr} (sent : IpUdpSent driver udp s s' ts dev dev' set set' v) :
      UdpPublicSentMedia driver udp s s' ts dev dev' set set' true v.unit v.prepared v.wire v.header v.ipWire
        [] (.fromIp ⟨dev, v.total, v.buf, v.ipWire, v.frame, dev'⟩)
  /-- `emitted` is the frame: the address Link has for the next hop, the
  interface's own, the IP packet, and zeros up to 60 octets. -/
  | ethernet {v : EthernetUdpValues D UM U P Rows Addr} {emitted : Slice U8}
      (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
      (resolved : Link.destination_for_send linkMem s.stack.link v.header.requested.next_hop =
        ok (some v.mac, v.link))
      (octets : emitted.val = v.mac.val ++ s.stack.link.address.val ++
        (core.num.U16.to_be_bytes (ethernetKind v.header.requested.next_hop)).val ++ v.slices.ipWire.val ++
        List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8) :
      UdpPublicSentMedia driver udp s s' ts dev dev' set set' false v.unit v.prepared v.slices.wire v.header
        v.slices.ipWire
        [.above (.unit v.header.requested v.slices.ipWire.val), .down (.unit () emitted.val)]
        (.throughLink ⟨dev, v.plan.frame_len, v.buf, emitted, v.frame, dev'⟩)

variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}

/-- What a step that sent left below UDP. -/
structure UdpPublicSentLower (driver : device.Device D) (ts : time.Instant) (isIp : Bool)
    (pack : LinkBundlePack linkBase mtu E) (cfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128) (six : Whole.Six)
    (ctor : Whole.State → Prop) (start final : Stack R MB) (dev dev' : D)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8)
    (header : layer.Header (fictionet_interface_packets.Frame U32)) (packet : Slice U8)
    (linkEvents : List E) (linkCrossed : List PollLinkEv) (event age : IpNativeRoutedEv)
    (write : DeviceTransmitFrame D) : Prop where
  /-- IP routed this very request. `event` is that send, and `age` the clock IP
  read back. -/
  network : TransportIpReturn cfg e4 g4 g6 six ctor start.ip final.ip start.last_now unit.requested header
    wire.val packet.val il ih event age
  /-- Link's and IP's histories gained exactly what crossed, at the poll clock,
  and the next native step may start here. TCP has the next turn. -/
  lower : ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor { start with turn := .First } final ll lh il ih
    linkEvents linkCrossed [event, age]
    [.above (.unit unit.requested wire.val), .down (.unit header.requested packet.val)]
  cache : IpLast6FreshAtPollClock final
  /-- On Ethernet the returned Link can resolve the next send the same way. -/
  station : isIp = false → final.link.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent final.link ∧
    final.link.address = start.link.address
  /-- A bare-IP packet does not pass Link. -/
  bare : isIp = true → final.link = start.link ∧ final.link_due = start.link_due ∧ linkEvents = []
  device : LinkDeviceTransmitTrace driver ts dev dev' linkCrossed [write]
  /-- The frame, then the rest of the lent buffer as it was. -/
  written : write.operation.writtenBuf.val =
    write.operation.emitted.val ++ write.operation.grantBuf.val.drop write.operation.len.val

/-- The lower layers after any UDP datagram whose SEND names its own length. -/
theorem ColdWildcardResolvingOrdinaryMedia.public_lower {isIp : Bool} {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s s' : iface.InterfaceOf R MB} {ts : time.Instant}
    {dev dev' : D} {set set' : Sockets}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {ready : UdpState} {wire : Slice U8}
    (media : ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' isIp unit ready wire)
    (payload : unit.requested.payload.val = unit.len.val)
    {pack : LinkBundlePack linkBase mtu E} {cfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128} {six : Whole.Six}
    {ctor : Whole.State → Prop}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s.stack ll lh il ih)
    (cache : IpLast6FreshAtPollClock s.stack) (start : LowerStackReady s.stack) (final : LowerStackReady s'.stack)
    (station : isIp = false → s.stack.link.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent s.stack.link) :
    ∃ header packet linkEvents linkCrossed event age write,
      UdpPublicSentMedia driver udp s s' ts dev dev' set set' isIp unit ready wire header packet linkCrossed write ∧
      UdpPublicSentLower driver ts isIp pack cfg e4 g4 g6 six ctor s.stack s'.stack dev dev' ll lh il ih
        unit wire header packet linkEvents linkCrossed event age write := by
  obtain ⟨fresh, ahead⟩ := cache.fresh_and_ahead
  have ipClock := live.ip.clock live.clock
  cases media with
  | @bareIp v sent =>
    have size := sent.size
    have opened : (v.buf.val.take v.header.len.val).length = v.header.len.val := by
      have room : v.total.val ≤ v.buf.val.length := sent.room
      rw [List.length_take]; omega
    have packetLength : v.packet.length = v.header.len.val + v.unit.len.val := by
      rw [← sent.size, ← sent.ipLength]; exact (ip_wrap_length sent.ip).symm
    obtain ⟨event, age, network⟩ := transport_ip_return_of_run (data := v.wire) live.ip fresh live.clock ahead
      sent.ipHeader (by rw [packetLength, payload]) (by rw [sent.packet]; exact List.drop_left' opened) sent.ip
    obtain ⟨_, link, linkRel, device⟩ := sent.transport_device_route payload live.link live.ip fresh live.clock
    have stack : s'.stack = { s.stack with ip := s'.stack.ip, turn := .First } :=
      congrArg (fun i : iface.InterfaceOf R MB => i.stack) sent.interface
    have lastNow : s'.stack.last_now = s.stack.last_now := by rw [stack]
    have ipAt := network.ipAt
    have ipOnTime := network.ipOnTime
    rw [ipClock] at ipAt ipOnTime
    refine ⟨_, _, [], _, event, age, _, .bareIp sent, {
      network
      lower := {
        lower := ⟨by rw [List.append_nil, List.append_nil]; exact linkRel, network.ip,
          by rw [network.clock, lastNow]⟩
        linkAt := fun _ member => by cases member
        linkOnTime := fun due => by rw [List.append_nil]; exact due
        ipAt, ipOnTime
        stack := by rw [stack]
        ready := final }
      cache := ipLast6FreshAtPollClock_of_returned (by rw [lastNow]; exact network.clock) network.fresh
      station := fun ethernet => by cases ethernet
      bare := fun _ => ⟨link, by rw [stack], rfl⟩
      device
      written := sent.frame }⟩
  | @ethernet v sent =>
    obtain ⟨medium, coherent⟩ := station rfl
    obtain ⟨linkEvents, below⟩ := sent.lower_return payload pack live.link medium coherent start.linkDue live.clock
      fun _ _ => ahead
    have w := sent.written
    have range := sent.payloadRange
    have head := sent.headerRange
    have least := sent.minimum
    have wrapIp := w.ip
    rw [show v.plan.ip_request = v.unit.requested by rw [sent.plan]] at wrapIp
    have room : v.plan.frame_len.val ≤ v.buf.val.length := sent.room
    have opened : ((v.buf.val.take v.plan.hdr_len.val).drop 14).length = v.header.len.val := by
      rw [List.length_drop, List.length_take]; omega
    obtain ⟨event, age, network⟩ := transport_ip_return_of_run (data := v.slices.wire) live.ip fresh live.clock
      ahead sent.ipHeader (by rw [w.packetLength]; omega) (by rw [w.packet]; exact List.drop_left' opened) wrapIp
    obtain ⟨_, op, front, _, linkRel, _⟩ := sent.transport_device_route payload live.ip fresh live.clock below
    have octets := sent.frame_octets_start_address medium
    have whole : v.frame.val.length = v.buf.val.length := (sent.frame_octets medium).2.2.1
    have emittedLength : op.emitted.length = v.plan.frame_len.val := by
      change op.emitted.val.length = _
      rw [front, List.length_take]; omega
    have frame : v.frame.val = op.emitted.val ++ v.buf.val.drop v.plan.frame_len.val := by
      have whole := w.out
      rw [whole, List.take_left' (by
        have wireLength : v.slices.linkWire.val.length = v.plan.total.val := w.linkLength
        rw [List.length_append, List.length_replicate, wireLength]; omega)] at front
      rw [front]; exact whole
    have enough : v.plan.frame_len ≤ v.buf.len := by
      change v.plan.frame_len.val ≤ v.buf.len.val
      rw [Slice.len_val]; exact room
    have writeback : v.frame = grantWriteback v.buf op.emitted := by
      apply Slice.ext
      rw [grantWriteback_val (by rw [emittedLength]; exact sent.room), emittedLength]
      exact frame
    have stack : s'.stack = { s.stack with
        link := s'.stack.link, ip := s'.stack.ip, turn := .First, link_due := s'.stack.link_due } := by
      have settled := below.settled
      rw [StackEffect.sync_link_due_eq] at settled
      split at settled <;> rw [← Library.ok_inj settled]
    have ipAt := network.ipAt
    have ipOnTime := network.ipOnTime
    rw [ipClock] at ipAt ipOnTime
    refine ⟨_, _, linkEvents, _, event, age, _,
      .ethernet (emitted := op.emitted) sent (sent.frame_octets medium).1
        (List.append_cancel_right (frame.symm.trans octets)), {
      network
      lower := {
        lower := ⟨linkRel, network.ip, by rw [network.clock, below.lastNow]⟩
        linkAt := below.linkAt, linkOnTime := below.linkOnTime, ipAt, ipOnTime, stack, ready := final }
      cache := ipLast6FreshAtPollClock_of_returned below.clock below.fresh
      station := fun _ => ⟨below.medium, below.coherent, below.address⟩
      bare := fun bare => by cases bare
      device := ⟨.sent sent.transmit enough (UScalar.eq_of_val_eq emittedLength) writeback sent.send (.nil _), rfl⟩
      written := frame }⟩

#print axioms ColdWildcardResolvingOrdinaryMedia.public_lower

end StackGlue.Poll
