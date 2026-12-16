import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerIp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetSent
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerNetwork
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerLink
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerStation
import StackProofs.Top.Glue.PollLinkDeviceFramesSend

/-! # The lower state and the device after one native TCP step that sent

From the literal run of `tcp_step`: Link's relation, IP's relation with the
route lookup of this segment, the deadline and clocks the next call starts
from, and the one device write with its exact octets. On bare IP the packet
goes straight to the device and Link keeps its state and history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip
open IpLayerWire IpLayerTop Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}

/-- The one write of a frame the device had room for. -/
private theorem sent_device_trace {driver : device.Device D} {ts : time.Instant} {dev dev' : D}
    {len : Usize} {buf emitted frame : Slice U8} {back : Option (Slice U8) → D}
    (transmit : driver.transmit dev ts len = ok (some buf, back)) (room : len.val ≤ buf.length)
    (length : emitted.length = len.val) (wrote : frame.val = emitted.val ++ buf.val.drop len.val)
    (send : driver.send (back (some frame)) = ok dev') :
    TxGrantTrace driver ts dev [⟨dev, len, buf, emitted, frame, dev'⟩] dev' := by
  have enough : len ≤ buf.len := by
    change len.val ≤ buf.len.val
    rw [Slice.len_val]; exact room
  have writeback : frame = grantWriteback buf emitted := by
    apply Slice.ext
    rw [grantWriteback_val (by rw [length]; exact room), length]
    exact wrote
  exact .sent transmit enough (UScalar.eq_of_val_eq length) writeback send (.nil _)

/-- What crossed Link for one TCP segment on Ethernet. -/
abbrev EthernetTcpValues.linkHistory (v : EthernetTcpValues D TM B G C O) : List PollLinkEv :=
  [.above (.unit v.header.requested v.slices.ipWire.val),
    .down (.unit () (v.frame.val.take v.plan.frame_len.val))]

/-- The lower state `final` after the sent step `v` from `start`. -/
structure EthernetTcpLowerReturn {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) (start final : Stack R MB) (v : EthernetTcpValues D TM B G C O)
    (linkLog : List E) (linkHistory : List PollLinkEv) (linkEvents : List E) : Prop where
  /-- Link took the IP packet and handed down the frame: the first `frame_len`
  octets of the buffer, however long the buffer is. -/
  link : pack.Rel₁ final.link (linkLog ++ linkEvents) (linkHistory ++ v.linkHistory)
  linkAt : pack.r₁.At (pack.r₁.clock linkLog start.last_now) linkEvents
  linkOnTime : OnTime pack.r₁ linkLog linkEvents
    (pack.r₁.clock linkLog start.last_now) (pack.r₁.clock linkLog start.last_now)
  medium : final.link.medium = .Ethernet
  coherent : LinkLayerArp.LinkCoherent final.link
  address : final.link.address = start.link.address
  /-- The literal writeback. UDP has the next turn. -/
  settled : Stack.sync_link_due { start with link := final.link, ip := final.ip, turn := .Second } = ok final
  linkDue : final.link_due.val = min final.link.due.val final.link.arp_due.val
  lastNow : final.last_now = start.last_now

/-- Link and the deadline after any sent Ethernet step. -/
theorem EthernetTcpSent.lower_return {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetTcpValues D TM B G C O}
    (sent : EthernetTcpSent driver tcp s s' ts dev dev' set set' v)
    {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ s.stack.link linkLog linkHistory)
    (medium : s.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent s.stack.link)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val) :
    ∃ linkEvents, EthernetTcpLowerReturn pack s.stack s'.stack v linkLog linkHistory linkEvents := by
  have payload := sent.payload
  have w := sent.written
  have planned := link_send_to_only_neighbour_hint sent.sendTo
  obtain ⟨keptMedium, _, keptAddress⟩ := link_wrap_resolved_keeps_station w.link
  have linkRequest : v.plan.link_request = v.header.requested := by rw [sent.plan]
  have macEq : v.plan.mac = v.mac := by rw [sent.plan]
  have wrapLink := w.link
  rw [linkRequest, macEq] at wrapLink
  have head := sent.headerRange
  have range := sent.payloadRange
  have least := sent.minimum
  obtain ⟨framedLength, behind⟩ := w.behind (by omega)
  obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s.stack.ip v.unit.requested v.header sent.ipHeader
  obtain ⟨events, live, timed, ordered, cohered⟩ := pack.send_to_wrap_resolved link medium coherent
    sent.sendTo (by omega) (by omega) wrapLink
  have wireLength : v.slices.linkWire.val.length = v.plan.total.val := w.linkLength
  have frame : pad 60 v.slices.linkWire.val = v.frame.val.take v.plan.frame_len.val := by
    rw [w.out, List.take_left' (by
      rw [List.length_append, List.length_replicate, wireLength]; omega)]
    unfold pad
    rw [wireLength]
    congr 2
    omega
  rw [behind, frame] at live
  have dueAfter : s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val := by
    have written := congrArg (fun st : Stack R MB => st.link_due) w.stack
    change s'.stack.link_due = linkDueAfter v.plan.link_request.next_hop s.stack.link_due s'.stack.link at written
    rw [written, linkRequest]
    cases hop : v.header.requested.next_hop with
    | V4 a =>
      obtain ⟨same, sameArp⟩ := wrap_resolved_v4_keeps_due hop wrapLink
      obtain ⟨first, firstArp⟩ := send_to_keeps_due sent.sendTo
      change s.stack.link_due.val = _
      rw [same, sameArp, due]
      change _ = min v.link.due.val v.link.arp_due.val
      rw [first, firstArp]
    | V6 a =>
      unfold linkDueAfter
      dsimp only
      split
      · rename_i lt; exact (min_eq_left (Nat.le_of_lt lt)).symm
      · rename_i ge; exact (min_eq_right (Nat.le_of_not_lt ge)).symm
  have wholeStack : s'.stack = { s.stack with
      link := s'.stack.link, ip := s'.stack.ip, turn := .Second, link_due := s'.stack.link_due } := by
    have dueEq : s'.stack.link_due = linkDueAfter v.plan.link_request.next_hop s.stack.link_due s'.stack.link :=
      congrArg (fun st : Stack R MB => st.link_due) w.stack
    rw [dueEq]
    exact w.stack
  have lastNow : s'.stack.last_now = s.stack.last_now := by
    rw [wholeStack]
  exact ⟨events, {
    link := live, linkAt := timed, linkOnTime := ordered
    medium := by rw [keptMedium]; change v.link.medium = _; rw [planned]; exact medium
    coherent := cohered
    address := by rw [keptAddress]; change v.link.address = _; rw [planned]
    settled := by
      rw [StackEffect.sync_link_due_eq]
      conv_rhs => rw [wholeStack]
      dsimp only
      split
      · rename_i lt
        have : s'.stack.link_due = s'.stack.link.due :=
          UScalar.eq_of_val_eq (dueAfter.trans (min_eq_left (Nat.le_of_lt lt)))
        rw [this]
      · rename_i ge
        have : s'.stack.link_due = s'.stack.link.arp_due :=
          UScalar.eq_of_val_eq (dueAfter.trans (min_eq_right (Nat.le_of_not_lt ge)))
        rw [this]
    linkDue := dueAfter
    lastNow }⟩

theorem tcp_step_ethernet_sent_lower_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {linkBase : StackDriven.LinkState} {mtu : U32} (pack : LinkBundlePack linkBase mtu E)
    {ll : List E} {lh : List PollLinkEv}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {li : List IpNativeRoutedEv} {hi : List IpEv}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set = ok (.Sent, s', dev', set'))
    (link : pack.Rel₁ s.stack.link ll lh)
    (medium : s.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent s.stack.link)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip li hi)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ (v : EthernetTcpValues D TM B G C O) (linkEvents : List E) (event age : IpNativeRoutedEv)
      (op : GrantFrameOp D),
      EthernetTcpSent driver tcp s s' ts dev dev' set set' v ∧
      EthernetTcpLowerReturn pack s.stack s'.stack v ll lh linkEvents ∧
      TransportIpReturn c₀ e4₀ g4 g6 six₀ ctor s.stack.ip s'.stack.ip s.stack.last_now v.unit.requested
        v.header v.slices.wire.val v.slices.ipWire.val li hi event age ∧
      IpLast6FreshAtPollClock s'.stack ∧
      op = ⟨dev, v.plan.frame_len, v.buf, op.emitted, v.frame, dev'⟩ ∧
      op.emitted.val = v.frame.val.take v.plan.frame_len.val ∧
      LinkDeviceTransmitTrace driver ts dev dev' v.linkHistory [.throughLink op] := by
  obtain ⟨v, sent⟩ := tcp_step_ethernet_sent_of_run driver tcp udp medium step
  obtain ⟨linkEvents, lower⟩ := sent.lower_return pack link medium coherent due
  have w := sent.written
  have range := sent.payloadRange
  have head := sent.headerRange
  have least := sent.minimum
  have payload := sent.payload
  have wrapIp := w.ip
  rw [show v.plan.ip_request = v.unit.requested by rw [sent.plan]] at wrapIp
  have opened : ((v.buf.val.take v.plan.hdr_len.val).drop 14).length = v.header.len.val := by
    have room : v.plan.frame_len.val ≤ v.buf.val.length := sent.room
    rw [List.length_drop, List.length_take]; omega
  obtain ⟨fresh, ahead⟩ := cache.fresh_and_ahead
  obtain ⟨event, age, network⟩ := transport_ip_return_of_run (data := v.slices.wire) live fresh
    admitted ahead sent.ipHeader (by rw [w.packetLength]; omega) (by rw [w.packet]; exact List.drop_left' opened) wrapIp
  let bytes := v.slices.linkWire.val ++ List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8
  have size : bytes.length = v.plan.frame_len.val := by
    have wireLength : v.slices.linkWire.val.length = v.plan.total.val := w.linkLength
    simp only [bytes, List.length_append, List.length_replicate, wireLength]; omega
  let emitted := Slice.from bytes (by rw [size]; scalar_tac)
  have emittedVal : emitted.val = bytes := by simp only [emitted, Slice.from_val]
  have emittedLength : emitted.length = v.plan.frame_len.val := by
    change emitted.val.length = _; rw [emittedVal, size]
  have full : v.frame.val = emitted.val ++ v.buf.val.drop v.plan.frame_len.val := by
    rw [emittedVal]; exact w.out
  have front : emitted.val = v.frame.val.take v.plan.frame_len.val := by
    rw [full]; exact (List.take_left' emittedLength).symm
  refine ⟨v, linkEvents, event, age, ⟨dev, v.plan.frame_len, v.buf, emitted, v.frame, dev'⟩, sent, lower, network,
    ipLast6FreshAtPollClock_of_returned (by rw [lower.lastNow]; exact network.clock) network.fresh, rfl, front,
    sent_device_trace sent.transmit sent.room emittedLength full sent.send, ?_⟩
  change [LinkDeviceFrame.transmitted _] = [LinkDeviceFrame.transmitted _]
  rw [front]

theorem tcp_step_ip_sent_lower_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {li : List IpNativeRoutedEv} {hi : List IpEv}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set = ok (.Sent, s', dev', set'))
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip li hi)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ (v : IpTcpValues D TM B G C O) (event age : IpNativeRoutedEv),
      IpTcpSent driver tcp s s' ts dev dev' set set' v ∧
      s'.stack.link = s.stack.link ∧ s'.stack.link_due = s.stack.link_due ∧
      s'.stack.last_now = s.stack.last_now ∧
      TransportIpReturn c₀ e4₀ g4 g6 six₀ ctor s.stack.ip s'.stack.ip s.stack.last_now v.unit.requested
        v.header v.wire.val v.ipWire.val li hi event age ∧
      IpLast6FreshAtPollClock s'.stack ∧
      LinkDeviceTransmitTrace driver ts dev dev' [] [.fromIp ⟨dev, v.total, v.buf, v.ipWire, v.frame, dev'⟩] := by
  obtain ⟨v, sent⟩ := tcp_step_ip_sent_of_run driver tcp udp step
  have size := sent.size
  have opened : (v.buf.val.take v.header.len.val).length = v.header.len.val := by
    have room : v.total.val ≤ v.buf.val.length := sent.room
    rw [List.length_take]; omega
  have packetLength : v.packet.length = v.header.len.val + v.unit.len.val := by
    rw [← sent.size, ← sent.ipLength]; exact (ip_wrap_length sent.ip).symm
  obtain ⟨fresh, ahead⟩ := cache.fresh_and_ahead
  obtain ⟨event, age, network⟩ := transport_ip_return_of_run (data := v.wire) live fresh
    admitted ahead sent.ipHeader (by rw [packetLength, sent.payload]) (by rw [sent.packet]; exact List.drop_left' opened) sent.ip
  have stack := congrArg (fun i : iface.InterfaceOf R MB => i.stack) sent.interface
  have lastNow : s'.stack.last_now = s.stack.last_now := by rw [stack]
  exact ⟨v, event, age, sent, by rw [stack], by rw [stack], lastNow, network,
    ipLast6FreshAtPollClock_of_returned (by rw [lastNow]; exact network.clock) network.fresh,
    sent_device_trace sent.transmit sent.room sent.ipLength sent.frame sent.send, rfl⟩

#print axioms EthernetTcpSent.lower_return
#print axioms tcp_step_ethernet_sent_lower_of_run
#print axioms tcp_step_ip_sent_lower_of_run

end StackGlue.Poll
