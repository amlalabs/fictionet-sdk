import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryUdp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryRouted
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent

/-! # An ordinary UDP send by the public Ethernet step, next to queued wildcards

Native `udp_step` answered `.Sent` on Ethernet, and no tracked wildcard is first
in the row UDP chose. The UDP table, the IP history and the frame all come from
that one run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The ordinary datagram is the payload of the IP packet, and that packet is in
the frame the device sent: the Ethernet header, the packet, zeros up to 60
octets, and the rest of the lent buffer as it was. -/
theorem coldWildcardMany_udp_step_ethernet_ordinary_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {cfg₀ : UdpLayerSim.Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {li : List IpNativeRoutedEv} {hi : List IpEv}
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set.udp.udp l h
      tracked refusal wcLog)
    (sendFacts : facts₀.sendFacts = sendFactsOf cfg₀)
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip li hi)
    (fresh : Last6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (ordinary : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) → coldWildcardAt tracked prepared.chosen 0 = false) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ (v : EthernetUdpValues D UM U P Rows Addr) (w : ColdWildcardOrdinaryValues) (es : List IpNativeRoutedEv),
      EthernetUdpSent driver udp s s' ts dev dev' set set' v ∧ refusal = none ∧
      ColdWildcardOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set.udp.udp
        v.prepared set'.udp.udp l h tracked wcLog v.unit v.slices.wire w ∧
      v.slices.ipWire.length = v.header.len.val + (8 + w.packet.request.data.length) ∧
      v.slices.ipWire.val.drop v.header.len.val = v.slices.wire.val ∧
      (s.stack.link.medium = .Ethernet →
        v.frame.val = v.mac.val ++ s'.stack.link.address.val ++
          (core.num.U16.to_be_bytes (ethernetKind v.header.requested.next_hop)).val ++
          v.slices.ipWire.val ++ List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8 ++
          v.buf.val.drop v.plan.frame_len.val) ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'.stack.ip (li ++ es)
        (hi ++ [.above (.unit v.unit.requested v.slices.wire.val),
          .down (.unit v.header.requested v.slices.ipWire.val)]) ∧
      r.At (r.clock li s.stack.last_now) es ∧
      OnTime r li es (r.clock li s.stack.last_now) (r.clock li s.stack.last_now) := by
  intro r
  obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
  have written := sent.written
  have bodySize : v.slices.body.length = v.unit.len.val := by
    rw [written.bodyLength, sent.payloadRange]; omega
  obtain ⟨none_, w, send⟩ := coldWildcard_ordinary_sent_of_runs storage rel sendFacts sent.prepare
    (ordinary _ _ sent.prepare) bodySize written.udp
  have wireSize : v.slices.wire.val.length = v.unit.len.val := written.wireLength.trans bodySize
  have unitSend : UnitSend v.unit.requested v.slices.wire.val w.sent := send.down
  have asked : v.unit.requested.payload.val = v.unit.len.val := unitSend.length.trans wireSize
  have packetSize : v.slices.packet.length = v.header.len.val + v.unit.len.val := by
    rw [written.packetLength, sent.payloadRange, sent.headerRange]; omega
  have payload : v.slices.packet.val.drop v.header.len.val = v.slices.wire.val := by
    have sizes := congrArg List.length written.packet
    change v.slices.packet.val.length = _ at packetSize
    rw [List.length_append] at sizes
    rw [written.packet]
    exact List.drop_left' (by omega)
  have request : v.plan.ip_request = v.unit.requested := by rw [sent.plan]
  have ranIp := written.ip
  rw [request] at ranIp
  obtain ⟨_, suffix, es, reached, timed, ordered⟩ := ip_wrap_routed_of_run live fresh admitted sent.ipHeader
    (by rw [packetSize, asked]) payload ranIp
  exact ⟨v, w, es, sent, none_, send, by rw [written.ipLength, packetSize, send.selected.len], suffix,
    fun medium => (sent.frame_octets medium).2.1, reached, timed, ordered⟩

#print axioms coldWildcardMany_udp_step_ethernet_ordinary_of_run

end StackGlue.Poll
