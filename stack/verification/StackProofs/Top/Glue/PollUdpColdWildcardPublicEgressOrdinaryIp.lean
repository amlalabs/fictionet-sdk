import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryUdp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryRouted

/-! # An ordinary UDP send by the public bare-IP step, next to queued wildcards

Native `udp_step` answered `.Sent` on bare IP, and no tracked wildcard is first
in the row UDP chose. The UDP table, the IP history and the device's octets all
come from that one run. -/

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

/-- The ordinary datagram is the payload of the IP packet, and `IpUdpSent.frame`
puts that packet at the front of the buffer the device sent. -/
theorem coldWildcardMany_udp_step_ip_ordinary_of_run (driver : device.Device D)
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
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (ordinary : ∀ unit prepared, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some unit, prepared) → coldWildcardAt tracked prepared.chosen 0 = false) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ (v : IpUdpValues D UM U P Rows Addr) (w : ColdWildcardOrdinaryValues) (es : List IpNativeRoutedEv),
      IpUdpSent driver udp s s' ts dev dev' set set' v ∧ refusal = none ∧
      ColdWildcardOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst cfg₀ facts₀ n set.udp.udp
        v.prepared set'.udp.udp l h tracked wcLog v.unit v.wire w ∧
      v.ipWire.length = v.header.len.val + (8 + w.packet.request.data.length) ∧
      v.ipWire.val.drop v.header.len.val = v.wire.val ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'.stack.ip (li ++ es)
        (hi ++ [.above (.unit v.unit.requested v.wire.val),
          .down (.unit v.header.requested v.ipWire.val)]) ∧
      r.At (r.clock li s.stack.last_now) es ∧
      OnTime r li es (r.clock li s.stack.last_now) (r.clock li s.stack.last_now) := by
  intro r
  obtain ⟨v, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step
  obtain ⟨none_, w, send⟩ := coldWildcard_ordinary_sent_of_runs storage rel sendFacts sent.prepare
    (ordinary _ _ sent.prepare) sent.bodyLength sent.emit
  obtain ⟨_, _, requested⟩ := IpLayerPads.header_shape (ipMem R MB) s.stack.ip _ _ sent.ipHeader
  have request : UnitSend v.unit.requested v.wire.val w.sent := send.down
  have asked : v.unit.requested.payload.val = v.unit.len.val := request.length.trans sent.wireLength
  have packetSize : v.packet.length = v.header.len.val + v.unit.len.val := by
    rw [← sent.size, ← sent.ipLength]; exact (ip_wrap_length sent.ip).symm
  have payload : v.packet.val.drop v.header.len.val = v.wire.val := by
    have room : v.total.val ≤ v.buf.val.length := sent.room
    have size := sent.size
    rw [sent.packet]
    exact List.drop_left' (by rw [List.length_take]; omega)
  obtain ⟨_, suffix, es, reached, timed, ordered⟩ := ip_wrap_routed_of_run live fresh admitted sent.ipHeader
    (by rw [packetSize, asked]) payload sent.ip
  exact ⟨v, w, es, sent, none_, send, by rw [sent.ipLength, sent.size, send.selected.len], suffix, reached,
    timed, ordered⟩

#print axioms coldWildcardMany_udp_step_ip_ordinary_of_run

end StackGlue.Poll
