import StackProofs.Top.Glue.PollRoutedLoopbackFirstPoll

/-! # Routed bare-IP loopback: first poll and native next hops

After the actual builder, configure and first poll of the routed loopback
(`PollRoutedLoopbackFirstPoll`), on the returned interface the native
`routes.lookup4` and `Host.next_hop4_for_at` pick, for the peer
`198.51.100.7`: the later `/25` row over the earlier `/24` row; between two
equal `/24` rows, the earlier one, in both orders; and for `198.51.101.7`,
outside both rows, the default gateway. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem ipPrepare prepare_ip_empty)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- The routed loopback's actual builder, configure and first poll, for any
two installed IPv4 rows. -/
theorem routed_loopback_builder_first_poll (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu fresh configured ss out := by
  obtain ⟨fresh, configured, ss, out, run, _⟩ :=
    routed_first_poll_ready r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
  exact ⟨fresh, configured, ss, out, run⟩

#print axioms routed_loopback_builder_first_poll

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem routed_example (r0 r1 : routes.Route4) (hop : U32) (nonzero : hop ≠ 0#u32)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin)
    (order : ∀ now : Nat, now < 18446744073709551615 →
      OrderedRoute4Match [r0, r1] routedPeer4.bv now (some hop))
    (chosen : hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some hop) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some hop)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu fresh configured ss out ∧
      RoutedHops [r0, r1] hop (routedPolled configured).stack.ip.host := by
  obtain ⟨fresh, configured, ss, out, run, ready, _⟩ :=
    routed_first_poll_ready r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
  have early := routed_loopback_now_lt configured
  obtain ⟨peerLookup, peerNext⟩ := routed_loopback_next_hop r0 r1 configured ready routedPeer4 _ (order _ early)
  obtain ⟨_, offNext⟩ := routed_loopback_next_hop r0 r1 configured ready routedOffTable4 _
    (routed_off_table r0 r1 _ which0 which1)
  refine ⟨fresh, configured, ss, out, run, order _ early, peerLookup, ?_, ?_, nonzero⟩
  · rw [peerNext, chosen]
  · rw [offNext, routed_default_hop]

end Hops

/-- Overlapping rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/25 via
203.0.113.2]`: after the actual builder, configure and first poll, the native
lookup and next hop for `198.51.100.7` take the later `/25` row. -/
theorem routed_loopback_overlap_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowWide routedRowNarrow sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowWide, routedRowNarrow] routedHopNarrow (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) routed_overlap_order
    (routed_static_hop _ (Or.inr (Or.inl rfl))) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu

/-- Equal-prefix rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/24 via
203.0.113.3]`: the earlier row wins. -/
theorem routed_loopback_tie_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowWide routedRowTwin sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowWide, routedRowTwin] routedHopWide (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) routed_tie_order
    (routed_static_hop _ (Or.inl rfl)) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu

/-- The same equal-prefix rows in the reverse order: the earlier row, now
`203.0.113.3`, wins. -/
theorem routed_loopback_tie_reversed_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowTwin routedRowWide sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowTwin, routedRowWide] routedHopTwin (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inr (Or.inr rfl)) (Or.inl rfl) routed_tie_reversed_order
    (routed_static_hop _ (Or.inr (Or.inr rfl))) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu

#print axioms routed_loopback_overlap_example
#print axioms routed_loopback_tie_example
#print axioms routed_loopback_tie_reversed_example

end StackGlue.Poll
