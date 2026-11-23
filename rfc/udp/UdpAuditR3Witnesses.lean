import UdpHostSpec
import UdpHostProofs

/-!
# Round-3 RFC Audit Positive and Negative Witnesses (`rfc/udp`)

Concrete positive (valid RFC scenario accepted, proving zero deadlock /
unsatisfiability) and negative (auditor counterexample rejected, proving zero
vacuity) witnesses for the Round-3 UDP audit findings in `rfc/udp/`:
* `R3-C2`: `pmtuBound` link `MMS_S` cap and `Step (.pathMtu)` `.notified`
  recording `n` in `st.pmtus` (RFC 1122 3.3.3, 4.1.4; RFC 1191 3, 6.2, 6.3;
  RFC 8201 5.2).
* `R3-C3`: per-datagram `SendRequest.requireChecksum` override on IPv6
  zero-checksum tunnels (RFC 6936 section 4, item 4).
* `R3-M2`: `SendFits` IPv4 32-bit option padding (RFC 791 3.1) and IPv6
  Routing header overhead (RFC 8200 4; RFC 8085 3.2).
* `R3-M3`: `NotSingleHost` forbidding ICMP errors to IPv4 `{0, <Host-number>}`
  (`0.x.y.z`, RFC 1122 3.2.1.3 (b), 3.2.2).
* `R3-m1`: `QueryAllowed` reflecting `st.pmtus` consistently with `Step`.
* `R3-m2`: `ReceivePort.Overlaps` treating cross-family dual-stack sockets as
  disjoint.

(`R3-C1`, `R3-C4`, `R3-M1`, and `R3-m3` host-level `Facts.Coherent` / `RunStep`
witnesses live in `RfcFormUdpAuditR3Witnesses.lean` in `core/verification/rfc-form/`.)
-/

namespace Udp.Host.AuditR3

open Udp Udp.Host

/-! ## R3-C2: `pmtuBound` cap at `mmsS` and `.notified` preserving `st.pmtus` -/

private def n576 : PathNotice :=
  { source := exHost, destination := exPeer, tos := 0, mtu := 576 }

private def n1000 : PathNotice :=
  { source := exHost, destination := exPeer, tos := 0, mtu := 1000 }

private def n9000 : PathNotice :=
  { source := exHost, destination := exPeer, tos := 0, mtu := 9000 }

private def ip1480 : HostView :=
  { addresses := [exHost],
    services := { getSrcAddr := fun _ _ => some exHost, getMaxSizes := fun _ _ _ => (576, 1480) } }

private def facts1480 : SendFacts :=
  { hostAddresses := [exHost], ownsSourcePort := true, chosenSource := some exHost,
    mmsS := 1480, localFragmentation := true }

private def facts556 : SendFacts :=
  { hostAddresses := [exHost], ownsSourcePort := true, chosenSource := some exHost,
    mmsS := 556, localFragmentation := false }

private def req548 : SendRequest :=
  { srcPort := 1234, source := some exHost, destination := exPeer, dstPort := 53,
    data := List.replicate 548 0, dontFragment := true }

private def req1400 : SendRequest :=
  { srcPort := 1234, source := some exHost, destination := exPeer, dstPort := 53,
    data := List.replicate 1400 0, dontFragment := true }

/-- R3-C2 (Positive): `pmtuBound` caps a 9000-byte `PathNotice` at link
`mmsS = 556`, and a 548-byte UDP payload (556 octets with header) fits and
is allowed to send. -/
theorem r3_c2_pos_pmtu_cap_and_send :
    pmtuBound [n9000] exHost exPeer 0 556 = 556 ∧
    SendFits (({ ports := [], pmtus := [n9000] } : State).effectiveSendFacts facts556 req548) req548 := by
  have hbound : pmtuBound [n9000] exHost exPeer 0 556 = 556 := by decide
  refine ⟨hbound, ?_⟩
  have heff : ({ ports := [], pmtus := [n9000] } : State).effectiveSendFacts facts556 req548 =
      { facts556 with mmsS := 556 } := by
    simp only [State.effectiveSendFacts, sendSource, req548, effectiveDestination, exPeer,
      sendTos, facts556, Option.map_none, Option.getD_none]
    exact congrArg (fun m => { facts556 with mmsS := m }) hbound
  rw [heff]
  simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
    routingHeaderLen, req548, facts556, exPeer, Address.isV4, headerLen, maxLength,
    List.length_replicate, List.length_nil, List.isEmpty_nil, ↓reduceIte, Bool.true_or]
  omega

/-- R3-C2 (Positive): After a postponed `1000`-byte PMTU notice and a
subsequent synchronously `.notified` `576`-byte PMTU decrease, `Step` records
`n576` in `st.pmtus`, `GET_MAXSIZES` answers `556`, and a 1400-byte `DF=1`
send is validly refused with `.doesNotFit`. -/
theorem r3_c2_pos_notified_records_pmtu :
    Step (Message := Unit) { ports := [] } (.pathMtu n1000) (.path .postponed)
      { ports := [], pmtus := [n1000] } ∧
    Step (Message := Unit) { ports := [], pmtus := [n1000] } (.pathMtu n576)
      (.path (.notified n576)) { ports := [], pmtus := [n576, n1000] } ∧
    Step (Message := Unit) { ports := [], pmtus := [n576, n1000] }
      (.query ip1480 (.maxSizes exHost exPeer 0)) (.reply (.maxSizes 576 556))
      { ports := [], pmtus := [n576, n1000] } ∧
    Step (Message := Unit) { ports := [], pmtus := [n576, n1000] }
      (.send facts1480 req1400) (.send (.refused .doesNotFit))
      { ports := [], pmtus := [n576, n1000] } := by
  have hbound : pmtuBound [n576, n1000] exHost exPeer 0 1480 = 556 := by decide
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨⟨rfl, by decide⟩, rfl⟩, ⟨?_, rfl⟩⟩
  have heff : ({ ports := [], pmtus := [n576, n1000] } : State).effectiveSendFacts facts1480 req1400 =
      { facts1480 with mmsS := 556 } := by
    simp only [State.effectiveSendFacts, sendSource, req1400, effectiveDestination, exPeer,
      sendTos, facts1480, Option.map_none, Option.getD_none]
    exact congrArg (fun m => { facts1480 with mmsS := m }) hbound
  rw [heff]
  rintro ⟨-, -, -, h⟩
  have hle := h (Or.inr rfl)
  simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, req1400, facts1480, exPeer,
    Address.isV4, headerLen, List.length_replicate, List.length_nil, List.isEmpty_nil,
    ↓reduceIte, Bool.true_or] at hle
  omega

/-- R3-C2 (Negative 1 — Auditor Counterexample 1): A 9000-byte `PathNotice`
cannot raise effective `mmsS` above link `mmsS = 556`, so a 1400-byte datagram
with `localFragmentation = false` is rejected by `SendFits`. -/
theorem r3_c2_neg_notice_cannot_exceed_mmsS :
    ¬ SendFits (({ ports := [], pmtus := [n9000] } : State).effectiveSendFacts facts556 req1400)
        req1400 := by
  have hbound : pmtuBound [n9000] exHost exPeer 0 556 = 556 := by decide
  have heff : ({ ports := [], pmtus := [n9000] } : State).effectiveSendFacts facts556 req1400 =
      { facts556 with mmsS := 556 } := by
    simp only [State.effectiveSendFacts, sendSource, req1400, effectiveDestination, exPeer,
      sendTos, facts556, Option.map_none, Option.getD_none]
    exact congrArg (fun m => { facts556 with mmsS := m }) hbound
  rw [heff]
  rintro ⟨-, -, -, h⟩
  have hle := h (Or.inl rfl)
  simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, req1400, facts556, exPeer,
    Address.isV4, headerLen, List.length_replicate, List.length_nil, List.isEmpty_nil,
    ↓reduceIte, Bool.true_or] at hle
  omega

/-- R3-C2 (Negative 2 — Auditor Counterexample 2): After `.pathMtu n576` is
handled via `.notified`, returning the stale `1480` in `GET_MAXSIZES` or
sending a 1400-byte `DF=1` datagram is rejected by `Step`. -/
theorem r3_c2_neg_notified_cannot_revert_pmtu :
    ∀ st2, Step (Message := Unit) { ports := [], pmtus := [n1000] } (.pathMtu n576)
        (.path (.notified n576)) st2 →
      (∀ st3, ¬ Step (Message := Unit) st2 (.query ip1480 (.maxSizes exHost exPeer 0))
        (.reply (.maxSizes 576 1480)) st3) ∧
      (∀ o rep st3, ¬ Step (Message := Unit) st2 (.send facts1480 req1400)
        (.send (.sent o rep)) st3) := by
  intro st2 ⟨_, hst2⟩
  subst hst2
  have hbound : pmtuBound [n576, n1000] exHost exPeer 0 1480 = 556 := by decide
  refine ⟨?_, ?_⟩
  · intro st3 ⟨⟨_, hms⟩, _⟩
    simp [effectivePmtuBound, ip1480, hbound] at hms
  · intro o rep st3 ⟨hallow, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfits, _⟩ := hallow
    have heff : ({ ports := [], pmtus := [n576, n1000] } : State).effectiveSendFacts facts1480 req1400 =
        { facts1480 with mmsS := 556 } := by
      simp only [State.effectiveSendFacts, sendSource, req1400, effectiveDestination, exPeer,
        sendTos, facts1480, Option.map_none, Option.getD_none]
      exact congrArg (fun m => { facts1480 with mmsS := m }) hbound
    rw [heff] at hfits
    have hle := hfits.2.2.2 (Or.inr rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, req1400, facts1480, exPeer,
      Address.isV4, headerLen, List.length_replicate, List.length_nil, List.isEmpty_nil,
      ↓reduceIte, Bool.true_or] at hle
    omega

/-! ## R3-C3: RFC 6936 section 4, item 4 per-datagram `requireChecksum` -/

private def vxlanTunnels (mode : TunnelMode) : TunnelPorts :=
  ⟨[⟨mode, 4789, 4789, by decide, by decide, by decide⟩],
    ⟨65535, by decide, by decide, by simp [List.find?]⟩⟩

private def tunnelFacts6 (mode : TunnelMode) : SendFacts :=
  { hostAddresses := [exHost6], ownsSourcePort := true, chosenSource := some exHost6,
    tunnelPorts := vxlanTunnels mode, receiverTunnelPorts := vxlanTunnels mode, mmsS := 1240 }

private def exAddrs6 : IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

private def reqZeroTunnel : SendRequest :=
  { srcPort := 50000, source := some exHost6, destination := exPeer6, dstPort := 4789,
    data := [1, 2, 3], requireChecksum := false }

private def reqKeepalive : SendRequest :=
  { reqZeroTunnel with requireChecksum := true }

/-- R3-C3 (Positive): Over an IPv6 zero-checksum tunnel (port 4789), a normal
datagram (`requireChecksum := false`) may omit the checksum, and a keepalive
datagram (`requireChecksum := true`) is validly sent with a computed checksum. -/
theorem r3_c3_pos_keepalive_computed_checksum (mode : TunnelMode) :
    MayOmitChecksum (sendCtx (tunnelFacts6 mode) reqZeroTunnel exAddrs6) 50000 4789 ∧
    ∃ o rep, SendAllowed (tunnelFacts6 mode) reqKeepalive (.sent o rep) := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, Or.inr ⟨rfl, mode, mode, Or.inr ?_, ?_, rfl⟩⟩
    · simp [sendCtx, tunnelFacts6, TunnelPorts.modeAt, vxlanTunnels]
    · simp [sendCtx, tunnelFacts6, TunnelPorts.modeAt, vxlanTunnels]
  · have hfit : SendFits (tunnelFacts6 mode) reqKeepalive := by
      simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
        routingHeaderLen, tunnelFacts6, reqKeepalive, reqZeroTunnel, exPeer6, Address.isV4,
        headerLen, maxLength, List.length_cons, List.length_nil, List.isEmpty_nil,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
      omega
    have hok : SourceOk (tunnelFacts6 mode) exHost6 :=
      Or.inl ⟨List.mem_cons_self, by decide, by decide⟩
    have hsent := sendVia_allowed (tunnelFacts6 mode) reqKeepalive exHost6 hfit rfl hok rfl
    simp only [sendVia, ipAddrs, reqKeepalive, reqZeroTunnel, exHost6, exPeer6] at hsent
    exact ⟨_, some exHost6, hsent⟩

/-- R3-C3 (Negative — Auditor Counterexample): Over an IPv6 zero-checksum
tunnel (port 4789), when the application sets `req.requireChecksum := true`,
`MayOmitChecksum` is `False` and `SendAllowed` rejects transmitting a zero
UDP checksum. -/
theorem r3_c3_neg_keepalive_zero_checksum_rejected (mode : TunnelMode) :
    ¬ MayOmitChecksum (sendCtx (tunnelFacts6 mode) reqKeepalive exAddrs6) 50000 4789 ∧
    ∀ o rep, o.payload = layout ⟨50000, 4789, [1, 2, 3]⟩ noChecksum →
      ¬ SendAllowed (tunnelFacts6 mode) reqKeepalive (.sent o rep) := by
  refine ⟨(fun h => by cases h.1), ?_⟩
  intro o rep hpay hallow
  obtain ⟨src, _, _, _, _, _, _, _, _, hss, _, _, _, _, addrs, hia, henc⟩ := hallow
  simp only [sendSource, reqKeepalive, reqZeroTunnel] at hss
  cases hss
  simp only [ipAddrs, reqKeepalive, reqZeroTunnel, exHost6, exPeer6] at hia
  cases hia
  obtain ⟨_, _, _, x, hx, hchk⟩ := henc
  rw [hpay] at hx
  rcases hchk with rfl | ⟨_, hmay⟩
  · have hdiff : layout ⟨50000, 4789, [1, 2, 3]⟩ noChecksum ≠
        layout ⟨50000, 4789, [1, 2, 3]⟩
          (transmittedChecksum (computedChecksum exAddrs6 (layout ⟨50000, 4789, [1, 2, 3]⟩ 0))) := by
      decide +kernel
    exact hdiff hx
  · cases hmay.1

/-! ## R3-M2: `SendFits` IPv4 32-bit option padding and IPv6 Routing header overhead -/

private def hop1 : Ipv6Address := ⟨List.replicate 15 0 ++ [3], rfl⟩
private def hop2 : Ipv6Address := ⟨List.replicate 15 0 ++ [4], rfl⟩

/-- R3-M2 (Positive): IPv4 sends that fit after 32-bit option padding and IPv6
sends that fit after subtracting the 40-byte Routing header satisfy `SendFits`. -/
theorem r3_m2_pos_padded_v4_and_routed_v6_fit :
    SendFits { exFacts with localFragmentation := true }
      { exSend with options := List.replicate 37 0, data := List.replicate 65467 0 } ∧
    SendFits facts556
      { exSend with options := List.replicate 5 0, data := List.replicate 540 0 } ∧
    SendFits { exFacts6 with route := [hop1, hop2], mmsS := 1240 }
      { exSend6 with options := [], data := List.replicate 1192 0 } := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend, exPeer, exFacts, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.isEmpty_nil, ↓reduceIte, Bool.true_or,
      Bool.true_eq_false, Bool.false_eq_true, or_self, false_implies, and_true]
    omega
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend, exPeer, facts556, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.isEmpty_nil, ↓reduceIte, Bool.true_or]
    omega
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend6, exPeer6, exFacts6, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.length_nil, List.isEmpty_cons, List.length_cons,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    omega

/-- R3-M2 (Negative — Auditor Counterexamples 1, 2, 3):
1. IPv4 `options.length = 37` (padded to 40) with `data.length = 65470`
   exceeds 16-bit IPv4 Total Length (`60 + 65478 = 65538 > 65535`).
2. IPv4 `localFragmentation = false`, `mmsS = 556`, `options.length = 5`
   (padded to 8), `data.length = 543` exceeds `mmsS` (`8 + 543 + 8 = 559 > 556`).
3. IPv6 `options = []`, 2-address Routing header (40 octets), `data.length = 65527`
   exceeds IPv6 Payload Length (`65535 + 40 = 65575 > 65535`), and
   `data.length = 1232` exceeds `mmsS = 1240` (`8 + 1232 + 40 = 1280 > 1240`). -/
theorem r3_m2_neg_padding_and_routing_header_overflows :
    ¬ SendFits { exFacts with localFragmentation := true }
        { exSend with options := List.replicate 37 0, data := List.replicate 65470 0 } ∧
    ¬ SendFits facts556
        { exSend with options := List.replicate 5 0, data := List.replicate 543 0 } ∧
    ¬ SendFits { exFacts6 with route := [hop1, hop2], localFragmentation := true }
        { exSend6 with options := [], data := List.replicate 65527 0 } ∧
    ¬ SendFits { exFacts6 with route := [hop1, hop2], mmsS := 1240 }
        { exSend6 with options := [], data := List.replicate 1232 0 } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨-, -, hlen, -⟩
    simp only [lengthLimit, effectiveOptionLen, paddedOptionLen, routingHeaderLen,
      exSend, exPeer, exFacts, Address.isV4, headerLen, List.length_replicate,
      List.isEmpty_nil, ↓reduceIte, Bool.true_or] at hlen
    omega
  · rintro ⟨-, -, -, hmms⟩
    have hle := hmms (Or.inl rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, exSend, exPeer,
      facts556, Address.isV4, headerLen, List.length_replicate, List.isEmpty_nil,
      ↓reduceIte, Bool.true_or] at hle
    omega
  · rintro ⟨-, -, hlen, -⟩
    simp only [lengthLimit, effectiveOptionLen, paddedOptionLen, routingHeaderLen,
      exSend6, exPeer6, Address.isV4, headerLen, List.length_replicate,
      List.length_nil, List.isEmpty_cons, List.length_cons, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] at hlen
    omega
  · rintro ⟨-, -, -, hmms⟩
    have hle := hmms (Or.inl rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, exSend6, exPeer6,
      Address.isV4, headerLen, List.length_replicate, List.length_nil,
      List.isEmpty_cons, List.length_cons, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte] at hle
    omega

/-! ## R3-M3: `NotSingleHost` forbids ICMP errors to IPv4 `{0, <Host-number>}` -/

private def net0Addr : Address := .v4 [0, 0, 0, 5] rfl

private def net0Arrival : Arrival :=
  let dg : Datagram := ⟨1234, 53, [97, 98, 99]⟩
  let addrs : IpAddrs := .v4 [0, 0, 0, 5] [192, 0, 2, 1] rfl rfl
  let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
  { source := [0, 0, 0, 5], destination := [192, 0, 2, 1],
    specificDestination := some [192, 0, 2, 1], bytes := layout dg ck, options := [],
    tos := 0, replyAllowed := true, directedBroadcast := false, interfaceAddresses := [],
    link := .unicast, sourceDirectedBroadcast := false, fromOutside := true,
    sourceAnycast := false }

/-- R3-M3 (Positive): A datagram from unicast `198.51.100.2` to an unbound
port is allowed (and recommended) to elicit ICMP Port Unreachable. -/
theorem r3_m3_pos_unicast_icmp_allowed :
    ArrivalAllowed { ports := [] } {} exArrival (.unclaimed true) := by
  refine ⟨exCtx, exArrival_ctx, ⟨exDelivered, exArrival_accept, fun _ hp => by cases hp⟩, ?_⟩
  intro _
  decide

/-- R3-M3 (Negative — Auditor Counterexample): A datagram from `0.0.0.5`
(`{0, <Host-number>}`) satisfies `NotSingleHost`, and `ArrivalAllowed` rejects
sending ICMP Port Unreachable (`unclaimed true`) to it. -/
theorem r3_m3_neg_net0_icmp_forbidden :
    NotSingleHost {} net0Addr ∧
    ¬ ArrivalAllowed { ports := [] } {} net0Arrival (.unclaimed true) := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  rintro ⟨ctx, hctx, -, hpu⟩
  have hctx' : ctx = net0Arrival.ctxAt {} (.v4 [0, 0, 0, 5] [192, 0, 2, 1] rfl rfl) := by
    simp only [Arrival.ctx, Arrival.addrs, ipAddrsOf, net0Arrival] at hctx
    exact (Option.some.inj hctx).symm
  subst hctx'
  exact hpu rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-! ## R3-m1 & R3-m2: `QueryAllowed` PMTU consistency and cross-family `Overlaps` -/

/-- R3-m1 (Positive + Negative): `QueryAllowed` directly reflects `pmtus`. -/
theorem r3_m1_queryAllowed_pmtus :
    QueryAllowed [n576] ip1480 (.maxSizes exHost exPeer 0) (.maxSizes 576 556) ∧
    ¬ QueryAllowed [n576] ip1480 (.maxSizes exHost exPeer 0) (.maxSizes 576 1480) := by
  have hb : pmtuBound [n576] exHost exPeer 0 1480 = 556 := by decide
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  rintro ⟨-, h⟩
  simp [effectivePmtuBound, ip1480, hb] at h

/-- R3-m2 (Positive + Negative): Same-family overlapping sockets overlap,
while cross-family dual-stack sockets `(some v4, 5000, none)` and
`(none, 5000, some (v6, 53))` do not overlap. -/
theorem r3_m2_overlaps_family :
    (⟨some exHost, 5000, none⟩ : ReceivePort).Overlaps ⟨none, 5000, some (exPeer, 53)⟩ ∧
    ¬ (⟨some exHost, 5000, none⟩ : ReceivePort).Overlaps ⟨none, 5000, some (exPeer6, 53)⟩ := by
  refine ⟨by decide, by decide⟩

#print axioms r3_c2_pos_pmtu_cap_and_send
#print axioms r3_c2_pos_notified_records_pmtu
#print axioms r3_c2_neg_notice_cannot_exceed_mmsS
#print axioms r3_c2_neg_notified_cannot_revert_pmtu
#print axioms r3_c3_pos_keepalive_computed_checksum
#print axioms r3_c3_neg_keepalive_zero_checksum_rejected
#print axioms r3_m2_pos_padded_v4_and_routed_v6_fit
#print axioms r3_m2_neg_padding_and_routing_header_overflows
#print axioms r3_m3_pos_unicast_icmp_allowed
#print axioms r3_m3_neg_net0_icmp_forbidden
#print axioms r3_m1_queryAllowed_pmtus
#print axioms r3_m2_overlaps_family

end Udp.Host.AuditR3
