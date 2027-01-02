import StackBoundary
import Udp.Facts.ProtoSpec
import Udp.Spec.HostSpec

section

namespace Udp.Host
section Icmp
variable {Message : Type}
end Icmp
/-! ## Facts about the rules -/

/-- The options that go with a send, padding included, are as many octets as `paddedOptionLen` counts. -/
theorem length_optionOctets (req : SendRequest) :
    (optionOctets req).length = paddedOptionLen req.destination.isV4 req.options.length := by
  simp only [optionOctets, List.length_append, List.length_replicate, paddedOptionLen]
  split <;> omega

/-- A datagram whose checksum is nonzero and wrong is silently discarded: no
outcome delivers it or asks for an ICMP message
(RFC 1122 4.1.3.4). -/
theorem bad_checksum_silent (st : State) (s : ReceiveSettings) (a : Arrival)
    (ctx : RecvCtx) (hc : a.ctx s = some ctx)
    (h : Header) (hp : parseHeader a.bytes = some h) (hz : h.checksum ≠ noChecksum)
    (bad : ¬ ChecksumMatches ctx a.bytes h) (r : ArrivalResult)
    (allowed : ArrivalAllowed st s a r) : ∃ e l z, r = .reject e l z := by
  have never : ∀ d, ¬ Receive ctx a.bytes (.accept d) := by
    rintro d ⟨h', hp', _, _, (⟨_, hm, _⟩ | ⟨hz', _⟩), _⟩
    · rw [hp] at hp'; cases hp'; exact bad hm
    · rw [hp] at hp'; cases hp'; exact hz hz'
  obtain ⟨ctx', hc', allowed⟩ := allowed
  rw [hc] at hc'
  cases hc'
  cases r with
  | deliver p d o t => exact absurd allowed.1 (never d)
  | lost p d => exact absurd allowed.1 (never d)
  | reject e l z => exact ⟨e, l, z, rfl⟩
  | unclaimed pu => obtain ⟨⟨d, hd, _⟩, _⟩ := allowed; exact absurd hd (never d)

/-- A datagram from an invalid source is never delivered (RFC 1122
4.1.3.6). -/
theorem invalid_source_not_delivered (st : State) (s : ReceiveSettings) (a : Arrival)
    (addrs : IpAddrs) (ha : a.addrs = some addrs)
    (invalid : InvalidSource a.sourceFacts (srcOf addrs) = true) (p : ReceivePort) (d : Delivered)
    (o : Bytes) (t : Option UInt8) : ¬ ArrivalAllowed st s a (.deliver p d o t) := by
  rintro ⟨ctx, hc, ⟨_, _, _, hs, _⟩, _⟩
  simp only [Arrival.ctx, ha, Option.map_some, Option.some.injEq] at hc
  subst hc
  simp [Arrival.ctxAt, invalid] at hs

/-- A Source Quench is never passed up (RFC 6633 5). -/
theorem source_quench_discarded {Message : Type} (ports : List ReceivePort) (hosts : List Address)
    (tp : TunnelPorts) (e : IcmpError Message) (q : sourceQuench e.isV4 e.type = true)
    (p : ReceivePort) (e' : IcmpError Message) : ¬ IcmpAllowed ports hosts tp e (.passedUp p e') := by
  rintro ⟨_, hq, _⟩
  rw [q] at hq
  cases hq

/-- A Packet Too Big or Fragmentation Needed about a datagram a receive port
sent reaches that port as an ICMP error, whole, and is never discarded: the
notification of a decreased PMTU UDP owes the application. RFC 1191
§6.2 requires IP to notify the packetization layer of a decrease, and
RFC 1122 §4.1.3.3 requires UDP to pass IP's ICMP errors to the application. The check of RFC 6936 section 4, item 10
(`IcmpActOk`) still applies. -/
theorem too_big_reaches_sender {Message : Type} (ports : List ReceivePort)
    (hosts : List Address) (tp : TunnelPorts) (e : IcmpError Message) (hptb : PathTooBig e)
    (p : ReceivePort) (hp : p ∈ ports) (hsent : p.Sent hosts e)
    (hact : IcmpActOk ports hosts tp e) :
    IcmpAllowed ports hosts tp e (.passedUp p e) ∧
      ∀ logged, ¬ IcmpAllowed ports hosts tp e (.discarded logged) := by
  have hsq : sourceQuench e.isV4 e.type = false := by
    unfold PathTooBig at hptb
    unfold sourceQuench
    cases h4 : e.isV4
    · rfl
    · simp only [h4, ↓reduceIte] at hptb
      rw [hptb.1]; decide
  refine ⟨⟨rfl, hsq, hp, hsent, hact⟩, fun logged h => ?_⟩
  rcases h with h | h | h
  · rw [hsq] at h; cases h
  · exact h p hp hsent
  · exact h hact

/-- A refused send needs a reason: a send that fits, from a valid named source
of the destination's family and a port of the sending process, cannot be
refused, whatever it asks of the checksum. -/
theorem refusal_needs_reason (f : SendFacts) (req : SendRequest) (a : Address)
    (fits : SendFits f req) (named : req.source = some a) (ok : SourceOk f a req.destination)
    (family : a.sameFamily req.destination = true)
    (owns : f.ownsSourcePort = true)
    (room : ∀ queues, f.sendQueues = some queues → ∃ queue ∈ queues, ¬ queue.Full (queuedLen req))
    (hopt : ∀ m, f.maxOptions = some m → req.options.length ≤ m)
    (r : SendRefusal) : ¬ RefusalAllowed f req r := by
  cases r with
  | doesNotFit => exact fun h => h fits
  | sourceNotLocal => rintro ⟨b, hb, hn⟩; rw [named] at hb; cases hb; exact hn ok
  | noSourceAddress => rintro ⟨hn, _⟩; rw [named] at hn; cases hn
  | familyMismatch =>
      rintro ⟨b, hb, hf⟩
      simp only [sendSource, named] at hb
      cases hb
      rw [family] at hf
      cases hf
  | portNotSenders =>
      intro h
      have h' : f.ownsSourcePort = false := h
      rw [owns] at h'
      cases h'
  | bufferFull =>
      rintro ⟨queues, are, full⟩
      obtain ⟨queue, among, takes⟩ := room queues are
      exact takes (full queue among)
  | optionsUnsupported =>
      rintro ⟨m, hm, hlt⟩
      exact absurd hlt (Nat.not_lt.2 (hopt m hm))

/-! ## Examples from the RFC rules -/

def exHostHostSpecEx : Address := .v4 [192, 0, 2, 1] rfl

/-! ## Concrete witnesses for `ReceiveSettings.receiveBuffer` (`ExceedsBuffer`) -/

private def exBufPort : ReceivePort := ⟨none, 53, none⟩

private def exBufAddrs : IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl

private def mkV4ZeroCksumArrival (hi lo : UInt8) (payloadLen : Nat) : Arrival :=
  { source := [192, 0, 2, 1]
    destination := [198, 51, 100, 2]
    specificDestination := some [198, 51, 100, 2]
    bytes := [4, 210, 0, 53, hi, lo, 0, 0] ++ List.replicate payloadLen 0x61
    options := []
    tos := 0
    replyAllowed := true
    directedBroadcast := false
    interfaceAddresses := [[198, 51, 100, 2]]
    link := .unicast
    sourceDirectedBroadcast := false
    fromOutside := true
    sourceAnycast := false }

private def mkV4ZeroCksumDelivered (payloadLen : Nat) : Delivered :=
  { srcPort := some 1234
    dstPort := 53
    data := List.replicate payloadLen 0x61
    addrs := exBufAddrs
    checksummed := false
    specificDestination := some [198, 51, 100, 2] }

private theorem mkV4ZeroCksum_accept (s : ReceiveSettings) (hs : s.refuseNoChecksum = false)
    (hi lo : UInt8) (payloadLen : Nat) (hbe : be16 hi lo = 8 + payloadLen) :
    let a := mkV4ZeroCksumArrival hi lo payloadLen
    let ctx := a.ctxAt s exBufAddrs
    a.ctx s = some ctx ∧ Receive ctx a.bytes (.accept (mkV4ZeroCksumDelivered payloadLen)) := by
  intro a ctx
  have hctx : a.ctx s = some ctx := by
    simp [Arrival.ctx, Arrival.addrs, ipAddrsOf, a, mkV4ZeroCksumArrival, ctx, exBufAddrs]
  refine ⟨hctx, ?_⟩
  let h : Header := ⟨1234, 53, 8 + payloadLen, 0⟩
  have hbytes : a.bytes = [4, 210, 0, 53, hi, lo, 0, 0] ++ List.replicate payloadLen 0x61 := rfl
  have hparse : parseHeader a.bytes = some h := by
    rw [hbytes]
    simp only [parseHeader, List.cons_append]
    congr 1
    rw [Header.mk.injEq]
    exact ⟨by decide, by decide, hbe, by decide⟩
  have hblen : a.bytes.length = 8 + payloadLen := by
    rw [hbytes, List.length_append, List.length_replicate]
    rfl
  have hdata : datagramData a.bytes h = List.replicate payloadLen 0x61 := by
    rw [datagramData, datagramBytes]
    have htake : a.bytes.take h.length = a.bytes :=
      List.take_of_length_le (by rw [hblen])
    rw [htake, hbytes]
    exact List.drop_left' rfl
  refine ⟨h, hparse, ⟨by simp [h, headerLen], by rw [hblen]⟩, ?_,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, ?_, rfl⟩,
    rfl, rfl, hdata.symm, rfl, rfl, ?_⟩
  · show InvalidSource { directedBroadcast := false, fromOutside := true, anycast := false }
      (srcOf exBufAddrs) = false
    decide
  · simp [RefusesNoChecksum, ctx, Arrival.ctxAt, exBufAddrs, IpAddrs.isV6, hs]
  · show SpecificDestinationValid ctx
    simp [SpecificDestinationValid, ctx, Arrival.ctxAt, exBufAddrs, a, mkV4ZeroCksumArrival]

/-- Positive witness (`ReceiveSettings.receiveBuffer`): with an 8192-octet
receive buffer (`net`'s real configuration, `548 ≤ 8192`), an empty receive
port (`held = []`) may drop (`.lost`) a valid 8193-octet datagram because
`8192 < 0 + 8193` exceeds the configured receive buffer capacity. -/
theorem receiveBuffer_pos_oversize_lost :
    ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := fun _ => some 8192 }
      (mkV4ZeroCksumArrival 32 9 8193) (.lost exBufPort (mkV4ZeroCksumDelivered 8193)) := by
  obtain ⟨hctx, hacc⟩ := mkV4ZeroCksum_accept { receiveBuffer := fun _ => some 8192 } rfl 32 9 8193 (by decide)
  refine ⟨_, hctx, hacc, List.mem_singleton_self _, ⟨rfl, Or.inl rfl, trivial⟩, Or.inr ⟨?_, ?_⟩⟩
  · simp only [minReceiveBuffer, mkV4ZeroCksumDelivered, exBufAddrs]
    decide
  · dsimp only [mkV4ZeroCksumArrival, mkV4ZeroCksumDelivered]
    rw [List.length_nil, List.length_replicate]
    decide

/-- Negative witness 1 (`ReceiveSettings.receiveBuffer`): with the same
8192-octet receive buffer and empty receive port (`held = []`), `ArrivalAllowed`
rejects `.lost` for a valid 548-octet datagram that fits (`548 ≤ 8192`): it
MUST be delivered. -/
theorem receiveBuffer_neg_fits_not_lost :
    ¬ ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := fun _ => some 8192 }
        (mkV4ZeroCksumArrival 2 44 548) (.lost exBufPort (mkV4ZeroCksumDelivered 548)) := by
  rintro ⟨ctx, _, _, _, _, hw | he⟩
  · obtain ⟨_, hmem, _⟩ := hw
    cases hmem
  · have hlt := he.2
    dsimp only [mkV4ZeroCksumArrival, mkV4ZeroCksumDelivered] at hlt
    rw [List.length_nil, List.length_replicate] at hlt
    exact absurd hlt (by decide)

/-- Negative witness 2 (`ReceiveSettings.receiveBuffer`): configuring a tiny
100-octet receive buffer below RFC 1122 3.3.2's 548-octet IPv4 minimum does NOT
permit dropping a mandatory-minimum 500-octet datagram into an empty buffer. -/
theorem receiveBuffer_neg_below_rfc_min_not_lost :
    ¬ ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := fun _ => some 100 }
        (mkV4ZeroCksumArrival 1 252 500) (.lost exBufPort (mkV4ZeroCksumDelivered 500)) := by
  rintro ⟨ctx, _, _, _, _, hw | he⟩
  · obtain ⟨_, hmem, _⟩ := hw
    cases hmem
  · have hmin : minReceiveBuffer true ≤ 100 := he.1
    exact absurd hmin (by decide)

/-! ## Concrete witnesses for RFC 2131 pre-address broadcast and finite-resource refusals -/

private def dhcpUnspec : Address := .v4 [0, 0, 0, 0] rfl
private def dhcpBcast : Address := .v4 [255, 255, 255, 255] rfl
private def dhcpServer : Address := .v4 [192, 0, 2, 1] rfl
private def dhcpWildPort : ReceivePort := ⟨none, 68, none⟩
private def dhcpBoundPort : ReceivePort := ⟨some exHostHostSpecEx, 68, none⟩

private def dhcpDiscoverReq : SendRequest :=
  { srcPort := 68, source := some dhcpUnspec, destination := dhcpBcast, dstPort := 67,
    data := [1, 2, 3, 4] }

private def dhcpSendFacts (boot : Bool) : SendFacts :=
  { hostAddresses := [], bootstrap := boot, ownsSourcePort := true,
    chosenSource := none, mmsS := 1480 }

/-- Positive witness (RFC 2131 4.1, RFC 1122 3.2.1.3 (a)):
RFC 2131 4.1: "DHCP uses UDP as its transport protocol.  DHCP messages from a client
to a server are sent to the 'DHCP server' port (67), and DHCP
messages from a server to a client are sent to the 'DHCP client' port
(68)."
A binding with the bootstrap permission sending `0.0.0.0:68 -> 255.255.255.255:67`
is allowed by `SendAllowed` with `o.initializing = true`. -/
theorem dhcp_pre_address_send_pos :
    ∃ o, SendAllowed (dhcpSendFacts true) dhcpDiscoverReq (.sent o (some dhcpUnspec)) ∧
      o.initializing = true ∧ o.source = [0, 0, 0, 0] ∧ o.destination = [255, 255, 255, 255] := by
  let addrs : IpAddrs := .v4 [0, 0, 0, 0] [255, 255, 255, 255] rfl rfl
  let dg : Datagram := ⟨68, 67, [1, 2, 3, 4]⟩
  let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
  let o : IpSend :=
    { ipv6 := false, source := [0, 0, 0, 0], destination := [255, 255, 255, 255],
      protocol := protocolNumber.toNat, tos := 0, hopLimit := none, dfMode := .Want,
      options := [], payload := layout dg ck, initializing := true, receiverLimit := none }
  refine ⟨o, ⟨dhcpUnspec, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun _ h => (Option.some.inj h).symm), Or.inr rfl, rfl, ?_, addrs, rfl,
    by decide, by decide, by decide, ck, rfl, Or.inl ?_⟩, rfl, rfl, rfl⟩
  · simp [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, dhcpSendFacts, dhcpDiscoverReq, dhcpBcast, Address.isV4, headerLen, maxLength]
  · exact congrArg (fun a => transmittedChecksum (computedChecksum a (layout dg 0))) (sourceRouted_nil addrs).symm

/-- Negative witness (RFC 1122 3.2.1.3 (a)): port numbers alone give no
permission. A binding without it (an ordinary wildcard binding on port 68)
sending `0.0.0.0:68 -> 255.255.255.255:67` is rejected by `SendAllowed`. -/
theorem dhcp_pre_address_send_neg (o : IpSend) (rep : Option Address) :
    ¬ SendAllowed (dhcpSendFacts false) dhcpDiscoverReq (.sent o rep) := by
  rintro ⟨src, -, -, -, -, -, -, -, -, hsrc, -, hok, -⟩
  simp only [sendSource, dhcpDiscoverReq, Option.some.injEq] at hsrc
  subst hsrc
  rcases hok with ⟨hmem, -⟩ | hinit
  · cases hmem
  · revert hinit; decide

/-- Negative witness (RFC 1122 3.2.1.3 (a)): the permission covers the
acquisition's broadcast only; a unicast from 0.0.0.0 is rejected even under
it. -/
theorem bootstrap_unicast_send_neg (o : IpSend) (rep : Option Address) :
    ¬ SendAllowed (dhcpSendFacts true) { dhcpDiscoverReq with destination := dhcpServer }
      (.sent o rep) := by
  rintro ⟨src, -, -, -, -, -, -, -, -, hsrc, -, hok, -⟩
  simp only [sendSource, dhcpDiscoverReq, Option.some.injEq] at hsrc
  subst hsrc
  rcases hok with ⟨hmem, -⟩ | hinit
  · cases hmem
  · revert hinit; decide

/-- Negative witness: a send from one of the host's addresses is never
initializing, with the permission or without it (a renewal goes as any
datagram, RFC 2131 4.4.5). -/
theorem held_source_send_not_initializing (b : Bool) (dst : Address) :
    InitializationSend { dhcpSendFacts b with hostAddresses := [exHostHostSpecEx] } exHostHostSpecEx dst = false := by
  have hz : exHostHostSpecEx.zero = false := by decide
  simp [InitializationSend, hz]

/-- Witnesses for `BootstrapBinding`: a wildcard binding of port 68 alone may
hold the permission; one sharing its port, one bound to one of the host's
addresses, or one naming a remote may not. -/
theorem bootstrap_binding_pos : BootstrapBinding [dhcpWildPort] dhcpWildPort := by
  refine ⟨by decide, Or.inl rfl, rfl, ?_⟩
  intro q hq hne
  simp only [List.mem_singleton] at hq
  exact absurd hq hne

theorem bootstrap_binding_shared_neg :
    ¬ BootstrapBinding [dhcpWildPort, dhcpBoundPort] dhcpWildPort := by
  rintro ⟨-, -, -, h⟩
  exact h dhcpBoundPort (by simp) (by decide) rfl

theorem bootstrap_binding_bound_neg : ¬ BootstrapBinding [dhcpBoundPort] dhcpBoundPort := by
  rintro ⟨-, h | ⟨a, ha, -, hz⟩, -, -⟩
  · cases h
  · simp only [dhcpBoundPort, Option.some.injEq] at ha
    subst ha
    revert hz; decide

theorem bootstrap_binding_remote_neg :
    ¬ BootstrapBinding [⟨none, 68, some (dhcpServer, 67)⟩] ⟨none, 68, some (dhcpServer, 67)⟩ := by
  rintro ⟨-, -, h, -⟩
  cases h

private def dhcpOfferArrival : Arrival :=
  { source := [192, 0, 2, 1], destination := [255, 255, 255, 255],
    specificDestination := none,
    bytes := [0, 67, 0, 68, 0, 11, 0, 0, 97, 98, 99],
    options := [], tos := 0, replyAllowed := false, directedBroadcast := false,
    interfaceAddresses := [], link := .broadcast, sourceDirectedBroadcast := false,
    fromOutside := true, sourceAnycast := false }

private def dhcpOfferDelivered : Delivered :=
  { srcPort := some 67, dstPort := 68, data := [97, 98, 99],
    addrs := .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl,
    checksummed := false, specificDestination := none }

/-- Positive witness (RFC 2131 4.1, RFC 1122 3.2.1.3): a limited-broadcast DHCP
reply (`192.0.2.1:67 -> 255.255.255.255:68`, `specificDestination = none`) is
delivered to a wildcard receive port on port 68. -/
theorem dhcp_limited_broadcast_recv_pos :
    ArrivalAllowed { ports := [dhcpWildPort], held := [] } {} dhcpOfferArrival
      (.deliver dhcpWildPort dhcpOfferDelivered [] none) := by
  let addrs : IpAddrs := .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl
  refine ⟨dhcpOfferArrival.ctxAt {} addrs, rfl, ?_, List.mem_singleton_self _,
    ⟨rfl, Or.inl rfl, trivial⟩, rfl, Or.inl rfl⟩
  refine ⟨⟨67, 68, 11, 0⟩, by decide, ⟨by decide, by decide⟩, by decide,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, by decide, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inr ⟨rfl, fun _ h => by cases h⟩⟩

/-- Negative witness (RFC 1122 3.2.1.3): the same pre-address limited-broadcast
arrival (`specificDestination = none`) MUST NOT be delivered to a receive port
bound to a specific local address, and if unclaimed MUST NOT send ICMP Port
Unreachable (RFC 1122 3.2.2). -/
theorem dhcp_limited_broadcast_recv_neg :
    (¬ ArrivalAllowed { ports := [dhcpBoundPort], held := [] } {} dhcpOfferArrival
        (.deliver dhcpBoundPort dhcpOfferDelivered [] none)) ∧
    (¬ ArrivalAllowed { ports := [], held := [] } {} dhcpOfferArrival (.unclaimed true)) := by
  constructor
  · rintro ⟨_, _, _, _, ⟨_, haddr, _⟩, _⟩
    rcases haddr with h | h <;> simp [dhcpBoundPort, dhcpOfferDelivered] at h
  · rintro ⟨ctx, hctx, _, hforb⟩
    have hctx' : ctx = dhcpOfferArrival.ctxAt {} (.v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl) := by
      simpa [Arrival.ctx, Arrival.addrs, ipAddrsOf, dhcpOfferArrival] using hctx.symm
    subst hctx'
    exact hforb rfl (Or.inl (by decide))

/-- The unicast DHCPOFFER RFC 2131 4.1 has a server send "to the client's
hardware address and 'yiaddr' address" (192.0.2.77) before the client holds
it: an arrival IP took only for the host's address acquisition. -/
private def acquiredOfferArrival : Arrival :=
  { source := [192, 0, 2, 1], destination := [192, 0, 2, 77],
    specificDestination := some [192, 0, 2, 77],
    bytes := [0, 67, 0, 68, 0, 11, 0, 0, 97, 98, 99],
    options := [], tos := 0, replyAllowed := false, directedBroadcast := false,
    interfaceAddresses := [], link := .unicast, sourceDirectedBroadcast := false,
    fromOutside := true, sourceAnycast := false }

private def acquiredOfferDelivered : Delivered :=
  { srcPort := some 67, dstPort := 68, data := [97, 98, 99],
    addrs := .v4 [192, 0, 2, 1] [192, 0, 2, 77] rfl rfl,
    checksummed := false, specificDestination := some [192, 0, 2, 77] }

/-- Positive witness (RFC 2131 4.1): the acquired unicast offer goes to the
wildcard binding of port 68 that holds the bootstrap permission. -/
theorem acquired_offer_pos :
    AcquiredArrivalAllowed { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } {}
      acquiredOfferArrival (.deliver dhcpWildPort acquiredOfferDelivered [] none) := by
  refine ⟨⟨acquiredOfferArrival.ctxAt {} (.v4 [192, 0, 2, 1] [192, 0, 2, 77] rfl rfl), rfl, ?_,
    List.mem_singleton_self _, ⟨rfl, Or.inl rfl, trivial⟩, rfl, Or.inl rfl⟩, by simp⟩
  exact ⟨⟨67, 68, 11, 0⟩, by decide, ⟨by decide, by decide⟩, by decide,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, by decide, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    by simp [SpecificDestinationValid, Arrival.ctxAt, acquiredOfferArrival]⟩

/-- Negative witnesses (RFC 1122 3.2.1.3): the acquired unicast never goes to
a binding without the bootstrap permission, an ordinary wildcard binding of
the same port among them, and never asks for a Port Unreachable. -/
theorem acquired_offer_neg :
    (¬ AcquiredArrivalAllowed { ports := [dhcpWildPort] } {} acquiredOfferArrival
        (.deliver dhcpWildPort acquiredOfferDelivered [] none)) ∧
    (∀ st : State, ¬ AcquiredArrivalAllowed st {} acquiredOfferArrival (.unclaimed true)) := by
  refine ⟨?_, fun st h => h.2 rfl⟩
  rintro ⟨⟨_, _, _, hm, _⟩, _⟩
  cases hm

/-- Positive witness: a lone wildcard binding of port 68 is given the
permission, and a send from port 68 then reads it (`State.Boots`). -/
theorem permit_bootstrap_pos :
    Step (Message := Unit) { ports := [dhcpWildPort] } (.permitBootstrap dhcpWildPort)
      (.bootstrap .permitted) { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } ∧
    State.Boots { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } 68 = true :=
  ⟨⟨List.mem_singleton_self _, bootstrap_binding_pos, rfl⟩, by decide⟩

/-- Negative witnesses: a binding that shares its port is not given the
permission; without it a send from that port does not read it; closing the
binding takes it back. -/
theorem permit_bootstrap_neg :
    (∀ st', ¬ Step (Message := Unit) { ports := [dhcpWildPort, dhcpBoundPort] }
        (.permitBootstrap dhcpWildPort) (.bootstrap .permitted) st') ∧
    State.Boots { ports := [dhcpWildPort] } 68 = false ∧
    (∀ st', Step (Message := Unit) { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] }
        (.close dhcpWildPort) .closed st' → State.Boots st' 68 = false) := by
  refine ⟨fun st' h => bootstrap_binding_shared_neg h.2.1, by decide, ?_⟩
  intro st' h
  subst h
  decide

/-- Positive and negative witnesses for `BindRefusal.tableFull`. -/
theorem bind_tableFull_pos :
    BindRefusalAllowed [exHostHostSpecEx] [exBufPort]
      { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ (some 1)
      .tableFull :=
  ⟨1, rfl, Nat.le_refl 1⟩

theorem bind_tableFull_neg :
    (¬ BindRefusalAllowed [exHostHostSpecEx] [exBufPort]
        { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ (some 2)
        .tableFull) ∧
    (¬ BindRefusalAllowed [exHostHostSpecEx] [exBufPort]
        { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ none
        .tableFull) := by
  constructor
  · rintro ⟨k, hk, hle⟩
    cases hk
    exact absurd hle (by decide)
  · rintro ⟨_, hk, _⟩
    cases hk

/-- Positive and negative witnesses for `Result.receiveTooSmall`. -/
theorem receiveTooSmall_pos :
    let h : Held := ⟨exBufPort, mkV4ZeroCksumDelivered 5, [], none⟩
    Step (Message := Unit) { ports := [exBufPort], held := [h] }
      (.receive exBufPort (some 4)) (.receiveTooSmall 5)
      { ports := [exBufPort], held := [h] } := by
  refine ⟨⟨_, List.mem_singleton_self _, rfl, ?_, by decide⟩, rfl⟩
  simp [mkV4ZeroCksumDelivered]

theorem receiveTooSmall_neg :
    let h : Held := ⟨exBufPort, mkV4ZeroCksumDelivered 5, [], none⟩
    (¬ Step (Message := Unit) { ports := [exBufPort], held := [h] }
        (.receive exBufPort (some 5)) (.receiveTooSmall 5)
        { ports := [exBufPort], held := [h] }) ∧
    (¬ Step (Message := Unit) { ports := [exBufPort], held := [h] }
        (.receive exBufPort none) (.receiveTooSmall 5)
        { ports := [exBufPort], held := [h] }) := by
  constructor
  · rintro ⟨⟨x, hx, -, hneed, hlt⟩, -⟩
    simp only [List.mem_singleton] at hx
    subst hx
    simp [mkV4ZeroCksumDelivered] at hneed
    omega
  · intro hs; cases hs

/-- For a datagram without IP options, the data alone take up the queue. -/
theorem queuedLen_of_no_options {req : SendRequest} (none_ : req.options = []) : queuedLen req = req.data.length := by
  simp [queuedLen, paddedOptionLen, none_]

/-- A queue in which none waits refuses only what is longer than it. -/
theorem SendQueue.full_iff_of_idle {queue : SendQueue} {len : Nat} (idle : queue.waiting = []) (some_ : queue.datagrams ≠ 0) :
    queue.Full len ↔ queue.octets < len := by
  simp [SendQueue.Full, idle, some_]

/-- Of 8 places and 2,048 octets with one datagram of 1 octet waiting, a queue takes every datagram of up to 1,023
octets, and may refuse one of 1,024. With 8 waiting it may refuse any. -/
theorem full_examples :
    let one : SendQueue := { datagrams := 8, octets := 2048, waiting := [1] }
    (∀ len ≤ 1023, ¬ one.Full len) ∧ one.Full 1024 ∧
      SendQueue.Full { one with waiting := List.replicate 8 1 } 0 := by
  simp only [SendQueue.Full]
  refine ⟨fun len short => ?_, by simp, by simp⟩
  simp
  omega

/-- Positive and negative witnesses for `SendRefusal.bufferFull` (RFC 8085 5)
and `SendRefusal.optionsUnsupported`. -/
theorem send_bufferFull_and_options_witnesses :
    let req0 : SendRequest :=
      { srcPort := 1234, source := some exHostHostSpecEx, destination := dhcpServer, dstPort := 53,
        data := [1, 2, 3], options := [] }
    let reqOpt : SendRequest := { req0 with options := [148, 4, 0, 0] }
    let fBusy : SendFacts :=
      { hostAddresses := [exHostHostSpecEx], ownsSourcePort := true, chosenSource := some exHostHostSpecEx,
        mmsS := 1480, sendQueues := some [{ datagrams := 1, octets := 8192, waiting := [3] }], maxOptions := some 0 }
    let fFree : SendFacts := { fBusy with sendQueues := some [{ datagrams := 2, octets := 8192, waiting := [3] }] }
    let fFull : SendFacts := { fFree with maxOptions := none }
    RefusalAllowed fBusy req0 .bufferFull ∧
    ¬ RefusalAllowed fFree req0 .bufferFull ∧
    RefusalAllowed fFree reqOpt .optionsUnsupported ∧
    ¬ RefusalAllowed fFree req0 .optionsUnsupported ∧
    ¬ RefusalAllowed fFull reqOpt .optionsUnsupported := by
  refine ⟨⟨_, rfl, by simp [SendQueue.Full]⟩, ?_, ⟨0, rfl, by decide⟩, ?_, ?_⟩
  · rintro ⟨_, are, full⟩
    cases are
    simp [SendQueue.Full, queuedLen, paddedOptionLen] at full
  · rintro ⟨m, hm, hlt⟩
    cases hm; exact absurd hlt (by decide)
  · rintro ⟨_, hm, _⟩
    cases hm

end Udp.Host

end
