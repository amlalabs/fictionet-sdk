import StackProofs.Top.Glue.PollPublicRoutedLoopbackStaged
import StackProofs.Top.Glue.PollRoutedLoopbackTransmit
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollStandardOwnedUdpSend
import AddressOctets
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: one poll sends a UDP datagram through the ordered hop

From the actual builder, `set_addressing` with two installed IPv4 rows and the
default gateway, the standard owned socket set, two UDP sockets, two binds and
one send to the peer `198.51.100.7`, the first actual `InterfaceOf.poll`
commits the routes at `routes_due`, synchronizes the sockets, drains the lower
layers (the IP clock moves), and sends the datagram. IP's header answer inside
that poll names the next hop that the native ordered route match picks; the
device receives the exact IPv4 frame. The returned interface is the configured
interface with only the IP clock moved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open FictionetSpec.Ip
open scoped UdpLayerRfc
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- Everything the routed send returns: the builder, the staged and the
configured interface, the socket calls, the actual poll from both, the native
hop readback, IP's header answer through that hop, the sockets after the
send, and the exact IPv4 frame the device received. -/
def RoutedOwnedSend (r0 r1 : fictionet_layer_ip.routes.Route4) (hop : U32)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) (id : U32)
    (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) (portA portB : U16) (data : Slice U8)
    (fresh staged configured : iface.InterfaceOf R0 MB0) (ss s₁ s₂ s₃ s₄ queued final : AppVecSockets)
    (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram) : Prop :=
  iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
    ok (some fresh, ⟨[], none⟩) ∧
  iface.InterfaceOf.set_addressing fresh (routedLoopbackAddressing r0 r1) = ok staged ∧
  iface.InterfaceOf.routes_due staged = ok configured ∧
  iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
  configured.stack.ip.host.routes4_len = 2#usize ∧ configured.stack.ip.host.routes4.val.take 2 = [r0, r1] ∧
  configured.stack.ip.host.config.gateway4 = routedDefault4 ∧
  StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧ StandardOwnedUdpPair ss s₁ s₂ a b ∧
  ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧ ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
  (∀ (RS MS : Std.Usize) (i : iface.InterfaceOf RS MS), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 routedPeerOctets) (some (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))) → data.length ≤ (udpLimits i.stack).1.val →
        ownedUdpSend s₄ i a data ⟨⟨.V4 routedPeerOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
  configured.stack.ip.host.v4_len.val ≤ 4 ∧
  UdpSourceFor configured.stack (.V4 routedPeerOctets) (some (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))) ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory staged stamp ⟨[], none⟩ queued =
    ok (.SocketStateChanged, routedPolled configured, ⟨[frame], none⟩, final) ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory configured stamp ⟨[], none⟩ queued =
    ok (.SocketStateChanged, routedPolled configured, ⟨[frame], none⟩, final) ∧
  RoutedHops [r0, r1] hop (routedPolled configured).stack.ip.host ∧
  (∃ (len : Usize) (bytes : U32), len.val = 8 + data.length ∧ bytes.val = 28 + data.length ∧
    fictionet_layer_ip.Host.header_for (ipMem R0 MB0) (routedPolled configured).stack.ip.host
        (routedUdpHeader len).requested =
      ok (.Now (routedFrameHeader hop bytes))) ∧
  final.udp.entries = s₂.udp.entries ∧ final.config_gen = configured.stack.config_gen ∧
  (∃ sender other : Row, final.udp.udp.rows.slice.val = [sender, other] ∧ sender.tx.len = 0#usize ∧
    sender.port = portA ∧ other.port = portB ∧ other.tx.len = 0#usize ∧ other.rx.len = 0#usize) ∧
  frame.length = 28 + data.length ∧ Ipv4Encodes packet (octs frame.val) ∧
  packet.header.ihl.toNat = 5 ∧ packet.header.totalLength.toNat = frame.length ∧
  packet.header.df = true ∧ packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
  packet.header.ttl.toNat = 64 ∧ packet.header.protocol.toNat = 17 ∧
  packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧ packet.header.dst.toNat = routedPeer4.val ∧
  packet.payload = octs (frame.val.drop 20) ∧ (frame.val.drop 20).drop 8 = data.val ∧
  Udp.Encodes { addrs := routedUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩ packet.payload

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip.Host

private theorem routed_send (r0 r1 : fictionet_layer_ip.routes.Route4) (hop : U32) (nonzero : hop ≠ 0#u32)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin)
    (order : ∀ now : Nat, now < 18446744073709551615 →
      OrderedRoute4Match [r0, r1] routedPeer4.bv now (some hop))
    (chosen : hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some hop) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some hop)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh staged configured : iface.InterfaceOf R0 MB0) (ss s₁ s₂ s₃ s₄ queued final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram),
      RoutedOwnedSend r0 r1 hop sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu portA portB data
        fresh staged configured ss s₁ s₂ s₃ s₄ queued final a b frame packet := by
  obtain ⟨fresh, staged, configured, make, staging, _, _, _, committed, configure, ready, now,
    unchanged, samePoll⟩ := routed_loopback_set_addressing_poll r0 r1 sources ports ipv4Ids stamp
  -- the native hop readback on the polled host
  have early := routed_loopback_now_lt configured
  obtain ⟨peerLookup, peerNext⟩ := routed_loopback_next_hop r0 r1 configured ready (routed_rows_longer which0 which1) routedPeer4 _ (order _ early)
  obtain ⟨_, offNext⟩ := routed_loopback_next_hop r0 r1 configured ready (routed_rows_longer which0 which1) routedOffTable4 _
    (routed_off_table r0 r1 _ which0 which1)
  have hopRoute : fictionet_layer_ip.Host.next_hop4_for_at (ipMem R0 MB0) (routedPolled configured).stack.ip.host
      bareIpLoopbackCidr.address routedPeer4 0#u8 (routedPolled configured).stack.ip.host.now = ok (some hop) := by
    rw [peerNext, chosen]
  have hops : RoutedHops [r0, r1] hop (routedPolled configured).stack.ip.host :=
    ⟨order _ early, peerLookup, hopRoute, by rw [offNext, routed_default_hop], nonzero⟩
  have hostReady : RoutedHostReady (routedPolled configured).stack.ip.host hop :=
    ⟨ready.v4Len, ready.v4Head, ready.config, ready.last4, ready.noRedirect, ready.routes4Len,
      ready.noPmtu4, ready.payloadLimit, hopRoute⟩
  -- the socket calls
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey initialTcpMtu
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  have destination : core.num.U32.from_be_bytes routedPeerOctets ≠ 0#u32 := by
    unfold routedPeerOctets
    rw [AddressOctets.u32_from_to]
    unfold routedPeer4
    decide
  obtain ⟨s₃, s₄, queued, aRow, bRow, m, met, pay, original, bindA, bindB, send,
      rows, atA, atB, view, loc, remote, toPort, _, frontRead, octets, _, emptyA, emptyB,
      emptySendB, entries, _, _, wildA, wildB, outbound, len, idle, count, _, _⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB differentPorts
      routedPeerOctets (core.num.U32.to_be_bytes bareIpLoopbackCidr.address) destination data nonempty fits
  have bootOff : facade.has_aux_flag queued.config_gen = ok false := by
    rw [idle.generation]
    simp [facade.has_aux_flag, aux_gen_bit_ok, lift]
  have length : m.len.val ≤ 1472 := by
    rw [len]
    change data.length ≤ 1472
    omega
  -- the poll's socket synchronization and pull phase
  obtain ⟨synced, rowA, rowB, met', sync, syncedRows, source4, kept, _, _, rxA, rxB,
      txB, _, syncedView, frameA, frameB, native, auxFlag, genCall, reports, syncedCount, syncedTcp⟩ :=
    bare_ip_loopback_sync_sockets_slow configured
      (clockedSockets queued configured.stack.last_now configured.clockMicros) aRow bRow m met pay ready.sources
          ready.sizes rows
      idle.tcpDeferred idle.udpDeferred bootOff wildA wildB emptySendB view portA 0#u8 none .Want
      outbound loc routedPeerOctets remote
  let held := { m with entry := .Outbound portA .Held 0#u8 none .Want }
  obtain ⟨read, _, heldOctets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite syncedView
  have sameOctets : read.val = original.val := by
    obtain ⟨firstRead, firstCall, firstOctets⟩ :=
      UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite view
    have first := Result.ok_injective (firstCall.symm.trans frontRead)
    exact heldOctets.trans (firstOctets.symm.trans (congrArg Slice.val first))
  have cleanGen : facade.has_aux_flag configured.stack.config_gen = ok false := by
    exact ready.generation.2
  have syncedGen : synced.config_gen = configured.stack.config_gen :=
    (config_gen_eq_iff cleanGen).2 ⟨needs_config_sync_aux_gen_self false cleanGen genCall, auxFlag⟩
  have size4 : synced.udp.udp.size4_max = 1480#usize := congrArg Udp.size4_max native
  have size6 : synced.udp.udp.size6_max = 1460#usize := congrArg Udp.size6_max native
  have fit : fits_family held.remote held.len synced.udp.udp.size4_max synced.udp.udp.size6_max = ok true := by
    rw [size4, size6]
    exact bare_ip_loopback_ipv4_fits held routedPeerOctets remote length
  have noError : synced.udp.udp.send_error = none :=
    (congrArg Udp.send_error native).trans idle.udpError
  have noDeferred : synced.udp.udp.deferred_at = core.num.U64.MAX :=
    (congrArg Udp.deferred_at native).trans idle.udpDeferred
  have names : synced.udp.count ≠ 0#usize := by rw [syncedCount, count]; decide
  have empty : rowB.tx.len = 0#usize := by rw [txB, emptySendB]
  have named : unspecified_source (vecUdpMemory .Off) held synced.udp.udp.bootstrap = ok false := by
    simp [unspecified_source, held]
  have sendable : Udp.sendable (vecUdpMemory .Off) synced.udp.udp held = ok true := by
    simp [Udp.sendable, show held.entry = .Outbound portA .Held 0#u8 none .Want from rfl, fit]
  have sizedIdle : OwnedTcpIdle synced.tcp.host := by
    rw [syncedTcp]
    exact ⟨idle.tcpIdle.row, idle.tcpIdle.count, idle.tcpIdle.owed, idle.tcpIdle.deferred, idle.tcpIdle.prepared⟩
  have maintenance := bare_ip_loopback_pull_phase configured synced rowA rowB held met' pay syncedRows names
    empty syncedView named sendable noError noDeferred (reports.trans idle.tcpReports) sizedIdle.deferred
    ready.noNotices ready.linkLater ready.sixCurrent
  -- the send inside the frame cycle
  have src : resolved held.local synced.udp.udp.source4 synced.udp.udp.source6 =
      ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) :=
    (congrArg (resolved · _ _) loc).trans (bare_ip_loopback_own_resolved _ _)
  obtain ⟨packetLen, packetSize, prepare⟩ :=
    routed_loopback_udp_prepare synced.udp.udp rowA rowB held met' pay configured.stack.last_now syncedRows
      empty syncedView noError noDeferred src ⟨size4, size6⟩ portA rfl remote length
  have packetLength : packetLen.val = 8 + data.length := by
    rw [packetSize]; exact congrArg (fun l => 8 + l.val) len
  have lengthFits : packetLen.val ≤ 1480 := by omega
  obtain ⟨bytes, bytesValue, hostHeader, _⟩ :=
    routed_loopback_ipv4_header (routedPolled configured).stack.ip hop hostReady packetLen lengthFits
  obtain ⟨total, totalLength, plan⟩ :=
    routed_loopback_udp_plan (routedPolled configured).stack synced.udp.udp hop hostReady packetLen lengthFits
      prepare
  have frameLength : total.val = 28 + data.length := by rw [totalLength, packetLength]; omega
  obtain ⟨afterSend, sent, sender, frame, packet, sentStep, sentRows, drained, _, sentRow, sentEntries,
    sentGen, sentUdp, nextFrame, frameSize, framing, ihl, ipLength, df, mf, offset, ttl, proto, src, dst,
    packetBytes, frameBytes, udpWire⟩ :=
    routed_loopback_udp_step_sent (routedPolled configured) { synced with udp_quiet := false } stamp rowA rowB
      held met' pay packetLen total hop hostReady plan syncedRows syncedView src portA rfl remote
      packetSize lengthFits totalLength
  have polledAfter : afterSend = routedPolled configured := by
    rw [nextFrame]
    simp [ready.last4, ready.last4Until, ready.turn]
  have bodyOfHeld : UdpQueue.octetsOf pay.val held = data.val := heldOctets.symm.trans (sameOctets.trans octets)
  have entireFrame : frame.length = 28 + data.length :=
    (congrArg UScalar.val frameSize).trans frameLength
  have validUdp : Udp.Encodes { addrs := routedUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      packet.payload := by
    change Udp.Encodes { addrs := routedUdpAddresses } ⟨portA.val, held.port.val, octs _⟩ _ at udpWire
    rw [bodyOfHeld, show held.port = portB from toPort] at udpWire
    exact udpWire
  have waiting : sockets.udp.UdpSockets.waiting udpMemory synced.udp = ok true :=
    bare_ip_loopback_udp_waiting synced rowA rowB syncedRows names (by
      change 0 < rowA.tx.len.val
      simp [syncedView.len])
  have udpQuietStep := bare_ip_loopback_empty_udp_step afterSend sent stamp ⟨[frame], none⟩ sender rowB
    sentRows drained empty (by rw [sentUdp]; exact noDeferred) (by rw [sentUdp])
  have due : synced.tcp.due_at = 0#u64 := by rw [syncedTcp]
  have input : synced.tcp.input = true := by rw [syncedTcp]
  have egress := routed_loopback_egress_sends_one configured afterSend r0 r1 ready
    (by rw [polledAfter]; exact ready.lookups)
    { synced with udp_quiet := false } sent stamp frame sizedIdle due input noError waiting sentStep udpQuietStep
    (bare_ip_loopback_empty_udp_wake sentRows drained empty)
  have complete := bare_ip_loopback_finish_sent configured afterSend { synced with udp_quiet := false }
    sent stamp frame (by change synced.tcp.pending = false; rw [syncedTcp]; exact idle.tcpFacade.1)
    (by change synced.tcp.room_given = false; rw [syncedTcp]; exact idle.tcpFacade.2)
    (by change synced.tcp.host.reports_owed = false; rw [syncedTcp]; exact idle.tcpReports) sizedIdle.deferred egress
  let final : AppVecSockets := { sent with
    tcp := { synced.tcp with
      now := configured.stack.last_now
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  have maintenance2 := bare_ip_loopback_pull_phase configured { synced with udp_quiet := false }
    rowA rowB held met' pay syncedRows names
    empty syncedView named sendable noError noDeferred (reports.trans idle.tcpReports) sizedIdle.deferred
    ready.noNotices ready.linkLater ready.sixCurrent
  have pollRun := bare_ip_loopback_first_poll configured queued synced stamp now unchanged ready.medium
    idle.generation ready.generation sync
  simp only [maintenance, maintenance2, Std.bind_ok, Std.uncurry_apply_pair] at pollRun
  have configuredPoll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory configured
      stamp ⟨[], none⟩ queued = ok (.SocketStateChanged, routedPolled configured, ⟨[frame], none⟩, final) := by
    rw [← polledAfter]
    exact pollRun.trans complete
  have isUdp : packet.header.protocol.toNat = 17 := by
    rw [proto]
    unfold PROTOCOL
    rfl
  refine ⟨fresh, staged, configured, ss, s₁, s₂, s₃, s₄, queued, final, a, b, frame, packet,
    make, staging, committed, configure, ready.routes4Len, ready.routes4, by rw [ready.config],
    start, pair, bindA, bindB, send, by rw [ready.v4Len]; decide,
    bare_ip_loopback_picks_own ready.v4Len ready.v4Head _, (samePoll _ _).trans configuredPoll, configuredPoll, hops,
    ⟨packetLen, bytes, packetLength, by rw [bytesValue, packetLength]; omega, hostHeader⟩,
    sentEntries.trans (kept.trans entries), sentGen.trans syncedGen,
    ⟨sender, rowB, sentRows, drained, ?_, ?_, empty, by rw [rxB, emptyB]⟩,
    entireFrame, framing, ihl, ipLength.trans (congrArg UScalar.val frameSize).symm, df, mf, offset, ttl,
    isUdp, src, dst, packetBytes, frameBytes.trans bodyOfHeld, validUdp⟩
  · rw [sentRow, frameA]; exact atA
  · rw [frameB]; exact atB

end Hops

/-- Overlapping rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/25 via
203.0.113.2]`: the poll's header answer for the datagram to `198.51.100.7`
goes through `203.0.113.2`, and the device receives the exact frame. -/
theorem routed_loopback_overlap_send
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh staged configured : iface.InterfaceOf R0 MB0) (ss s₁ s₂ s₃ s₄ queued final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram),
      RoutedOwnedSend routedRowWide routedRowNarrow routedHopNarrow sources ports ipv4Ids stamp id tcpKey udpKey
        initialTcpMtu portA portB data fresh staged configured ss s₁ s₂ s₃ s₄ queued final a b frame packet :=
  routed_send _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) routed_overlap_order
    (routed_static_hop _ (Or.inr (Or.inl rfl))) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
    portA portB nonzeroA nonzeroB differentPorts data nonempty fits

/-- Equal-prefix rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/24 via
203.0.113.3]`: the datagram goes through the earlier row's `203.0.113.1`. -/
theorem routed_loopback_tie_send
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh staged configured : iface.InterfaceOf R0 MB0) (ss s₁ s₂ s₃ s₄ queued final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram),
      RoutedOwnedSend routedRowWide routedRowTwin routedHopWide sources ports ipv4Ids stamp id tcpKey udpKey
        initialTcpMtu portA portB data fresh staged configured ss s₁ s₂ s₃ s₄ queued final a b frame packet :=
  routed_send _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) routed_tie_order
    (routed_static_hop _ (Or.inl rfl)) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
    portA portB nonzeroA nonzeroB differentPorts data nonempty fits

/-- The same equal-prefix rows in the reverse order: the datagram goes through
the earlier row's `203.0.113.3`. -/
theorem routed_loopback_tie_reversed_send
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh staged configured : iface.InterfaceOf R0 MB0) (ss s₁ s₂ s₃ s₄ queued final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : Ipv4Datagram),
      RoutedOwnedSend routedRowTwin routedRowWide routedHopTwin sources ports ipv4Ids stamp id tcpKey udpKey
        initialTcpMtu portA portB data fresh staged configured ss s₁ s₂ s₃ s₄ queued final a b frame packet :=
  routed_send _ _ _ (by decide) (Or.inr (Or.inr rfl)) (Or.inl rfl) routed_tie_reversed_order
    (routed_static_hop _ (Or.inr (Or.inr rfl))) sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu
    portA portB nonzeroA nonzeroB differentPorts data nonempty fits

#print axioms routed_loopback_overlap_send
#print axioms routed_loopback_tie_send
#print axioms routed_loopback_tie_reversed_send

end StackGlue.Poll
