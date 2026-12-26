import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import StackProofs.Top.Glue.PollBareIpLoopbackEgress
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollBareIpLoopbackTransmit
import StackProofs.Top.Glue.PollStandardOwnedUdpReceive
import AddressOctets
import StackProofs.Top.Glue.ClockedSocketsSelf

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- The IPv4 destination passed to the public send on the bare-IP fixture. -/
def bareIpLoopbackOctets : Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

private theorem frame_fits_usize (frame : Slice U8) : frame.len ≤ core.num.Usize.MAX := by
  change frame.len.val ≤ Usize.max
  have bound := frame.len.hBounds
  scalar_tac

private theorem sync_link_due_after_ip {R MB : Usize} (s : Stack R MB) (ip : StackEffect.StackIp R MB)
    (turn : layer.Turn) (fixed : Stack.sync_link_due s = ok s) :
    Stack.sync_link_due { s with ip, turn } = ok { s with ip, turn } := by
  rw [StackEffect.sync_link_due_eq] at fixed ⊢
  by_cases early : s.link.due < s.link.arp_due
  all_goals
    simp only [early, ↓reduceIte] at fixed ⊢
    exact congrArg (fun st : Stack R MB => ok { st with ip, turn }) (Result.ok_injective fixed)

/-- Starting at the public constructors and configuration, two named owned
sockets bind and enqueue a datagram. Two actual polls send and receive the
exact frame, and the destination handle reads the original payload. The datagram is queued with the
host's address as its source. -/
theorem bare_ip_loopback_owned_send_and_sync
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
    (initialTcpMtu : U32 := 1500#u32) :
    ∃ (fresh s : iface.InterfaceOf 7172#usize 6000#usize) (ss s₁ s₂ s₃ s₄ queued synced : AppVecSockets)
      (a b : sockets.UdpHandle) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay read : Slice U8),
      iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs fresh bareIpLoopbackCidrs = ok (true, s) ∧
      s.cx.addressing = bareIpLoopbackAddressing ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      s.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧
      s.stack.sizes = (1480#usize, 1460#usize) ∧ s.stack.link.medium = .Ip ∧
      StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧ StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor st (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) → data.length ≤ (udpLimits st).1.val →
        ownedUdpSend s₄ st a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      s.stack.ip.host.v4_len.val ≤ 4 ∧
      UdpSourceFor s.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) ∧
      (∀ out, ownedUdpRecv queued a out = ok (.Err .WouldBlock, queued, out) ∧
        ownedUdpRecv queued b out = ok (.Err .WouldBlock, queued, out)) ∧
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s
        (clockedSockets queued s.stack.last_now) = ok synced ∧
      synced.udp.udp.rows.slice.val = [rowA, rowB] ∧
      synced.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      synced.udp.udp.source6 = 0#u128 ∧ synced.udp.udp.addresses = s.stack.addresses ∧
      synced.udp.udp.size4_max = 1480#usize ∧ synced.udp.udp.size6_max = 1460#usize ∧
      synced.udp.entries = s₂.udp.entries ∧
      sockets.udp.UdpSockets.row_of udpMemory synced.udp a = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of udpMemory synced.udp b = ok (.Ok 1#usize) ∧
      rowA.port = portA ∧ rowB.port = portB ∧
      rowA.rx.len = 0#usize ∧ rowB.rx.len = 0#usize ∧ rowB.tx.len = 0#usize ∧
      m.local = .V4 bareIpLoopbackOctets ∧ m.remote = .V4 bareIpLoopbackOctets ∧
      m.port = portB ∧ m.len = data.len ∧
      (∃ len total,
        m.entry = .Outbound portA .Held 0#u8 none .Want ∧ len.val = 8 + data.length ∧
        total.val = 28 + data.length ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem synced.udp.udp
          s.stack.last_now =
          ok (some (bareIpLoopbackUdpHeader len none .Want), { synced.udp.udp with chosen := 0#usize }) ∧
        tx.Stack.prepare_udp_ip mem s.stack synced.udp.udp =
          ok (.Emit ⟨20#usize, total, (bareIpLoopbackUdpHeader len none .Want).requested⟩,
            { s.stack with turn := .Second }, { synced.udp.udp with chosen := 0#usize })) ∧
      UdpQueue.View metaRead payloadRead rowA.tx [m] met pay ∧
      Queue.front_run metaRead metaWrite payloadRead payloadWrite rowA.tx = ok read ∧
      read.val = data.val ∧ read.val ≠ [] ∧
      queued.config_gen = 0#u64 ∧ s.now = stamp ∧ s.changed = false ∧
      StackConfigGenMarked s.stack.config_gen ∧
      synced.config_gen = s.stack.config_gen ∧
      iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s synced =
        ok (false, s, { synced with udp_quiet := false }) ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
        iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          s stamp ⟨[], none⟩ { synced with udp_quiet := false } false false ∧
      s.stack.turn = .First ∧ BareIpLoopbackLowerIdle s.stack ∧
      iface.egress.InterfaceOf.lower_drain bareIpLoopbackDevice s stamp ⟨[], none⟩ false =
        ok (true, s, ⟨[], none⟩, false) ∧
      OwnedTcpIdle synced.tcp.host ∧ synced.tcp.due_at = 0#u64 ∧ synced.tcp.input = true ∧
      iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ { synced with udp_quiet := false } =
        ok (.Nothing, s, ⟨[], none⟩, { synced with udp_quiet := false }) ∧
      (∃ (next : iface.InterfaceOf 7172#usize 6000#usize) (out final : AppVecSockets)
          (sender : Row) (frame : Slice U8) (packet : Ipv4Datagram),
        iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
          s stamp ⟨[], none⟩ { synced with udp_quiet := false } = ok (.Sent, next, ⟨[frame], none⟩, out) ∧
        out.udp.udp.rows.slice.val = [sender, rowB] ∧ sender.tx.len = 0#usize ∧ sender.rx = rowA.rx ∧
        out.udp.entries = synced.udp.entries ∧ final.udp = out.udp ∧ final.config_gen = next.stack.config_gen ∧
        final.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
        next = { s with stack := { s.stack with turn := .First, ip := { s.stack.ip with
          host := { s.stack.ip.host with
            now := max (Machines.callNow s.stack.last_now) s.stack.ip.host.now
            last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address)
            last4_until := core.num.U64.MAX } } } } ∧
        iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
          ok (.SocketStateChanged, next, ⟨[frame], none⟩, final) ∧ frame.length = 28 + data.length ∧
        Ipv4Encodes packet (octs frame.val) ∧ packet.header.ihl.toNat = 5 ∧
        packet.header.totalLength.toNat = frame.length ∧ packet.header.df = true ∧
        packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
        packet.header.protocol.toNat = PROTOCOL.val ∧
        packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧
        packet.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
        packet.payload = octs (frame.val.drop 20) ∧
        (frame.val.drop 20).drop 8 = data.val ∧
        Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
          packet.payload ∧
        (∃ d : fictionet_interface_datagrams.Datagram (Slice U8),
          fictionet_layer_ip.v4.arrive (StackEffect.Tx.ipMem 7172#usize 6000#usize) next.stack.ip
            (Machines.callNow next.stack.last_now) .Unicast frame = ok (.Up (.Upward (.Transport 17#u8 d)), next.stack.ip) ∧
          d.packet = frame ∧ d.start = 20#u32 ∧ d.end = UScalar.cast .U32 frame.len ∧
          d.endpoints = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address ∧
          d.delivery = .Unicast ∧ d.source_class = .Unicast ∧ d.specific = .Destination ∧
          d.link = .Unicast ∧ d.reply_allowed = true ∧
          ∃ readied : AppVecSockets,
            iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory next stamp ⟨[frame], none⟩ final =
              ok (.SocketStateChanged, next, ⟨[], none⟩, readied) ∧
            ∀ dstBuffer : Slice U8, data.length ≤ dstBuffer.length →
              OwnedUdpReceiveObserved readied b dstBuffer
                ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩ data.val ∧
              ownedUdpRecv readied a dstBuffer = ok (.Err .WouldBlock, readied, dstBuffer)) ∧
        synced.udp.udp.deferred_at = core.num.U64.MAX ∧
        ∃ scratch udpWire : Slice U8,
          scratch.length = 8 + data.length ∧
          Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
            { synced.udp.udp with chosen := 0#usize } s.stack.last_now scratch =
            ok (final.udp.udp, udpWire) ∧
          udpWire.val = frame.val.drop 20) := by
  obtain ⟨fresh, s, makeIface, configure, addressing, mtu, source, medium, _, _, _, limits,
    now, unchanged, generation, noNotices, linkLater, sixCurrent, ipReady, turn, lower, receiveLimit, linkDueCurrent⟩ :=
    bare_ip_loopback_interface_configure sources ports ipv4Ids stamp
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey initialTcpMtu
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  have destination : core.num.U32.from_be_bytes bareIpLoopbackOctets ≠ 0#u32 := by
    unfold bareIpLoopbackOctets
    rw [AddressOctets.u32_from_to]
    unfold bareIpLoopbackCidr
    decide
  obtain ⟨s₃, s₄, queued, aRow, bRow, m, met, pay, original, bindA, bindB, send,
      rows, atA, atB, view, loc, remote, toPort, _, frontRead, octets, bytes, emptyA, emptyB,
      emptySendB, entries, lookupA, lookupB, wildA, wildB, outbound, len, idle, count, originalRemoteA, originalSpaceB⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB differentPorts
      bareIpLoopbackOctets bareIpLoopbackOctets destination data nonempty fits
  have addresses : s.stack.ip.host.v4_len.val ≤ 4 := by rw [ipReady.addressCount]; decide
  have picked := bare_ip_loopback_picks_own ipReady.addressCount ipReady.address bareIpLoopbackOctets
  have bootOff : facade.has_aux_flag queued.config_gen = ok false := by
    rw [idle.generation]
    simp [facade.has_aux_flag, aux_gen_bit_ok, lift]
  have length : m.len.val ≤ 1472 := by
    rw [len]
    change data.length ≤ 1472
    omega
  obtain ⟨synced, rowA, rowB, met', sync, syncedRows, source4, kept, _, _, rxA, rxB,
      txB, _, syncedView, frameA, frameB, native, auxFlag, genCall, reports, syncedCount, syncedTcp⟩ :=
    bare_ip_loopback_sync_sockets_slow s (clockedSockets queued s.stack.last_now) aRow bRow m met pay source limits rows
      idle.tcpDeferred idle.udpDeferred bootOff wildA wildB emptySendB view portA 0#u8 none .Want
      outbound loc bareIpLoopbackOctets remote
  have readA : queued.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some aRow := by rw [rows]; rfl
  have readB : queued.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some bRow := by rw [rows]; rfl
  have missingPoll (out : Slice U8) :
      ownedUdpRecv queued a out = ok (.Err .WouldBlock, queued, out) ∧
      ownedUdpRecv queued b out = ok (.Err .WouldBlock, queued, out) :=
    ⟨owned_udp_recv_empty queued a 0#usize aRow out lookupA readA emptyA,
      owned_udp_recv_empty queued b 1#usize bRow out lookupB readB emptyB⟩
  have syncedLookup (h : sockets.UdpHandle) :
      sockets.udp.UdpSockets.row_of udpMemory synced.udp h =
        sockets.udp.UdpSockets.row_of udpMemory queued.udp h := by
    unfold sockets.udp.UdpSockets.row_of
    rw [kept]
  let held := { m with entry := .Outbound portA .Held 0#u8 none .Want }
  obtain ⟨read, heldRead, heldOctets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite syncedView
  have sameOctets : read.val = original.val := by
    obtain ⟨firstRead, firstCall, firstOctets⟩ :=
      UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite view
    have first := Result.ok_injective (firstCall.symm.trans frontRead)
    exact heldOctets.trans (firstOctets.symm.trans (congrArg Slice.val first))
  have cleanGen : facade.has_aux_flag s.stack.config_gen = ok false := generation.2
  have syncedGen : synced.config_gen = s.stack.config_gen :=
    (config_gen_eq_iff cleanGen).2 ⟨needs_config_sync_aux_gen_self false cleanGen genCall, auxFlag⟩
  have fit : fits_family held.remote held.len synced.udp.udp.size4_max synced.udp.udp.size6_max = ok true := by
    have size4 : synced.udp.udp.size4_max = 1480#usize := congrArg Udp.size4_max native
    have size6 : synced.udp.udp.size6_max = 1460#usize := congrArg Udp.size6_max native
    rw [size4, size6]
    exact bare_ip_loopback_ipv4_fits held bareIpLoopbackOctets remote length
  have noError : synced.udp.udp.send_error = none :=
    (congrArg Udp.send_error native).trans idle.udpError
  have noDeferred : synced.udp.udp.deferred_at = core.num.U64.MAX :=
    (congrArg Udp.deferred_at native).trans idle.udpDeferred
  have names : synced.udp.count ≠ 0#usize := by rw [syncedCount, count]; decide
  have empty : rowB.tx.len = 0#usize := by rw [txB, emptySendB]
  have maintenance := bare_ip_loopback_pull_phase s synced rowA rowB held met' pay syncedRows names empty
    syncedView ⟨portA, 0#u8, none, .Want, rfl⟩ fit noError noDeferred (reports.trans idle.tcpReports)
    noNotices linkLater sixCurrent
  have maintenance2 := bare_ip_loopback_pull_phase s { synced with udp_quiet := false }
    rowA rowB held met' pay syncedRows names empty
    syncedView ⟨portA, 0#u8, none, .Want, rfl⟩ fit noError noDeferred (reports.trans idle.tcpReports)
    noNotices linkLater sixCurrent
  have leaves : resolved held.local synced.udp.udp.source4 synced.udp.udp.source6 = ok (.V4 bareIpLoopbackOctets) := by
    rw [show held.local = _ from loc, source4, show synced.udp.udp.source6 = _ from congrArg Udp.source6 native]
    exact bare_ip_loopback_own_resolved _ _
  obtain ⟨packetLen, packetSize, prepare⟩ :=
    bare_ip_loopback_udp_prepare synced.udp.udp rowA rowB held met' pay s.stack.last_now syncedRows empty
      syncedView noError noDeferred leaves
      ⟨congrArg Udp.size4_max native, congrArg Udp.size6_max native⟩
      portA none .Want rfl remote length
  have packetLength : packetLen.val = 8 + data.length := by rw [packetSize]; exact congrArg (fun l => 8 + l.val) len
  have lengthFits : packetLen.val ≤ 1480 := by omega
  obtain ⟨total, totalLength, plan⟩ :=
    bare_ip_loopback_udp_plan s.stack synced.udp.udp ipReady packetLen lengthFits prepare
  have frameLength : total.val = 28 + data.length := by rw [totalLength, packetLength]; omega
  obtain ⟨afterSend, sent, sender, frame, packet, sentStep, sentRows, drained, sentRx, sentRow, sentEntries, sentGen, sentUdp, nextFrame,
    frameSize, framing, ihl, ipLength, df, mf, offset, proto, src, dst, packetBytes, frameBytes, udpWire, hNativeEmit⟩ :=
    bare_ip_loopback_udp_step_sent s { synced with udp_quiet := false } stamp rowA rowB held met' pay
      packetLen total ipReady plan syncedRows syncedView leaves portA rfl remote packetSize
      lengthFits totalLength
  have bodyOfHeld : UdpQueue.octetsOf pay.val held = data.val := heldOctets.symm.trans (sameOctets.trans octets)
  have entireFrame : frame.length = 28 + data.length :=
    (congrArg UScalar.val frameSize).trans frameLength
  have validUdp : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      packet.payload := by
    change Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, held.port.val, octs _⟩ _ at udpWire
    rw [bodyOfHeld, show held.port = portB from toPort] at udpWire
    exact udpWire
  have sizedIdle : OwnedTcpIdle synced.tcp.host := by
    rw [syncedTcp]
    exact ⟨idle.tcpIdle.row, idle.tcpIdle.count, idle.tcpIdle.owed, idle.tcpIdle.deferred, idle.tcpIdle.prepared⟩
  have tcpStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory
      udpMemory s stamp ⟨[], none⟩ { synced with udp_quiet := false } =
        ok (.Nothing, s, ⟨[], none⟩, { synced with udp_quiet := false }) := by
    simpa only using tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory)
      (udpMem := udpMemory) true s { synced with udp_quiet := false } stamp ⟨[], none⟩
      synced.tcp.host (sizedIdle.prepare s.stack.last_now)
  have waiting : sockets.udp.UdpSockets.waiting udpMemory synced.udp = ok true :=
    bare_ip_loopback_udp_waiting synced rowA rowB syncedRows names (by
      change 0 < rowA.tx.len.val
      simp [syncedView.len])
  have udpQuietStep := bare_ip_loopback_empty_udp_step afterSend sent stamp ⟨[frame], none⟩ sender rowB
    sentRows drained empty (by rw [sentUdp]; exact noDeferred) (by rw [sentUdp])
  have due : synced.tcp.due_at = 0#u64 := by rw [syncedTcp]
  have input : synced.tcp.input = true := by rw [syncedTcp]
  have egress := bare_ip_loopback_egress_sends_one s afterSend { synced with udp_quiet := false }
    sent stamp frame lower turn sizedIdle due input noError waiting sentStep udpQuietStep
    (bare_ip_loopback_empty_udp_wake sentRows drained empty)
  have complete := bare_ip_loopback_finish_sent s afterSend { synced with udp_quiet := false }
    sent stamp frame (by change synced.tcp.pending = false; rw [syncedTcp]; exact idle.tcpFacade.1)
    (by change synced.tcp.room_given = false; rw [syncedTcp]; exact idle.tcpFacade.2) egress
  let final : AppVecSockets := { sent with
    tcp := { synced.tcp with
      now := s.stack.last_now
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  have finalMtu : final.tcp.host.device_mtu = s.cx.device_ip_mtu := by
    change synced.tcp.host.device_mtu = s.cx.device_ip_mtu
    rw [syncedTcp]
  have nextCount : afterSend.stack.ip.host.v4_len = 1#usize := by
    rw [nextFrame]
    exact ipReady.addressCount
  have nextHead : afterSend.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr := by
    rw [nextFrame]
    exact ipReady.address
  have nextLoopback : afterSend.stack.ip.host.config.loopback = true := by
    rw [nextFrame]
    change s.stack.ip.host.config.loopback = true
    rw [ipReady.config]
    rfl
  have isUdp : packet.header.protocol.toNat = 17 := by
    rw [proto]
    unfold PROTOCOL
    rfl
  have receivedByIp := bare_ip_loopback_ipv4_arrive afterSend.stack.ip (Machines.callNow afterSend.stack.last_now)
    frame packet nextCount nextHead nextLoopback framing ihl mf offset isUdp src dst
  obtain ⟨d, ipTake, ipPacket, startBound, endBound, endpoints, isUnicast, unicastSrc, specificDst, linkCast, reply⟩ :=
    receivedByIp
  have genPreserved : final.config_gen = afterSend.stack.config_gen := by
    change sent.config_gen = afterSend.stack.config_gen
    rw [nextFrame]
    exact sentGen.trans syncedGen
  have space : OwnedUdpReceiveSpace rowB := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rxB]; exact originalSpaceB.start
    · rw [rxB]; exact originalSpaceB.empty
    · rw [rxB]; exact originalSpaceB.tail
    · rw [rxB]; exact originalSpaceB.entries
    · rw [rxB]; exact originalSpaceB.payload
    · rw [frameB]; exact originalSpaceB.remote
  have frameBounds : 20 ≤ frame.length ∧ frame.length ≤ 65535 := by rw [entireFrame]; omega
  have udpWireFrame : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      (octs (frame.val.drop 20)) := packetBytes ▸ validUdp
  have senderPort : sender.port = portA := by
    rw [sentRow, frameA]; exact atA
  have receiverPort : rowB.port = portB := by rw [frameB]; exact atB
  have senderWild : sender.address = none := by rw [sentRow, frameA]
  have receiverWild : rowB.address = none := by rw [frameB]
  have senderRemote : sender.remote = none := by rw [sentRow, frameA]; exact originalRemoteA
  obtain ⟨receivedUdp, receiver, receivedMeta, receivedHeaders, receivedPayload, takeUdp,
    udpAfter, deliveredRows, recvFrame, receivedView, localAddr, remoteAddr, remotePort, options, payload⟩ :=
    bare_ip_loopback_take_udp final.udp.udp sender rowB d frame data portA portB sentRows
      senderPort receiverPort differentPorts nonzeroB senderWild receiverWild senderRemote space fits
      ipPacket startBound endBound frameBounds endpoints specificDst unicastSrc udpWireFrame
  let delivered : AppVecSockets := { final with udp := { final.udp with udp := receivedUdp } }
  have receiveFits : frame.len ≤ afterSend.stack.link.receive_limit := by
    rw [nextFrame]
    change frame.len ≤ s.stack.link.receive_limit
    rw [receiveLimit]
    exact frame_fits_usize frame
  have dueCurrent : Stack.sync_link_due afterSend.stack = ok afterSend.stack := by
    rw [nextFrame]
    exact sync_link_due_after_ip s.stack _ .First linkDueCurrent
  have afterLower : BareIpLoopbackLowerIdle afterSend.stack := by
    rw [nextFrame]
    exact ⟨lower.noNotices, lower.linkOwed, lower.linkLater, lower.linkClock,
      lower.icmpEmpty, lower.routes4Empty, lower.routes6Empty, lower.reassemblyLater,
      lower.resolutionLater, lower.noPmtu4, lower.noPmtu6⟩
  have afterNotices : afterSend.stack.link.owed_up_len = 0#usize := by rw [nextFrame]; exact noNotices
  have afterSix : afterSend.stack.ip.host.six.changes = afterSend.stack.generation := by
    rw [nextFrame]; exact sixCurrent
  have prePull2 := bare_ip_loopback_pull_after_receive afterSend final sender rowB sentRows
    drained empty (by rw [sentUdp]; exact noError) (reports.trans idle.tcpReports)
    afterNotices afterLower.linkLater afterSix
  have deliveredByStack : Stack.deliver_frame_ip (socketUpper vecTcpSocketsMemory udpMemory) afterSend.stack
      { final with udp_quiet := true } frame = ok (afterSend.stack, { delivered with udp_quiet := true }) :=
    bare_ip_loopback_deliver_udp afterSend.stack { final with udp_quiet := true } frame packet d receivedUdp framing ihl receiveFits
      dueCurrent (by rw [nextFrame]; exact lower.routes4Empty) ipTake specificDst takeUdp
  have afterNow : afterSend.now = stamp := by rw [nextFrame]; exact now
  have afterChanged : afterSend.changed = false := by rw [nextFrame]; exact unchanged
  have afterMedium : afterSend.stack.link.medium = .Ip := by rw [nextFrame]; exact medium
  have nextPoll := bare_ip_loopback_poll_after_send afterSend final { final with udp_quiet := true }
    { delivered with udp_quiet := true } afterSend.stack stamp frame true
    afterNow afterChanged afterMedium genPreserved (by rw [clockedSockets_self final (by rw [nextFrame])]; exact prePull2) deliveredByStack
  have afterTurn : afterSend.stack.turn = .First := by rw [nextFrame]
  have receiveEmpty : receiver.tx.len = 0#usize := by rw [recvFrame]; exact empty
  have receiveNoError : delivered.udp.udp.send_error = none := by
    change receivedUdp.send_error = none
    rw [udpAfter, sentUdp]
    exact noError
  have receiveNoReports : delivered.tcp.host.reports_owed = false := reports.trans idle.tcpReports
  have pulled := bare_ip_loopback_pull_after_receive afterSend { delivered with udp_quiet := true } sender receiver deliveredRows
    drained receiveEmpty receiveNoError receiveNoReports afterNotices afterLower.linkLater afterSix
  have receivePending : delivered.tcp.pending = false := by
    change synced.tcp.pending = false
    rw [syncedTcp]
    exact idle.tcpFacade.1
  have receiveRoom : delivered.tcp.room_given = false := by
    change synced.tcp.room_given = false
    rw [syncedTcp]
    exact idle.tcpFacade.2
  let readied : AppVecSockets := { delivered with
    udp_quiet := true
    tcp := { delivered.tcp with
      now := afterSend.stack.last_now
      due_at := fictionet_layer_tcp.seq.FAR
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  have secondComplete : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      afterSend stamp ⟨[frame], none⟩ final = ok (.SocketStateChanged, afterSend, ⟨[], none⟩, readied) := by
    rw [nextPoll]
    simp only [pulled, Std.bind_ok, Std.uncurry_apply_pair]
    exact bare_ip_loopback_finish_after_receive afterSend { delivered with udp_quiet := true } stamp afterLower
      afterTurn sizedIdle due rfl receivePending receiveRoom
  have handleRead (h : sockets.UdpHandle) :
      sockets.udp.UdpSockets.row_of udpMemory readied.udp h =
        sockets.udp.UdpSockets.row_of udpMemory queued.udp h := by
    unfold sockets.udp.UdpSockets.row_of
    have association : readied.udp.entries = queued.udp.entries := sentEntries.trans kept
    rw [association]
  have senderEmpty : sender.rx.len = 0#usize := by rw [sentRx, rxA]; exact emptyA
  have recvRead : readied.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some receiver := by
    change receivedUdp.rows.slice.val[(1#usize : Usize).val]? = some receiver
    rw [deliveredRows]; rfl
  have otherRead : readied.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some sender := by
    change receivedUdp.rows.slice.val[(0#usize : Usize).val]? = some sender
    rw [deliveredRows]; rfl
  have optionless : ∃ sourceAddr check, receivedMeta.entry = .Datagram sourceAddr check 0#usize := by
    obtain ⟨check, entry⟩ := options
    exact ⟨_, check, entry⟩
  have nonemptyData : data.val ≠ [] := octets ▸ bytes
  have observe (buffer : Slice U8) (room : data.length ≤ buffer.length) :
      OwnedUdpReceiveObserved readied b buffer
          ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩ data.val ∧
      ownedUdpRecv readied a buffer = ok (.Err .WouldBlock, readied, buffer) := by
    have positive := owned_udp_recv_observed readied b 1#usize receiver receivedMeta []
      receivedHeaders receivedPayload buffer ((handleRead b).trans lookupB) recvRead receivedView optionless
      (by rw [payload]; exact nonemptyData) (by rw [payload]; exact room)
    rw [localAddr, remoteAddr, remotePort, payload] at positive
    exact ⟨positive, owned_udp_recv_empty readied a 0#usize sender buffer
      ((handleRead a).trans lookupA) otherRead senderEmpty⟩
  have pollRun := bare_ip_loopback_first_poll s queued synced stamp now unchanged medium idle.generation
    generation sync
  simp only [maintenance, maintenance2, Std.bind_ok, Std.uncurry_apply_pair] at pollRun
  refine ⟨fresh, s, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, rowA, rowB, held, met', pay, read,
    makeIface, configure, addressing, mtu, source, limits, medium, start, pair, bindA, bindB, send,
    addresses, picked, missingPoll, sync, syncedRows, source4, ?_, ?_, ?_, ?_, kept.trans entries,
    (syncedLookup a).trans lookupA, (syncedLookup b).trans lookupB, ?_, ?_, ?_, ?_, ?_,
    loc, remote, toPort, len, ⟨packetLen, total, rfl, packetLength, frameLength, prepare, plan⟩,
    syncedView, heldRead, sameOctets.trans octets,
    sameOctets ▸ bytes, idle.generation, now, unchanged, generation, syncedGen, maintenance,
    pollRun, turn, lower, lower.drain bareIpLoopbackDevice s stamp ⟨[], none⟩ false, sizedIdle, due, input,
    tcpStep, ⟨afterSend, sent, final, sender, frame, packet, sentStep, sentRows, drained, sentRx, sentEntries,
      rfl, genPreserved, finalMtu, nextFrame, pollRun.trans complete,
      entireFrame, framing, ihl, ipLength.trans (congrArg UScalar.val frameSize).symm, df, mf, offset,
      proto, src, dst, packetBytes, frameBytes.trans bodyOfHeld, validUdp, ⟨d, ipTake, ipPacket, startBound, endBound, endpoints, isUnicast, unicastSrc,
        specificDst, linkCast, reply, readied, secondComplete, observe⟩,
      noDeferred, ?_⟩⟩
  · exact congrArg Udp.source6 native
  · exact congrArg Udp.addresses native
  · exact congrArg Udp.size4_max native
  · exact congrArg Udp.size6_max native
  · exact (congrArg Socket.port frameA).trans atA
  · exact (congrArg Socket.port frameB).trans atB
  · rw [rxA, emptyA]
  · rw [rxB, emptyB]
  · rw [txB, emptySendB]
  · obtain ⟨scratch, udpOut, hLength, hEmit, hBytes⟩ := hNativeEmit
    exact ⟨scratch, udpOut, hLength.trans (congrArg (fun t => 8 + t.val) len), hEmit, hBytes⟩

/-- The complete owned loopback exchange through the public socket and
interface calls at the standard 1500-byte device MTU. An unset TCP host MTU
follows the builder order and is synchronized by the first poll. -/
theorem bare_ip_loopback_owned_udp_exchange
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
    (initialTcpMtu : U32 := 1500#u32) :
    ∃ (fresh configured polled : iface.InterfaceOf 7172#usize 6000#usize)
      (ss one two firstBound bothBound queued sent received : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8),
      iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs fresh bareIpLoopbackCidrs = ok (true, configured) ∧
      StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧
      (initialTcpMtu = 0#u32 → StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss) ∧
      sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory ss = ok (.Ok a, one) ∧
      sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory one = ok (.Ok b, two) ∧
      a ≠ b ∧
      ownedUdpBind two a portA = ok (.Ok (), firstBound) ∧
      ownedUdpBind firstBound b portB = ok (.Ok (), bothBound) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor st (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) → data.length ≤ (udpLimits st).1.val →
        ownedUdpSend bothBound st a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      configured.stack.ip.host.v4_len.val ≤ 4 ∧
      UdpSourceFor configured.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory configured stamp ⟨[], none⟩ queued =
        ok (.SocketStateChanged, polled, ⟨[frame], none⟩, sent) ∧
      sent.tcp.host.device_mtu = configured.cx.device_ip_mtu ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory polled stamp ⟨[frame], none⟩ sent =
        ok (.SocketStateChanged, polled, ⟨[], none⟩, received) ∧
      (∀ output, ownedUdpRecv queued a output = ok (.Err .WouldBlock, queued, output) ∧
        ownedUdpRecv queued b output = ok (.Err .WouldBlock, queued, output)) ∧
      ∀ output : Slice U8, data.length ≤ output.length →
        OwnedUdpReceiveObserved received b output
          ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩ data.val ∧
        ownedUdpRecv received a output = ok (.Err .WouldBlock, received, output) := by
  obtain ⟨fresh, configured, ss, one, two, firstBound, bothBound, queued, _, a, b, _, _, _, _, _, _,
    make, configure, _, _, _, _, _, start, pair, bindA, bindB, send, addresses, picked, missing,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wireRun⟩ :=
    bare_ip_loopback_owned_send_and_sync sources ports ipv4Ids stamp id tcpKey udpKey portA portB nonzeroA nonzeroB
      differentPorts data nonempty fits initialTcpMtu
  obtain ⟨polled, _, sent, _, frame, _,
    _, _, _, _, _, _, _, sentMtu, _, pollSend,
    _, _, _, _, _, _, _, _, _, _, _, _, _, receiveRun, _⟩ := wireRun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, received, pollReceive, read⟩ := receiveRun
  exact ⟨fresh, configured, polled, ss, one, two, firstBound, bothBound, queued, sent, received, a, b, frame,
    make, configure, start, fun mtu => (mtu ▸ start).before_sync, pair.first, pair.second, pair.distinct,
    bindA, bindB, send, addresses, picked, pollSend, sentMtu, pollReceive,
    missing, read⟩

#print axioms bareIpLoopbackOctets
#print axioms bare_ip_loopback_owned_send_and_sync
#print axioms bare_ip_loopback_owned_udp_exchange

end StackGlue.Poll
