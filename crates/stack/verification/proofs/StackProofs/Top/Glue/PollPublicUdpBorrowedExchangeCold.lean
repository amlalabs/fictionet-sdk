import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdSync
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePoll1
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIngress
import StackProofs.Top.Glue.PollToldSockets

/-! # One datagram between two borrowed sockets of the bare-IP loopback

From the constructors, in the order a program calls them: `add_udp` twice, a wildcard `bind` twice, `set_ip_addrs`, which
tells the sockets of `192.0.2.1/32`, and a `send_slice` of at most 1452 octets. A `recv_slice` before a poll finds nothing on
either socket. The first poll writes the datagram to the device in one IPv4 packet (`borrowed_udp_told_poll1_egress`), and
the second takes it back and queues its octets on the second socket, which reads them once, with the sender's address and
port (`standard_borrowed_cold_udp_bare_ip_loopback_exchange`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem cold_row_of_same_table (s₁ s₂ : AppBorrowSockets) (h : sockets.UdpHandle) (idx : Usize)
    (hEnt : s₂.udp.entries = s₁.udp.entries)
    (hRow : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₁.udp h = ok (.Ok idx)) :
    sockets.udp.UdpSockets.row_of borrowUdpSockMem s₂.udp h = ok (.Ok idx) := by
  unfold sockets.udp.UdpSockets.row_of at hRow ⊢
  rw [hEnt]
  exact hRow

theorem borrowed_udp_told_poll1_egress
    {s0 iface1 : ifaceOn! lm im}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : fictionet_core.Time}
    (cfg : BareIpLoopbackConfigured arenas ipArenas s0 iface1 sources ports ipv4Ids stamp)
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState} {ss s₁ s₂ s₃ s₄ : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    {a b : sockets.UdpHandle} {portA portB : U16} (pair : BorrowedBoundPair ss s₁ s₂ s₃ s₄ a b portA portB)
    {qTx : Queue (Slice Meta) (Slice U8)} {m : Meta} {met : Slice Meta} {pay data : Slice U8}
    (view : UdpQueue.View bMetaRead bPayRead qTx [m] met pay)
    (hLoc : m.local = .V4 borrowedBareIpLoopbackOctets) (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hPort : m.port = portB) (hLen : m.len = data.len) (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want .NONE)
    (hOct : UdpQueue.octetsOf pay.val m = data.val) (hFit : data.length ≤ 1452) :
    ∃ iface2 s₆ pkt udpOut d, s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      Poll1EgressOut iface1 iface2 (loopbackAddressed iface1 s₄
        (mkSlice [{ borrowedBoundRow portA .Held with tx := qTx }, borrowedBoundRow portB .Held] (by simp))
        iface1.stack.config_gen) s₆ pkt udpOut data portA portB d := by
  let queued := loopbackAddressed iface1 s₄
    (mkSlice [{ borrowedBoundRow portA .Held with tx := qTx }, borrowedBoundRow portB .Held] (by simp))
    iface1.stack.config_gen
  let set := clockedSockets queued iface1.stack.last_now iface1.clockMicros
  have tcp : s₄.tcp = ss.tcp := (congrArg sockets.SocketSet.tcp pair.rest).trans rfl
  have len : m.len.val = data.length := congrArg UScalar.val hLen
  have own : resolved m.local set.udp.udp.source4 set.udp.udp.source6 = ok (.V4 borrowedBareIpLoopbackOctets) := by
    rw [hLoc, ← borrowedBareIpLoopbackOctets_to_be_bytes]
    exact bare_ip_loopback_own_resolved _ _
  have sendable := borrow_udp_sendable set.udp.udp m rfl hLoc hRem
  have noError : set.udp.udp.send_error = none := by
    change s₄.udp.udp.send_error = _; rw [pair.udp₄]; exact start.udpSendErr
  have noDeferred : set.udp.udp.deferred_at = core.num.U64.MAX := by
    change s₄.udp.udp.deferred_at = _; rw [pair.udp₄]; exact start.udpDeferredAt
  have lone := (borrow_two_rows (rows := set.udp.udp.rows)).2 rfl |>.only_send (s := set.udp.udp) view rfl rfl noError
    noDeferred
  have pull (quiet : Bool) := borrow_pull_phase_queued (iface1 := iface1) (sSync := { set with udp_quiet := quiet })
    cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax cfg.generationEq
    (by change s₄.tcp.host.reports_owed = _; rw [tcp]; exact start.tcpReportsOwed)
    (by change s₄.tcp.host.deferred_mask = _; rw [tcp]; exact start.tcpDeferredMask) pair.count lone hEnt sendable
  have receive : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface1 iface1.now ⟨[], none⟩ { set with udp_quiet := false } =
      ok (false, iface1, ⟨[], none⟩, { set with udp_quiet := false }) :=
    (receive_frames_loop_iff true false bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1.now iface1 ⟨[], none⟩ _ false _).mpr (.stop rfl)
  obtain ⟨link', hostNow, s₆, qTxEmpty, pkt, udpOut, d, hLinkShape, hFinishCycle,
    hGen6, hTcpHost6, hDue6, hIn6, hPend6, hCall6, hRep6, hRg6, hEnt6, hCnt6, hLeaving6, hSet6,
    hSE6, hDef6, hTurn6, hQEmptyLen, hRows6,
    hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto,
    hSrc, hDst, hOpts, hPay, hUdpEnc, _⟩ :=
    borrow_poll1_finish_cycle iface1 { set with udp_quiet := false } qTx m met pay data portA portB
      (by rw [cfg.ipConfig]; rfl) cfg.mediumIp cfg.linkOwedLen cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax cfg.turnEq
          cfg.lookupsEq cfg.own cfg.ipV4Len cfg.ipV4Head
      (by rw [cfg.ipConfig]; rfl) cfg.ipLast4 cfg.ipRedirect4 cfg.ipRoutes4Len cfg.ipRoutes6Len
      cfg.ipOwesNone cfg.ipHasPmtu4 cfg.ipHasPmtu6 cfg.ipPayloadMax4 cfg.ipWantWake
      cfg.ipReasmEarliest
      (by change s₄.tcp.host.rows = _; rw [tcp]; exact start.tcpRows)
      (by change s₄.tcp.host.owed_len = _; rw [tcp]; exact start.tcpOwedLen)
      (by change s₄.tcp.host.deferred_mask = _; rw [tcp]; exact start.tcpDeferredMask)
      (by change s₄.tcp.host.prepared = _; rw [tcp]; exact start.tcpPrepared) rfl rfl
      (by change s₄.tcp.pending = _; rw [tcp]; exact start.tcpPending)
      (by change s₄.tcp.called = _; rw [tcp]; exact start.tcpCalled)
      (by change s₄.tcp.reported = _; rw [tcp]; exact start.tcpReported)
      (by change s₄.tcp.host.reports_owed = _; rw [tcp]; exact start.tcpReportsOwed)
      (by change s₄.tcp.room_given = _; rw [tcp]; exact start.tcpRoomGiven)
      pair.count pair.leaving rfl own sendable noError noDeferred view hRem hPort hEnt hOct len hFit
  let st2 : stackOn! lm im :=
    { iface1.stack with
      link := link',
      ip := { iface1.stack.ip with host := { iface1.stack.ip.host with
        now := hostNow, last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
        last4_until := core.num.U64.MAX } },
      turn := .First, sent := true }
  let iface2 : ifaceOn! lm im := { iface1 with local_turns := 0#u8, stack := st2 }
  have hPoll1 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1 iface1.now ⟨[], none⟩ queued = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) := by
    rw [poll_dispatch, cfg.mediumIp]
    rw [poll_medium_dispatch true bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1 iface1 iface1 iface1.now iface1.now ⟨[], none⟩ queued
      (borrow_advance_time_same iface1) (by simp [cfg.changedFalse])]
    rw [show (queued.config_gen != iface1.stack.config_gen) = false from bne_self_eq_false _, ite_eq_right (by decide)]
    apply thenOk (pull queued.udp_quiet)
    apply thenOk receive
    apply thenOk (pull false)
    exact hFinishCycle
  have hLinkMed : link'.medium = .Ip := by rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.mediumIp
  have hLinkRL : link'.receive_limit = core.num.Usize.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.receiveLimit
  have hLinkOL : link'.owed_len = 0#usize := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkOwedLen
  have hLinkOUL : link'.owed_up_len = 0#usize := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkOwedUpLen
  have hLinkDue : link'.due = core.num.U64.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkDue
  have hLinkArpDue : link'.arp_due = core.num.U64.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkArpDue
  refine ⟨iface2, s₆, pkt, udpOut, d, by rw [hTcpHost6],
    ⟨hPoll1, rfl, cfg.changedFalse, hLinkMed, hLinkRL, hLinkOL, hLinkOUL, hLinkDue, hLinkArpDue,
      cfg.stackLinkDue, rfl, cfg.lastNowLeMax,
      hGen6, cfg.generationEq, rfl, cfg.lookupsEq, cfg.own, cfg.ipConfig, cfg.ipV4Len, cfg.ipV4Head, cfg.ipV6Len,
      cfg.ipOwesNone, cfg.ipRoutes4Len, cfg.ipRoutes6Len, cfg.ipHasPmtu4, cfg.ipHasPmtu6,
      cfg.ipWantWake, cfg.ipGroups4Len, cfg.ipAcquiring4, cfg.ipReasmEarliest,
      by rw [hTcpHost6]; change s₄.tcp.host.rows = _; rw [tcp]; exact start.tcpRows,
      by rw [hTcpHost6]; change s₄.tcp.host.owed_len = _; rw [tcp]; exact start.tcpOwedLen,
      by rw [hTcpHost6]; change s₄.tcp.host.deferred_mask = _; rw [tcp]; exact start.tcpDeferredMask,
      by rw [hTcpHost6]; change s₄.tcp.host.prepared = _; rw [tcp]; exact start.tcpPrepared,
      by rw [hTcpHost6]; change s₄.tcp.host.reports_owed = _; rw [tcp]; exact start.tcpReportsOwed,
      hDue6, hIn6, hPend6, hCall6, hRep6, hRg6, hEnt6, hCnt6, hLeaving6, hSet6,
      hSE6, hDef6, hTurn6, ⟨qTxEmpty, hQEmptyLen, hRows6⟩,
      hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto, hSrc, hDst,
      hOpts, hPay, hUdpEnc⟩⟩

/-- The exchange, for any keys, any two ports and any data that fits. -/
theorem standard_borrowed_cold_udp_bare_ip_loopback_exchange (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (nonempty : 0 < data.length)
    (fits : data.length ≤ 1452) (outFits : data.length ≤ out.length) :
    ∃ (iface0 iface1 iface2 iface3 : ifaceOn! lm im)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ told queued s₆ s₇ s₈ : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (pkt udpOut buf : Slice U8) (count : Usize)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      BareIpLoopbackConfigured arenas ipArenas iface0 iface1 sources ports ipv4Ids stamp ∧
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss ∧
      BorrowedBoundPair ss s₁ s₂ s₃ s₄ hA hB portA portB ∧
      -- The word of the address.
      TellsFirst borrowTcpSocketsMemory borrowUdpSockMem iface1 s₄ told ∧
      (∀ (im : IpMemory) (i : ifaceOn! lm im), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 borrowedBareIpLoopbackOctets) (some (.V4 borrowedBareIpLoopbackOctets)) →
        Stack.reaches lm.mem im.mem i.stack (.V4 borrowedBareIpLoopbackOctets) (.V4 borrowedBareIpLoopbackOctets) = ok true → data.length ≤ (udpLimits i.stack).1.val →
        borrowedUdpSend told i hA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      iface1.stack.ip.host.v4_len.val ≤ 4 ∧
      UdpSourceFor iface1.stack (.V4 borrowedBareIpLoopbackOctets) (some (.V4 borrowedBareIpLoopbackOctets)) ∧
      Stack.reaches lm.mem im.mem iface1.stack (.V4 borrowedBareIpLoopbackOctets) (.V4 borrowedBareIpLoopbackOctets) = ok true ∧
      -- Before a poll neither socket has anything to read.
      borrowedUdpRecv queued hA out = ok (.Err .WouldBlock, queued, out) ∧
      borrowedUdpRecv queued hB out = ok (.Err .WouldBlock, queued, out) ∧
      -- The first poll writes the frame.
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface1 iface1.now ⟨[], none⟩ queued = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
      s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.protocol.toNat = 17 ∧
      d.payload = wire udpOut.val ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
      udpOut.val.drop 8 = data.val ∧
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
            (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
        ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) ∧
      -- The second takes it back.
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface2 iface2.now ⟨[pkt], none⟩ s₆ = ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) ∧
      -- The sender does not read its own datagram, and the receiver reads it once.
      borrowedUdpRecv s₇ hA out = ok (.Err .WouldBlock, s₇, out) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₇ hA out dest data.val) ∧
      borrowedUdpRecv s₇ hB out =
        ok (.Ok (count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩,
          some (.V4 borrowedBareIpLoopbackOctets)⟩), s₈, buf) ∧
      count.val = data.length ∧
      buf.val.take count.val = data.val ∧
      BorrowedUdpReceiveObserved s₇ hB out
        ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩, some (.V4 borrowedBareIpLoopbackOctets)⟩
        data.val ∧
      borrowedUdpRecv s₈ hB out = ok (.Err .WouldBlock, s₈, out) := by
  obtain ⟨iface0, iface1, cfg⟩ := bare_ip_loopback_configured room ipRoom sources ports ipv4Ids stamp
  obtain ⟨tcpHost, udpState, ss, start⟩ := standard_borrowed_socket_start_before_sync id tcpKey udpKey
  obtain ⟨s₁, s₂, s₃, s₄, hA, hB, pair⟩ :=
    standard_borrowed_cold_udp_pair_bind start portA portB nonzeroA nonzeroB distinctPorts
  have tcp : s₄.tcp = ss.tcp := (congrArg sockets.SocketSet.tcp pair.rest).trans rfl
  have sync := borrow_cold_sync_sockets_slow cfg (s := clockedSockets s₄ iface1.stack.last_now iface1.clockMicros)
    (portA := portA) (portB := portB) (by change s₄.udp.udp.rows = _; rw [pair.udp₄])
    ((congrArg sockets.SocketSet.config_gen pair.rest).trans start.configGen)
    (by change s₄.udp.udp.deferred_at = _; rw [pair.udp₄]; exact start.udpDeferredAt)
    (by change s₄.tcp.host.deferred_mask = _; rw [tcp]; exact start.tcpDeferredMask)
  have pull := borrow_pull_phase_empty (rowA := borrowedBoundRow portA .Held) (rowB := borrowedBoundRow portB .Held)
    (ss := loopbackTold iface1 (clockedSockets s₄ iface1.stack.last_now iface1.clockMicros) _ iface1.stack.config_gen)
    cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax cfg.generationEq
    (by change s₄.tcp.host.reports_owed = _; rw [tcp]; exact start.tcpReportsOwed)
    (by change s₄.tcp.host.deferred_mask = _; rw [tcp]; exact start.tcpDeferredMask) rfl
    (by change s₄.udp.udp.send_error = _; rw [pair.udp₄]; exact start.udpSendErr) rfl rfl
  obtain ⟨qTx, m, met, pay, send, view, loc, remote, port, len, entry, octets⟩ :=
    borrowed_first_send (s := loopbackAddressed iface1 s₄ _ iface1.stack.config_gen) (a := hA) (portA := portA) (check4 := .Held)
      pair.entries pair.lookupA rfl nonzeroA borrowedBareIpLoopbackOctets borrowedBareIpLoopbackOctets
      (by simp only [remoteGiven, borrowedBareIpLoopbackOctets_from_be_bytes]; decide) portB nonzeroB data nonempty fits
      (ite_eq_left borrowedBareIpLoopbackOctets_from_be_bytes) (by simp)
  obtain ⟨iface2, s₆, pkt, udpOut, d, mtu, p1⟩ :=
    borrowed_udp_told_poll1_egress cfg start pair view loc remote port len entry octets fits
  have hUdpDrop8 : udpOut.val.drop 8 = data.val := by
    obtain ⟨_, _, _, x, hEq, _⟩ := p1.udpEnc
    apply UdpLayerRfc.octs_inj
    rw [List.map_drop]
    change (wire udpOut.val).drop 8 = wire data.val
    rw [hEq, Udp.layout_eq]
    change List.drop Udp.headerLen _ = _
    exact List.drop_left' (Udp.length_headerBytes _)
  obtain ⟨iface3, s₇, qTxEmpty, qRx1, mRx, metRx, payRx,
    hPoll2, hEnt7, _, hRows7, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩ :=
    borrowed_udp_loopback_poll2_ingress p1 distinctPorts nonzeroB fits
  have hRowA7 := cold_row_of_same_table _ s₇ hA 0#usize hEnt7 pair.lookupA
  have hRowB7 := cold_row_of_same_table _ s₇ hB 1#usize hEnt7 pair.lookupB
  have hReadA7 : s₇.udp.udp.rows.val[(0#usize : Usize).val]? =
      some { borrowedBoundRow portA .Held with tx := qTxEmpty } := by rw [hRows7]; simp [mkSlice_val]
  have hReadB7 : s₇.udp.udp.rows.val[(1#usize : Usize).val]? =
      some { borrowedBoundRow portB .Held with rx := qRx1 } := by rw [hRows7]; simp [mkSlice_val]
  have hDataNeNil : UdpQueue.octetsOf payRx.val mRx ≠ [] := by
    rw [hMRxOct]; intro hNil
    have : data.length = 0 := by simpa [Slice.length] using congrArg List.length hNil
    omega
  obtain ⟨count, s₈, buf, hRecvB7, hCountEq, hPrefix, hObsB7, hRecvB8⟩ :=
    borrowed_udp_recv_observed_and_drained s₇ hB 1#usize _ mRx metRx payRx out
      hRowB7 hReadB7 hRxView hMRxEnt hDataNeNil (by rw [hMRxOct]; exact outFits)
  rw [hMRxRem, hMRxPort, hMRxLoc] at hRecvB7 hObsB7
  rw [hMRxOct] at hCountEq hPrefix hObsB7
  exact ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, _, _, s₆, s₇, s₈, hA, hB, pkt, udpOut, buf,
    count, d, cfg, start, pair, ⟨_, _, sync, pull⟩, send, by rw [cfg.ipV4Len]; decide,
    borrowedBareIpLoopbackOctets_to_be_bytes ▸ bare_ip_loopback_picks_own cfg.ipV4Len cfg.ipV4Head _,
    borrowedBareIpLoopbackOctets_to_be_bytes ▸ bare_ip_loopback_reaches_own cfg.ipV4Len cfg.ipV4Head (by rw [cfg.ipConfig]; rfl),
    borrowed_udp_recv_empty _ hA 0#usize _ out pair.lookupA (by simp [mkSlice_val]; rfl) rfl,
    borrowed_udp_recv_empty _ hB 1#usize _ out pair.lookupB (by simp [mkSlice_val]; rfl) rfl,
    p1.poll1, mtu, p1.ipEnc, p1.ipSrc, p1.ipDst, p1.ipProto, p1.ipPay, p1.pktDrop20, hUdpDrop8, p1.udpEnc, hPoll2,
    borrowed_udp_recv_empty s₇ hA 0#usize _ out hRowA7 hReadA7 rfl,
    fun dest => borrowed_udp_empty_no_observation s₇ hA 0#usize _ out dest data.val hRowA7 hReadA7 rfl,
    hRecvB7, hCountEq, hPrefix, hObsB7, hRecvB8⟩

#print axioms standard_borrowed_cold_udp_bare_ip_loopback_exchange

end StackGlue.Poll
