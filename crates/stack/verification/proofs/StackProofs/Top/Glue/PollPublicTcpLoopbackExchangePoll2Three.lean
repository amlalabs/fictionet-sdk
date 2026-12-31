import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRxThree

/-! # Second native bare-IP TCP poll with three allocated arena rows -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

structure BareIpLoopbackThreePoll2Outcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
      {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) where
  serverSynRcvd : LoopbackTcpRow
  serverReports : serverSynRcvd.reports = conn.Reports.EMPTY
  serverInputHot : serverSynRcvd.incarnation.cold_mask.val &&& 19 = 0
  serverColdTx : TcpLayerTopInv.coldTx serverSynRcvd = false
  serverColdRx : TcpLayerTopInv.coldRx serverSynRcvd = false
  cliIss64 : U64
  cliNext64 : U64
  cliEdge64 : U64
  cliIssVal : cliIss64.val = seq.CYCLE.val + p1.synTx.iss32.val
  cliNextVal : cliNext64.val = cliIss64.val + 1
  cliEdgeVal : cliEdge64.val = cliNext64.val + 8192
  synAckTx :
    BareIpLoopbackNativeSynAckTxOutcome p1.ss1.tcp.host p1.synTx.rowAfter
      (some f.closedRow) p1.synTx.iss32 serverPort clientPort serverSynRcvd cliNext64 cliEdge64
  iface2 : ifaceOn! lm im
  synAckFrame : Slice U8
  ss2 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll2 :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p1.iface1 loopbackZeroInstant ⟨[p1.synFrame], none⟩ p1.ss1 =
      ok (.SocketStateChanged, iface2, ⟨[synAckFrame], none⟩, ss2)
  quiet2 : BareIpLoopbackStackQuiet iface2.stack
  iface2Now : iface2.now = loopbackZeroInstant
  iface2Changed : iface2.changed = false
  iface2ConfigGen : iface2.stack.config_gen = p1.iface1.stack.config_gen
  ss2ConfigGen : ss2.config_gen = iface2.stack.config_gen
  ss2TcpHost : ss2.tcp.host = synAckTx.hostAfter
  ss2NativeTurn : ss2.tcp.host.turn = 1#usize
  ss2TcpRows : ss2.tcp.host.rows =
    loopbackThreeTcpRows synAckTx.serverAfter p1.synTx.rowAfter f.closedRow
  ss2TcpDueAt : ss2.tcp.due_at = 0#u64
  ss2TcpInput : ss2.tcp.input = false
  ss2TcpTouched : ss2.tcp.touched = false
  ss2TcpCalled : ss2.tcp.called = false
  ss2TcpReported : ss2.tcp.reported = false
  ss2TcpPending : ss2.tcp.pending = false
  ss2TcpRoomGiven : ss2.tcp.room_given = false
  ss2TcpCount : ss2.tcp.count = 2#usize
  ss2NoUdp : NoUdpSocket ss2.udp
  ss2UdpSendErr : ss2.udp.udp.send_error = none
  ss2UdpDeferredAt : ss2.udp.udp.deferred_at = core.num.U64.MAX
  ss2UdpQuiet : ss2.udp_quiet = true
  ss2TcpSet : ss2.tcp.set = opened.ssConnect.tcp.set
  ss2TcpEntries : ss2.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : synAckFrame.length = 52
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes synAckFrame.val)
  ipIhl : ipDatagram.header.ihl.toNat = 5
  ipTotalLen : ipDatagram.header.totalLength.toNat = 52
  ipTos : ipDatagram.header.tos.toNat = 0
  ipId : ipDatagram.header.identification.toNat = 0
  ipDf : ipDatagram.header.df = true
  ipMf : ipDatagram.header.mf = false
  ipFragOff : ipDatagram.header.fragmentOffset.toNat = 0
  ipTtl : ipDatagram.header.ttl.toNat = 64
  ipProto : ipDatagram.header.protocol.toNat = 6
  ipSrc : ipDatagram.header.src.toNat = bareIpLoopbackCidr.address.val
  ipDst : ipDatagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  ipOptions : ipDatagram.header.options = []
  ipPayloadSynAck :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort synAckTx.srvIss32 synAckTx.cliAck32)

/-- The second actual public poll consumes the first poll's emitted frame and
returns the exact native 52-byte SYN-ACK, with slot 2 closed and unused. -/
theorem bare_ip_loopback_three_tcp_poll2
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) (portsDistinct : serverPort ≠ clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR) :
    ∃ p2 : BareIpLoopbackThreePoll2Outcome p1,
      BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter p2.synAckTx.srvNext64 ∧
      p2.synAckTx.serverAfter.early.len = 0#usize ∧
      p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR ∧
      BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter := by
  obtain ⟨serverSynRcvd, cliIss64, cliNext64, cliEdge64, hRecv, hCliIss, hCliNext, hCliEdge,
      hReady, hEarly, hKeepAlive, hStorage, hHot, hReports⟩ :=
    bare_ip_loopback_three_tcp_syn_ingress_with_mask_and_reports p1 portsDistinct
  let hostRx : AppVecTcpHost :=
    { p1.ss1.tcp.host with rows := loopbackThreeTcpRows serverSynRcvd p1.synTx.rowAfter f.closedRow }
  let ssRx : AppVecSockets :=
    { p1.ss1 with
      tcp := { p1.ss1.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hostClock : p1.ss1.tcp.host.clock = 0#u64 := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostClock
  have hostOwed : p1.ss1.tcp.host.owed_len = 0#usize := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostOwedLen
  have hostDef : p1.ss1.tcp.host.deferred_mask = 0#u8 := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostDeferredMask
  have hostKey : p1.ss1.tcp.host.key = tcpKey := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostKey
  have hostReports : ssRx.tcp.host.reports_owed = false := by
    change p1.ss1.tcp.host.reports_owed = false
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostReportsOwed
  have hPrePull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem p1.iface1
      (tableClocked p1.ss1 0#u64) =
      ok (true, p1.iface1, tableClocked p1.ss1 0#u64) := by
    have hEq : { tableClocked p1.ss1 0#u64 with udp_quiet := true } =
        tableClocked p1.ss1 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked p1.ss1 0#u64) p1.ss1UdpQuiet
    have h := bare_ip_loopback_pull_phase_quiet p1.iface1 (tableClocked p1.ss1 0#u64) p1.quiet1
      hostReports p1.ss1UdpSendErr p1.ss1NoUdp
    rwa [hEq] at h
  have hPull := bare_ip_loopback_pull_phase_quiet p1.iface1 ssRx p1.quiet1
    hostReports p1.ss1UdpSendErr p1.ss1NoUdp
  have spareQuiet : ∀ spare, some f.closedRow = some spare →
      spare.incarnation.state = .Closed ∧ spare.owes = false ∧
        spare.incarnation.timers.wake = seq.FAR := by
    intro spare same
    obtain rfl := Option.some.inj same
    exact ⟨f.closedState, f.closedOwes, closedWake⟩
  obtain ⟨synAckTx, hServer, hAfterStorage⟩ :=
    bare_ip_loopback_native_syn_ack_tx p1.ss1.tcp.host p1.synTx.rowAfter (some f.closedRow)
      p1.synTx.iss32 serverPort clientPort tcpKey hostClock hostOwed hostDef p1.ss1NativeTurn hostKey
      p1.synTx.afterWake p1.synTx.afterOwes spareQuiet serverSynRcvd cliIss64 cliNext64 cliEdge64
      hCliIss hCliNext hCliEdge hReady
  let ssEgress : AppVecSockets := { ssRx with udp_quiet := true }
  let ssSent : AppVecSockets :=
    { ssEgress with
      tcp := { ssEgress.tcp with host := synAckTx.hostAfter, now := 0#u64, input := false, touched := true } }
  let ss2 : AppVecSockets :=
    { ssSent with
      tcp := { ssSent.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have finish : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ssSent =
      ok (true, ss2) := by
    rw [StackEffect.socketSet_finish_egress_poll_unswept (ss := ssSent) p1.ss1NoUdp.leaving]
    unfold sockets.upper.SocketSet.finish_tcp_poll
    rw [show ssSent.tcp.touched = true from rfl, ite_eq_left rfl]
    apply thenOk2 (a := ssSent.tcp.entries) (b := (ssSent.tcp.epoch, false))
      (by rw [show ssSent.tcp.room_given = false from p1.ss1TcpRoomGiven,
        ite_eq_right (by decide : ¬ false = true)])
    simp [ss2, ssSent, ssEgress, ssRx, p1.ss1TcpCalled, p1.ss1TcpReported, p1.ss1TcpRoomGiven, p1.ss1TcpPending]
  have hEgress := bare_ip_loopback_egress_one_tcp_frame_multi p1.iface1 ssEgress ss2
    synAckTx.hostPrep synAckTx.hostAfter synAckTx.serverAfter p1.synTx.rowAfter (some f.closedRow)
    loopbackSynIpSend 32#usize 52#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackSynAckSpec serverPort clientPort synAckTx.srvIss32 synAckTx.cliAck32)) true true p1.quiet1 rfl
    rfl rfl (by unfold loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 32#usize 52#usize rfl) (by decide)
    synAckTx.prepareSynAck synAckTx.emitSynAck
    (by rw [synAckTx.hostAfterEq]; rfl)
    (by rw [synAckTx.hostAfterEq]; exact hostOwed)
    (by rw [synAckTx.hostAfterEq]; exact hostDef)
    (by rw [synAckTx.hostAfterEq]; exact hostReports)
    synAckTx.prepareQuiet finish
  obtain ⟨ip2, synAckFrame, d2, hFin, hQuiet2, hFLen, hEnc2, hIhl2, hTot2, hTos2, hId2, hDf2,
      hMf2, hOff2, hTtl2, hPr2, hSrc2, hDst2, hOpts2, hPay2⟩ := hEgress
  let iface2 : ifaceOn! lm im :=
    { p1.iface1 with local_turns := 0#u8, stack := { p1.iface1.stack with ip := ip2, turn := .Second } }
  have hPoll2 :=
    bare_ip_loopback_poll_synced p1.iface1 p1.iface1 p1.iface1 iface2
      ⟨[p1.synFrame], none⟩ ⟨[], none⟩ ⟨[synAckFrame], none⟩ p1.ss1 _ ssRx ssEgress ss2
      true true .SocketStateChanged p1.quiet1 p1.iface1Now p1.iface1Changed p1.ss1ConfigGen
      (by rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostMicros) hPrePull hRecv hPull hFin
  exact ⟨{
    serverSynRcvd, serverReports := hReports.trans f.closed_reports, serverInputHot := hHot,
    serverColdTx := hReady.nativeColdTx, serverColdRx := hReady.nativeColdRx,
    cliIss64, cliNext64, cliEdge64,
    cliIssVal := hCliIss, cliNextVal := hCliNext, cliEdgeVal := hCliEdge,
    synAckTx, iface2, synAckFrame, ss2, ipDatagram := d2,
    poll2 := hPoll2, quiet2 := hQuiet2,
    iface2Now := p1.iface1Now, iface2Changed := p1.iface1Changed,
    iface2ConfigGen := rfl, ss2ConfigGen := p1.ss1ConfigGen,
    ss2TcpHost := rfl,
    ss2NativeTurn := by change synAckTx.hostAfter.turn = _; rw [synAckTx.hostAfterEq],
    ss2TcpRows := by change synAckTx.hostAfter.rows = _; rw [synAckTx.hostAfterEq]; rfl,
    ss2TcpDueAt := rfl,
    ss2TcpInput := rfl, ss2TcpTouched := rfl, ss2TcpCalled := rfl, ss2TcpReported := rfl,
    ss2TcpPending := p1.ss1TcpPending, ss2TcpRoomGiven := p1.ss1TcpRoomGiven,
    ss2TcpCount := p1.ss1TcpCount, ss2NoUdp := p1.ss1NoUdp,
    ss2UdpSendErr := p1.ss1UdpSendErr, ss2UdpDeferredAt := p1.ss1UdpDeferredAt,
    ss2UdpQuiet := rfl,
    ss2TcpSet := p1.ss1TcpSet,
    ss2TcpEntries := p1.ss1TcpEntries,
    frameLen := hFLen, ipv4Encodes := hEnc2, ipIhl := hIhl2, ipTotalLen := hTot2,
    ipTos := hTos2, ipId := hId2, ipDf := hDf2, ipMf := hMf2, ipFragOff := hOff2,
    ipTtl := hTtl2, ipProto := hPr2, ipSrc := hSrc2, ipDst := hDst2, ipOptions := hOpts2,
    ipPayloadSynAck := hPay2 }, hServer, hServer.earlyLen.trans hEarly,
    hServer.lastKeepAlive.trans hKeepAlive, hAfterStorage hStorage⟩

#print axioms bare_ip_loopback_three_tcp_poll2

end StackGlue.Poll
