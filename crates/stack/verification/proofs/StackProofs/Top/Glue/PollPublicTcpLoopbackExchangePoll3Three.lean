import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeAckTxThree

/-! # Third native bare-IP TCP poll with three allocated arena rows -/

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

structure BareIpLoopbackThreePoll3Outcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1) where
  clientEstab : LoopbackTcpRow
  clientAckMask : clientEstab.incarnation.cold_mask.val &&& 18 = 0
  srvEdge64 : U64
  adv : Bool
  srvEdgeVal : srvEdge64.val = p2.synAckTx.srvNext64.val + 8192
  ackTx : BareIpLoopbackThreeAckTxOutcome p2 clientEstab srvEdge64 adv
  iface3 : ifaceOn! lm im
  ackFrame : Slice U8
  ss3 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll3 :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p2.iface2 loopbackZeroInstant ⟨[p2.synAckFrame], none⟩ p2.ss2 =
      ok (.SocketStateChanged, iface3, ⟨[ackFrame], none⟩, ss3)
  quiet3 : BareIpLoopbackStackQuiet iface3.stack
  iface3Now : iface3.now = loopbackZeroInstant
  iface3Changed : iface3.changed = false
  /-- Nothing went inside the host in this poll. -/
  iface3Turns : iface3.local_turns = 0#u8
  iface3ConfigGen : iface3.stack.config_gen = p2.iface2.stack.config_gen
  ss3ConfigGen : ss3.config_gen = iface3.stack.config_gen
  ss3TcpHost : ss3.tcp.host = ackTx.hostAfter
  ss3NativeTurn : ss3.tcp.host.turn = 2#usize
  ss3TcpRows : ss3.tcp.host.rows =
    loopbackThreeTcpRows p2.synAckTx.serverAfter ackTx.clientQuiet f.closedRow
  ss3TcpDueAt : ss3.tcp.due_at = 0#u64
  ss3TcpInput : ss3.tcp.input = false
  ss3TcpTouched : ss3.tcp.touched = false
  ss3TcpCalled : ss3.tcp.called = false
  ss3TcpReported : ss3.tcp.reported = false
  ss3TcpPending : ss3.tcp.pending = false
  ss3TcpRoomGiven : ss3.tcp.room_given = false
  ss3TcpCount : ss3.tcp.count = 2#usize
  ss3NoUdp : NoUdpSocket ss3.udp
  ss3UdpSendErr : ss3.udp.udp.send_error = none
  ss3UdpDeferredAt : ss3.udp.udp.deferred_at = core.num.U64.MAX
  ss3TcpSet : ss3.tcp.set = opened.ssConnect.tcp.set
  ss3TcpEntries : ss3.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : ackFrame.length = 40
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes ackFrame.val)
  ipIhl : ipDatagram.header.ihl.toNat = 5
  ipTotalLen : ipDatagram.header.totalLength.toNat = 40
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
  ipPayloadAck :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 ackTx.srvAck32)

/-- The third actual public poll receives the second poll's native SYN-ACK
and emits the exact IPv4 pure ACK from the established client. -/
theorem bare_ip_loopback_three_tcp_poll3_with_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (portsDistinct : serverPort ≠ clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR)
    (postSyn : LoopbackClientSynSentAfterTxFields p1.synTx.rowAfter serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64) :
    Nonempty (BareIpLoopbackThreePoll3Outcome p2) := by
  obtain ⟨clientEstab, srvEdge64, adv, hRecv, hSrvEdgeVal, hEstabFields, receiveMask⟩ :=
    bare_ip_loopback_three_tcp_syn_ack_ingress_and_mask p2 portsDistinct postSyn
  have clientAckMask : clientEstab.incarnation.cold_mask.val &&& 18 = 0 := by
    rw [receiveMask, (loopback_three_syn_tx_row_after_fields_and_mask p1).2, f.closedMask, show (0#u8 : U8).val = 0 from rfl, Nat.zero_and]
  let hostRx : AppVecTcpHost :=
    { p2.ss2.tcp.host with
      rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow
      advice_owed := adv }
  let ssRx : AppVecSockets :=
    { p2.ss2 with
      tcp := { p2.ss2.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hostReports : p2.synAckTx.hostAfter.reports_owed = false := by
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.reports_owed = false
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostReportsOwed
  have hHostRxRep : ssRx.tcp.host.reports_owed = false := by
    change p2.ss2.tcp.host.reports_owed = false
    rw [p2.ss2TcpHost]
    exact hostReports
  have hostOwed : p2.synAckTx.hostAfter.owed_len = 0#usize := by
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.owed_len = 0#usize
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostOwedLen
  have hostDef : p2.synAckTx.hostAfter.deferred_mask = 0#u8 := by
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.deferred_mask = 0#u8
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostDeferredMask
  have hPrePull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem p2.iface2
      (tableClocked p2.ss2 0#u64) =
      ok (true, p2.iface2, tableClocked p2.ss2 0#u64) := by
    have hEq : { tableClocked p2.ss2 0#u64 with udp_quiet := true } =
        tableClocked p2.ss2 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked p2.ss2 0#u64) p2.ss2UdpQuiet
    have h := bare_ip_loopback_pull_phase_quiet p2.iface2 (tableClocked p2.ss2 0#u64) p2.quiet2
      hHostRxRep p2.ss2UdpSendErr p2.ss2NoUdp
    rwa [hEq] at h
  have hPull := bare_ip_loopback_pull_phase_quiet p2.iface2 ssRx p2.quiet2
    hHostRxRep p2.ss2UdpSendErr p2.ss2NoUdp
  obtain ⟨ackTx⟩ := bare_ip_loopback_three_tcp_ack_tx p2 clientEstab srvEdge64 adv
    closedWake hSrvEdgeVal hEstabFields
  let ssEgress : AppVecSockets := { ssRx with udp_quiet := true }
  let ssSent : AppVecSockets :=
    { ssEgress with
      tcp := { ssEgress.tcp with host := ackTx.hostAfter, now := 0#u64, input := false, touched := true } }
  let ss3 : AppVecSockets :=
    { ssSent with
      tcp := { ssSent.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have finish : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ssSent =
      ok (true, ss3) := by
    rw [StackEffect.socketSet_finish_egress_poll_unswept (ss := ssSent) p2.ss2NoUdp.leaving]
    unfold sockets.upper.SocketSet.finish_tcp_poll
    rw [show ssSent.tcp.touched = true from rfl, ite_eq_left rfl]
    apply thenOk2 (a := ssSent.tcp.entries) (b := (ssSent.tcp.epoch, false))
      (by rw [show ssSent.tcp.room_given = false from p2.ss2TcpRoomGiven,
        ite_eq_right (by decide : ¬ false = true)])
    simp [ss3, ssSent, ssEgress, ssRx, p2.ss2TcpCalled, p2.ss2TcpReported, p2.ss2TcpRoomGiven, p2.ss2TcpPending]
  have egressHost : ssEgress.tcp.host =
      { p2.synAckTx.hostAfter with
        rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow
        advice_owed := adv } := by
    change hostRx = _
    unfold hostRx
    rw [p2.ss2TcpHost]
  have hEgress := bare_ip_loopback_egress_one_tcp_frame_multi p2.iface2 ssEgress ss3
    ackTx.hostPrep ackTx.hostAfter p2.synAckTx.serverAfter ackTx.clientQuiet (some f.closedRow)
    loopbackAckIpSend 20#usize 40#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 ackTx.srvAck32)) true true p2.quiet2 rfl
    rfl rfl (by unfold loopbackAckIpSend loopbackSynIpSend PROTOCOL; rfl)
    rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
    (by rw [egressHost]; exact ackTx.prepareAck) ackTx.emitAck
    (by rw [ackTx.hostAfterEq]; rfl)
    (by rw [ackTx.hostAfterEq]; exact hostOwed)
    (by rw [ackTx.hostAfterEq]; exact hostDef)
    (by rw [ackTx.hostAfterEq]; exact hostReports) ackTx.prepareQuiet finish
  obtain ⟨ip3, ackFrame, d3, hFin, hQuiet3, hFLen, hEnc3, hIhl3, hTot3, hTos3, hId3, hDf3,
      hMf3, hOff3, hTtl3, hPr3, hSrc3, hDst3, hOpts3, hPay3⟩ := hEgress
  let iface3 : ifaceOn! lm im :=
    { p2.iface2 with local_turns := 0#u8, stack := { p2.iface2.stack with ip := ip3, turn := .Second } }
  have hPoll3 :=
    bare_ip_loopback_poll_synced p2.iface2 p2.iface2 p2.iface2 iface3
      ⟨[p2.synAckFrame], none⟩ ⟨[], none⟩ ⟨[ackFrame], none⟩ p2.ss2 _ ssRx ssEgress ss3
      true true .SocketStateChanged p2.quiet2 p2.iface2Now p2.iface2Changed p2.ss2ConfigGen
      (by
        rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.micros = 0#u64
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostMicros) hPrePull hRecv hPull hFin
  exact ⟨{
    clientEstab, clientAckMask, srvEdge64, adv, srvEdgeVal := hSrvEdgeVal,
    ackTx, iface3, ackFrame, ss3, ipDatagram := d3,
    poll3 := hPoll3, quiet3 := hQuiet3,
    iface3Now := p2.iface2Now, iface3Changed := p2.iface2Changed, iface3Turns := rfl,
    iface3ConfigGen := rfl, ss3ConfigGen := p2.ss2ConfigGen,
    ss3TcpHost := rfl,
    ss3NativeTurn := by change ackTx.hostAfter.turn = _; rw [ackTx.hostAfterEq],
    ss3TcpRows := by change ackTx.hostAfter.rows = _; rw [ackTx.hostAfterEq],
    ss3TcpDueAt := rfl,
    ss3TcpInput := rfl, ss3TcpTouched := rfl, ss3TcpCalled := rfl, ss3TcpReported := rfl,
    ss3TcpPending := p2.ss2TcpPending, ss3TcpRoomGiven := p2.ss2TcpRoomGiven,
    ss3TcpCount := p2.ss2TcpCount, ss3NoUdp := p2.ss2NoUdp,
    ss3UdpSendErr := p2.ss2UdpSendErr, ss3UdpDeferredAt := p2.ss2UdpDeferredAt,
    ss3TcpSet := p2.ss2TcpSet,
    ss3TcpEntries := p2.ss2TcpEntries,
    frameLen := hFLen, ipv4Encodes := hEnc3, ipIhl := hIhl3, ipTotalLen := hTot3,
    ipTos := hTos3, ipId := hId3, ipDf := hDf3, ipMf := hMf3, ipFragOff := hOff3,
    ipTtl := hTtl3, ipProto := hPr3, ipSrc := hSrc3, ipDst := hDst3, ipOptions := hOpts3,
    ipPayloadAck := hPay3 }⟩

/-- The third public poll consumes the exact reached SYN-ACK and emits the
native ACK, using the client row of the first public poll. -/
theorem bare_ip_loopback_three_tcp_poll3
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (portsDistinct : serverPort ≠ clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR) :
    Nonempty (BareIpLoopbackThreePoll3Outcome p2) :=
  bare_ip_loopback_three_tcp_poll3_with_fields p2 portsDistinct closedWake
    (loopback_three_syn_tx_row_after_fields p1)

#print axioms bare_ip_loopback_three_tcp_poll3_with_fields
#print axioms bare_ip_loopback_three_tcp_poll3

end StackGlue.Poll
