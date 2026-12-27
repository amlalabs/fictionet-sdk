import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRxNative

/-! Native SYN receive specializations for the loopback fixtures. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

theorem bare_ip_loopback_tcp_syn_rx_in_table_with_mask
    (host : AppVecTcpHost) (listenRow clientRow closedRow : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16) (clientIss : U32)
    (hostRows : host.rows = loopbackSynTable listenRow clientRow extra)
    (hostClock : host.clock = 0#u64) (hostCookies : host.cookies = none)
    (findListener : Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort = ok (some 0#usize))
    (serverState : listenRow.incarnation.state = .Listen)
    (listenCall : ∃ rowL0,
      user.Conn.open_passive bRef bMut eRef eMut closedRow serverPort .Any 1#u64 =
        ok (.Ok (), rowL0) ∧
      listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } })
    (closedState : closedRow.incarnation.state = .Closed)
    (closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf)
    (closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedReset : closedRow.reset = .None) (closedResend : closedRow.incarnation.resend = .No)
    (closedPending : closedRow.reports.pending = false) (closedNow : closedRow.now = 0#u64)
    (hClosedUrg : closedRow.incarnation.send_cold.urgent_active = false)
    (hClosedKeepAlive : closedRow.incarnation.last_keep_alive = seq.FAR)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort clientIss)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + clientIss.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { host with
            rows := loopbackSynTable serverSynRcvd clientRow extra }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd ∧
      (closedRow.incarnation.cold_mask = 0#u8 → serverSynRcvd.incarnation.cold_mask.val &&& 19 = 0) := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage, hot, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_in_table_with_mask_and_reports host listenRow clientRow closedRow extra
      serverPort clientPort clientIss hostRows hostClock hostCookies findListener serverState listenCall
      closedState closedRecvBuf closedSendBuf closedNextRtt closedReset closedResend closedPending
      closedNow hClosedUrg hClosedKeepAlive synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage, hot⟩

theorem bare_ip_loopback_tcp_syn_rx_in_table
    (host : AppVecTcpHost) (listenRow clientRow closedRow : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16) (clientIss : U32)
    (hostRows : host.rows = loopbackSynTable listenRow clientRow extra)
    (hostClock : host.clock = 0#u64) (hostCookies : host.cookies = none)
    (findListener : Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort = ok (some 0#usize))
    (serverState : listenRow.incarnation.state = .Listen)
    (listenCall : ∃ rowL0,
      user.Conn.open_passive bRef bMut eRef eMut closedRow serverPort .Any 1#u64 =
        ok (.Ok (), rowL0) ∧
      listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } })
    (closedState : closedRow.incarnation.state = .Closed)
    (closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf)
    (closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedReset : closedRow.reset = .None) (closedResend : closedRow.incarnation.resend = .No)
    (closedPending : closedRow.reports.pending = false) (closedNow : closedRow.now = 0#u64)
    (hClosedUrg : closedRow.incarnation.send_cold.urgent_active = false)
    (hClosedKeepAlive : closedRow.incarnation.last_keep_alive = seq.FAR)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort clientIss)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + clientIss.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { host with
            rows := loopbackSynTable serverSynRcvd clientRow extra }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_in_table_with_mask host listenRow clientRow closedRow extra
      serverPort clientPort clientIss hostRows hostClock hostCookies findListener serverState listenCall
      closedState closedRecvBuf closedSendBuf closedNextRtt closedReset closedResend closedPending
      closedNow hClosedUrg hClosedKeepAlive synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage⟩

/-- Native client SYN reception in the original two-slot loopback fixture. -/
theorem bare_ip_loopback_tcp_syn_rx_with_storage
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd := by
  obtain ⟨_, urgent, _, keepAlive⟩ := loopback_fixture_tcp_extra_with_keep_alive f
  exact bare_ip_loopback_tcp_syn_rx_in_table synTx.hostAfter opened.listenRow synTx.rowAfter f.closedRow
    none serverPort clientPort synTx.iss32 (by rw [synTx.hostAfterEq]; rfl)
    (by rw [synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [synTx.hostAfterEq]; exact opened.hostCookies)
    (loopback_find_for_syn opened synTx hPortsNe) opened.serverState opened.openPassiveRow
    f.closedState f.closedRecvBuf f.closedSendBuf f.closedNextRtt f.closedReset f.closedResend
    f.closedPending f.closedNow urgent keepAlive synBytes hLen32 hEnc
theorem bare_ip_loopback_tcp_syn_rx_with_ack_guards
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, hEarly, hKeep, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_with_storage opened synTx hPortsNe synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, hEarly, hKeep⟩

/-- Concrete TCP SYN arrival on the loopback host after the first poll: `Tcp.take_with_mtu`
delivers the 32-byte client SYN to server `row 0`, transitioning it from `Listen`
to `SynReceived` and leaving client `row 1` untouched. -/
theorem bare_ip_loopback_tcp_syn_rx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, _, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_with_ack_guards opened synTx hPortsNe synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady⟩

#print axioms bare_ip_loopback_tcp_syn_rx_in_table
#print axioms bare_ip_loopback_tcp_syn_rx_with_storage
#print axioms bare_ip_loopback_tcp_syn_rx_with_ack_guards

#print axioms loopback_find_for_syn
#print axioms bare_ip_loopback_tcp_syn_rx
end StackGlue.Poll
