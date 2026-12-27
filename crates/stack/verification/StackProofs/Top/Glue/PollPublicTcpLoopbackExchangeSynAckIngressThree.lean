import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll2Three
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckRx

/-! # Receive the second actual three-slot loopback poll's SYN-ACK -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Feed back the exact second poll's SYN-ACK into public frame ingress.
The native result updates only the client row and preserves the server and
original closed spare. -/
theorem bare_ip_loopback_three_tcp_syn_ack_ingress_and_mask
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (portsDistinct : serverPort ≠ clientPort)
    (clientFields : LoopbackClientSynSentAfterTxFields p1.synTx.rowAfter serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64) :
    ∃ (client : LoopbackTcpRow) (srvEdge64 : U64) (advice : Bool),
      let hostRx : AppVecTcpHost :=
        { p2.ss2.tcp.host with
          rows := loopbackThreeTcpRows p2.synAckTx.serverAfter client f.closedRow
          advice_owed := advice }
      let ssRx : AppVecSockets :=
        { p2.ss2 with
          tcp := { p2.ss2.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
          arrived_changed := true }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
        vecTcpSocketsMemory (vecUdpSocketsMemory .Off) p2.iface2 loopbackZeroInstant
        ⟨[p2.synAckFrame], none⟩ (clockedSockets p2.ss2 0#u64) = ok (true, p2.iface2, ⟨[], none⟩, ssRx) ∧
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      LoopbackClientEstabFields client serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 ∧
      client.incarnation.cold_mask.val &&& 18 =
        p1.synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  have payloadLen : (p2.synAckFrame.val.drop 20).length = 32 := by
    rw [List.length_drop]
    have frameLen : p2.synAckFrame.val.length = 52 := p2.frameLen
    omega
  have fits : (p2.synAckFrame.val.drop 20).length ≤ Usize.max := by
    rw [payloadLen]
    scalar_tac
  let payload := Slice.from (p2.synAckFrame.val.drop 20) fits
  have payloadValue : payload.val = p2.synAckFrame.val.drop 20 := Slice.from_val _ _
  have payloadEncoding : TcpSegmentRfc.tb payload.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32) := by
    rw [payloadValue, ipv4_encodes_drop20_eq_payload p2.synAckFrame p2.ipDatagram p2.ipv4Encodes p2.ipIhl,
      p2.ipPayloadSynAck]
  have clock : p2.ss2.tcp.host.clock = 0#u64 := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.clock = 0#u64
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostClock
  have cookies : p2.ss2.tcp.host.cookies = none := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.cookies = none
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostCookies
  have key : p2.ss2.tcp.host.key = tcpKey := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.key = tcpKey
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostKey
  obtain ⟨client, srvEdge64, advice, edge, take, fields, mask⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask p2.ss2.tcp.host p2.synAckTx.serverAfter
      p1.synTx.rowAfter (some f.closedRow) tcpKey serverPort clientPort portsDistinct
      p1.synTx.iss32 p2.synAckTx.cliAck32 p2.synAckTx.srvIss32
      p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64
      p1.synTx.issVal p1.synTx.nextVal p2.synAckTx.cliAckVal p2.synAckTx.srvIssVal p2.synAckTx.srvNextVal
      p2.ss2TcpRows clock cookies key p2.synAckTx.afterState p2.synAckTx.afterEnds clientFields
      payload (by change payload.val.length = _; rw [payloadValue]; exact payloadLen) payloadEncoding
  have mtu : p2.ss2.tcp.host.device_mtu = 1500#u32 := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.device_mtu = 1500#u32
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
    exact opened.hostDeviceMtu
  refine ⟨client, srvEdge64, advice, ?_, edge, fields, mask⟩
  apply bare_ip_loopback_receive_one_tcp_frame p2.iface2 (clockedSockets p2.ss2 0#u64) p2.synAckFrame p2.ipDatagram
    (.Row 1#usize) _ p2.quiet2
    (by rw [p2.ss2TcpCount]; decide)
    (by rw [p2.frameLen]; decide) (by rw [p2.frameLen]; decide)
    p2.ipv4Encodes p2.ipIhl (by rw [p2.ipTotalLen, p2.frameLen])
    p2.ipTos p2.ipMf p2.ipFragOff p2.ipProto p2.ipSrc p2.ipDst
  intro bytes same
  have exactBytes : bytes = payload := by
    apply Slice.ext
    exact same.trans payloadValue.symm
  rw [exactBytes, mtu]
  exact take

/-- Project the original public ingress result. -/
theorem bare_ip_loopback_three_tcp_syn_ack_ingress
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1) (portsDistinct : serverPort ≠ clientPort)
    (clientFields : LoopbackClientSynSentAfterTxFields p1.synTx.rowAfter serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64) :
    ∃ (client : LoopbackTcpRow) (srvEdge64 : U64) (advice : Bool),
      let hostRx : AppVecTcpHost :=
        { p2.ss2.tcp.host with
          rows := loopbackThreeTcpRows p2.synAckTx.serverAfter client f.closedRow
          advice_owed := advice }
      let ssRx : AppVecSockets :=
        { p2.ss2 with
          tcp := { p2.ss2.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
          arrived_changed := true }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
        vecTcpSocketsMemory (vecUdpSocketsMemory .Off) p2.iface2 loopbackZeroInstant
        ⟨[p2.synAckFrame], none⟩ (clockedSockets p2.ss2 0#u64) = ok (true, p2.iface2, ⟨[], none⟩, ssRx) ∧
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      LoopbackClientEstabFields client serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 := by
  obtain ⟨client, edge, advice, arrived, edgeValue, fields, _⟩ :=
    bare_ip_loopback_three_tcp_syn_ack_ingress_and_mask p2 portsDistinct clientFields
  exact ⟨client, edge, advice, arrived, edgeValue, fields⟩

#print axioms bare_ip_loopback_three_tcp_syn_ack_ingress_and_mask
#print axioms bare_ip_loopback_three_tcp_syn_ack_ingress

end StackGlue.Poll
