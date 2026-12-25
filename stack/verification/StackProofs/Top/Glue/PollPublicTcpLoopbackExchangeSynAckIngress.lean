import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckTake

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

/-- Receive the exact SYN-ACK queued by the second bare-IP loopback poll.
The native frame receive phase drains the queue, establishes the client,
and leaves the server row and public socket entries intact. -/
theorem bare_ip_loopback_tcp_syn_ack_ingress
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    ∃ (ssRx : AppVecSockets) (client : LoopbackTcpRow),
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
          vecTcpSocketsMemory udpSockMem p2.iface2 loopbackZeroInstant ⟨[p2.synAckFrame], none⟩ (clockedSockets p2.ss2 0#u64) =
        ok (true, p2.iface2, ⟨[], none⟩, ssRx) ∧
      tcpRows.row ssRx.tcp.host.rows 1#usize = ok (some client) ∧
      tcpRows.row ssRx.tcp.host.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      client.incarnation.state = .Established ∧ client.incarnation.ack_owed = true ∧
      client.incarnation.send.una = p1.synTx.next64 ∧
      client.incarnation.send.next = p1.synTx.next64 ∧
      client.incarnation.recv.next = p2.synAckTx.srvNext64 ∧
      client.incarnation.send.fin = .None ∧ client.send_buffer.len = 0#usize ∧
      ssRx.tcp.entries = p2.ss2.tcp.entries ∧ ssRx.udp = p2.ss2.udp ∧
      ssRx.tcp.due_at = 0#u64 ∧ ssRx.tcp.input = true ∧ ssRx.tcp.touched = true ∧
      ssRx.arrived_changed = true := by
  let payload := Slice.from (p2.synAckFrame.val.drop 20)
    (by rw [List.length_drop]; scalar_tac)
  have payloadBytes : payload.val = p2.synAckFrame.val.drop 20 := by
    simp [payload, Slice.from_val]
  obtain ⟨host, client, taken, clientRow, serverRow, established, ackOwed,
    una, next, recv, fin, sendEmpty⟩ :=
    bare_ip_loopback_take_syn_ack p2 payload payloadBytes
  have mtu : p2.ss2.tcp.host.device_mtu = 1500#u32 := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]
    exact opened.hostDeviceMtu
  have takePayload (bytes : Slice U8) (same : bytes.val = p2.synAckFrame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes .Taken false
        0#u64 p2.ss2.tcp.host.device_mtu = ok (.Row 1#usize, host) := by
    have equal : bytes = payload := by
      apply Slice.ext
      exact same.trans payloadBytes.symm
    rw [equal, mtu]
    exact taken
  have receive := bare_ip_loopback_receive_one_tcp_frame p2.iface2 (clockedSockets p2.ss2 0#u64) p2.synAckFrame p2.ipDatagram
    (.Row 1#usize) host p2.quiet2
    (by rw [p2.ss2TcpCount]; decide)
    (by rw [p2.frameLen]; decide) (by rw [p2.frameLen]; decide)
    p2.ipv4Encodes p2.ipIhl (by rw [p2.ipTotalLen, p2.frameLen])
    p2.ipTos p2.ipMf p2.ipFragOff p2.ipProto p2.ipSrc p2.ipDst takePayload
  exact ⟨_, client, receive, clientRow, serverRow, established, ackOwed,
    una, next, recv, fin, sendEmpty, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms bare_ip_loopback_tcp_syn_ack_ingress

end StackGlue.Poll
