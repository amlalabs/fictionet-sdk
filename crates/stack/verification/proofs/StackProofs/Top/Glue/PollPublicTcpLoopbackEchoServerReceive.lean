import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSecondPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFirstReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveSeqBounds
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reached server received and sent the initial handshake sequences. Its
live options call supplies zero ACK delay for the six-byte request. -/
theorem loopback_echo_server_receive_fields
    {row : LoopbackTcpRow} {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = serverSeq) (max : row.incarnation.send.max = serverSeq)
    (recv : row.incarnation.recv.next = clientSeq)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (low : clientSeq.val < 2 ^ 61) :
    LoopbackEchoReceiveRowFields { row with settings.ack_delay_ms := 0#u64 }
      serverPort clientPort serverSeq clientSeq := by
  refine {
    state := state
    now := quiet.now
    ends := data.ends
    idle := data.idle
    sendUna := una
    sendMax := max
    sendWindow := ⟨congrArg UScalar.val data.sendWindow.1, data.sendWindow.2⟩
    windowPos := by decide
    sendFin := data.sendFin
    sendBufLen := data.ordinary.sendEmpty
    recvNextEq := recv
    recvEdge := ?_
    sendShift := data.sendShift
    stampsOff := data.stamps
    ackDelayZero := rfl
    txBaseSum := ?_
    txMaxLen := data.txMaxLen
    recvBufStart := data.recvBufStart
    recvBufLen := data.recvBufLen
    recvBufCap := ?_
    earlyLen := data.earlyLen
    wakeLater := quiet.wake
    keepAliveFar := data.lastKeepAliveFar
    recvBelowShift := low }
  · change row.incarnation.recv.edge.val = _
    rw [data.recvEdge, recv]
  · change ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
      row.incarnation.tx_base_sum.val = pc.val + serverPort.val + clientPort.val
    have exactSum := data.txBaseSum
    rw [data.ends] at exactSum ⊢
    exact exactSum
  · change row.recv_buffer.storage.val.length = _
    rw [data.recvBufStorage]
    exact loopback_tcp_buf_len

/-- Decode the exact emitted public IPv4 frame, then execute the native
server's six-byte receive and ready path on that payload. -/
theorem loopback_echo_server_take_first
    {ifc : iface.InterfaceOf 7172#usize standardMessages} {ss : AppVecSockets} {clientHandle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss clientHandle server client extra clientPort serverPort clientSeq serverSeq)
    (fields : LoopbackEchoReceiveRowFields server serverPort clientPort serverSeq clientSeq)
    (clientEnds : client.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := clientPort, remote_port := serverPort })
    (distinct : serverPort ≠ clientPort)
    (listen : ∀ listener, extra = some listener → listener.incarnation.state = .Listen)
    (cookie : ss.tcp.host.cookie_sent_at = none) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64) (flows : _)
      (seg : Slice U8),
      seg.val = first.frame.val.drop 20 ∧ next.val = clientSeq.val + 6 ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧ ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧ ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
        first.socketsAfter.tcp.host.device_mtu =
        ok (.Row 0#usize, { first.socketsAfter.tcp.host with
          rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next line) first.sent extra
          flows := flows }) ∧
      ∃ empty : Slice U8, empty.length = 0 ∧
        stream.ready_of vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
          vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
          vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
          vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
          (loopbackEchoReceivedRow server rx next line) = ok (loopbackEchoPayload, empty) := by
  have bound : (first.frame.val.drop 20).length ≤ Usize.max := by
    rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) first.frame.length_ineq
  let seg : Slice U8 := Slice.from (first.frame.val.drop 20) bound
  have segment : seg.val = first.frame.val.drop 20 := Slice.from_val _ _
  have encoded : TcpSegmentRfc.tb seg.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpec clientPort serverPort first.pos first.ack) := by
    rw [segment, ipv4_encodes_drop20_eq_payload first.frame first.datagram first.ipv4 first.ihl]
    exact first.payload
  have different : server.incarnation.ends ≠ first.sent.incarnation.ends := by
    rw [fields.ends, first.sentPreserved.ends, clientEnds]
    intro same
    exact distinct (congrArg conn.Ends.local_port same)
  obtain ⟨rx, next, line, flows, n, _, origin, len, cap, wf, bytes, take, _, ready⟩ :=
    loopback_echo_server_take_data_reached server first.sent extra fields listen different
      first.socketsAfter.tcp.host first.rows first.hostClock (first.readback.hostCookie.trans cookie)
      seg first.pos first.ack first.clientSeqWire first.serverSeqWire encoded
  exact ⟨rx, next, line, flows, seg, segment, n, origin, len, cap, wf, bytes, take, ready⟩

#print axioms loopback_echo_server_receive_fields
#print axioms loopback_echo_server_take_first

/-- Native reception of the payload emitted by the first public echo poll. -/
structure LoopbackTcpEchoServerReceive
    {ifc : iface.InterfaceOf 7172#usize standardMessages} {ss : AppVecSockets} {clientHandle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss clientHandle server client extra clientPort serverPort clientSeq serverSeq) where
  rx : ring.Ring (alloc.vec.Vec U8)
  next : U64
  line : U64 × U64
  flows : Array (Array U32 4#usize) 256#usize
  seg : Slice U8
  payload : seg.val = first.frame.val.drop 20
  advance : next.val = clientSeq.val + 6
  origin : rx.start = 0#usize
  length : rx.len = 6#usize
  capacity : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192
  ring : RingWf (bufLaw vecTcpStorageLaws) rx
  bytes : ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val
  take : Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
    first.socketsAfter.tcp.host.device_mtu =
    ok (.Row 0#usize, { first.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next line) first.sent extra
      flows := flows })
  ready : ∃ empty : Slice U8, empty.length = 0 ∧
    stream.ready_of vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
      (loopbackEchoReceivedRow server rx next line) = ok (loopbackEchoPayload, empty)

theorem LoopbackTcpEchoServerReceive.of_first
    {ifc : iface.InterfaceOf 7172#usize standardMessages} {ss : AppVecSockets} {clientHandle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss clientHandle server client extra clientPort serverPort clientSeq serverSeq)
    (fields : LoopbackEchoReceiveRowFields server serverPort clientPort serverSeq clientSeq)
    (clientEnds : client.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := clientPort, remote_port := serverPort })
    (distinct : serverPort ≠ clientPort)
    (listen : ∀ listener, extra = some listener → listener.incarnation.state = .Listen)
    (cookie : ss.tcp.host.cookie_sent_at = none) : Nonempty (LoopbackTcpEchoServerReceive first) := by
  obtain ⟨rx, next, line, flows, seg, payload, advance, origin, len, cap, wf, bytes, take, ready⟩ :=
    loopback_echo_server_take_first first fields clientEnds distinct listen cookie
  exact ⟨⟨rx, next, line, flows, seg, payload, advance, origin, len, cap, wf, bytes, take, ready⟩⟩

/-- The actual fourth-poll server receives the first native echo request on
the same named pair after the real options and data calls. -/
theorem bare_ip_loopback_tcp_echo_first_to_server_with_server_name
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ serverEntry clientEntry : sockets.TcpEntry,
      let before := p4.polled.ss4
      let server := { p4.server with settings.ack_delay_ms := 0#u64 }
      let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWriteback before.tcp 0#usize serverEntry server p3.ackTx.clientQuiet
      let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.tcp f.server loopbackEchoTcpOptions =
        ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client loopbackEchoTcpOptions =
        ok (.Ok (), bothSet) ∧
      LoopbackEchoServerName bothSet f.server server.generation ∧
      ∃ first : LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
          server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64,
        Nonempty (LoopbackTcpEchoServerReceive first) := by
  obtain ⟨serverEntry, clientEntry, serverRun, clientRun, serverName, ⟨first⟩⟩ :=
    bare_ip_loopback_tcp_echo_first_after_established_with_server_name p3 p4
  have receiveFields := loopback_echo_server_receive_fields p4.serverState
    p4.serverSendUna p4.serverSendMax p4.serverRecvNext p4.serverQuiet p4.serverTimers
    (loopback_final_ack_client_next_below_shift p2.finalAckPredecessor)
  refine ⟨serverEntry, clientEntry, serverRun, clientRun, serverName, first,
    LoopbackTcpEchoServerReceive.of_first first receiveFields p3.ackTx.clientFields.ends distinct
      (by intro listener impossible; cases impossible) ?_⟩
  change p4.polled.ss4.tcp.host.cookie_sent_at = none
  rw [p4.polled.tcpHost]
  exact p4.hostCookieSentAt

theorem bare_ip_loopback_tcp_echo_first_to_server
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ serverEntry clientEntry : sockets.TcpEntry,
      let before := p4.polled.ss4
      let server := { p4.server with settings.ack_delay_ms := 0#u64 }
      let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWriteback before.tcp 0#usize serverEntry server p3.ackTx.clientQuiet
      let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.tcp f.server loopbackEchoTcpOptions =
        ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client loopbackEchoTcpOptions =
        ok (.Ok (), bothSet) ∧
      ∃ first : LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
          server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64,
        Nonempty (LoopbackTcpEchoServerReceive first) := by
  obtain ⟨a, b, serverRun, clientRun, _, first, received⟩ :=
    bare_ip_loopback_tcp_echo_first_to_server_with_server_name p3 p4
  exact ⟨a, b, serverRun, clientRun, first, received⟩

#print axioms LoopbackTcpEchoServerReceive.of_first
#print axioms bare_ip_loopback_tcp_echo_first_to_server

end StackGlue.Poll
