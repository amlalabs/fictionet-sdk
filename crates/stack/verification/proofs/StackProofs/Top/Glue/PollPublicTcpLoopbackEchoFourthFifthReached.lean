import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFirstReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFifthPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReplyReceive
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckTake
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerReceive
import StackProofs.Lemmas.StandardMessages

/-! The actual third reply drives the client's receive, fourth public ACK,
native receive-slice, and fifth public quiet poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The actual fourth and fifth echo calls, with the same reached client
application output and native rows. -/
structure LoopbackTcpEchoFourthFifth
    (ifc : ifaceOn! lm 7172#usize standardMessages) (ss : AppVecSockets) (packet : Slice U8)
    (serverSent : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientHandle : sockets.TcpHandle) (out : Slice U8) (serverEnd : U64) where
  receiver : LoopbackTcpRow
  receiverFields : LoopbackTcpEchoAckFields receiver
  receiverFinFields : LoopbackEchoClientFinFields receiver
  receiverOwned : receiver.orphaned = false
  receiverNoReports : receiver.reports.pending = false
  receiverMax : receiver.incarnation.send.max = receiver.incarnation.send.next
  receiverSeqBound : receiver.incarnation.send.next.val + 1 ≤ U64.max
  receiverPastIss : receiver.incarnation.send.iss < receiver.incarnation.send.next
  receiverHot : receiver.incarnation.cold_mask.val &&& 17 = 0
  receiverColdRxClear : receiver.incarnation.cold_mask &&& conn.COLD_RX = 0#u8
  receiverRetransmit : receiver.incarnation.timers.retransmit = seq.FAR
  receiverTimeWait : receiver.incarnation.timers.time_wait = seq.FAR
  receiverIdleTimer : receiver.incarnation.timers.idle = seq.FAR
  receiverRto : 0#u64 < TcpEffect.rtoMs receiver
  clientLookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp clientHandle = ok (.Ok 1#usize)
  inputPending : ss.tcp.pending = false
  inputNow : ifc.now = loopbackZeroInstant
  inputChanged : ifc.changed = false
  inputConfig : ss.config_gen = ifc.stack.config_gen
  inputUdpErr : ss.udp.udp.send_error = none
  inputUdpCount : ss.udp.count = 0#usize
  spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false
  fourth : LoopbackTcpEchoAckPoll ifc ss packet true receiver serverSent extra
  app : LoopbackTcpEchoClientApplication fourth.socketsAfter clientHandle
    serverSent (loopbackPureAckSentRow receiver) extra out
  serverAcked : LoopbackTcpRow
  hostRx : AppVecTcpHost
  hostExact : hostRx = { app.read.tcp.host with
    rows := loopbackTcpRowsOf serverAcked (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) extra
    flows := hostRx.flows }
  fifth : LoopbackTcpEchoFifthPoll fourth.ifcAfter app.read fourth.frame hostRx serverAcked
    (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) extra
  serverUna : serverAcked.incarnation.send.una = serverEnd
  serverNext : serverAcked.incarnation.send.next = serverEnd
  serverMax : serverAcked.incarnation.send.max = serverEnd
  serverSentEmpty : serverAcked.send_buffer.len = 0#usize
  serverRecvBuffer : serverAcked.recv_buffer = serverSent.recv_buffer
  serverRecv : serverAcked.incarnation.recv = serverSent.incarnation.recv
  serverOwes : serverAcked.owes = false
  serverWake : 0#u64 < serverAcked.incarnation.timers.wake
  serverReadback : LoopbackEchoServerAckReadback serverSent serverAcked
  finalCookie : fifth.socketsAfter.tcp.host.cookie_sent_at = none
  finalCount : fifth.socketsAfter.tcp.count ≠ 0#usize
  finalUdpErr : fifth.socketsAfter.udp.udp.send_error = none
  finalUdpCount : fifth.socketsAfter.udp.count = 0#usize
  serverPeer : serverAcked.incarnation.ends =
    { network := loopbackFinalAckNet
      local_port := receiver.incarnation.ends.remote_port
      remote_port := receiver.incarnation.ends.local_port }
  peerSendNext : receiver.incarnation.send.next = serverAcked.incarnation.recv.next
  peerRecvNext : receiver.incarnation.recv.next = serverAcked.incarnation.send.una

/-- Run the actual fourth/fifth public echo continuation. The only input
frames are the third reply itself and the fourth poll's resulting ACK. -/
theorem bare_ip_loopback_tcp_echo_fourth_fifth_after_third
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {packet : Slice U8}
    {previousRx : AppVecTcpHost} {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (third : LoopbackTcpEchoThirdPoll ifc ss packet previousRx server client extra
      serverPort clientPort serverSeq clientSeq)
    (clientReceive : LoopbackEchoReceiveRowFieldsAt client clientPort serverPort clientSeq serverSeq 8186#u16)
    (clientReady : LoopbackEchoClientReplyAfterAck client)
    (serverReady : LoopbackEchoServerFinalAckFields third.sent serverPort clientPort
      serverSeq third.endSeq clientSeq)
    (clientHandle : sockets.TcpHandle) (out : Slice U8) (outFits : 6 ≤ out.length)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp clientHandle = ok (.Ok 1#usize))
    (fresh : LoopbackNoneShown ss.tcp)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (cookie : previousRx.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
      third.sent extra clientHandle out third.endSeq) := by
  have fits : (third.frame.val.drop 20).length ≤ Usize.max := by
    rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) third.frame.length_ineq
  let segment : Slice U8 := Slice.from (third.frame.val.drop 20) fits
  have segmentVal : segment.val = third.frame.val.drop 20 := Slice.from_val _ _
  have encoded := loopback_take_from_frame third.frame third.datagram _
    third.dataFrame.encoding third.dataFrame.ihl third.payload segment segmentVal
  obtain ⟨rx, next, line, flows, advance, _, rxStart, rxLen, rxCap, rxWf, rxBytes, take, _, _⟩ :=
    loopback_echo_client_take_reply third.sent client extra clientReceive
      (congrArg conn.Ends.local_port serverReady.ends) portsNe listen third.socketsAfter.tcp.host
      third.rows third.clock (third.readback.hostCookie.trans cookie)
      segment third.pos third.acknowledgment third.seqWire third.ackWire encoded
  let receiver := loopbackEchoReceivedRowAt client rx next line 8186#u16
  have nextEq : next = third.endSeq :=
    UScalar.eq_of_val_eq (advance.trans third.endPosition.symm)
  have cap : rx.storage.val.length = 8192 := by
    have ref := (bufLaw vecTcpStorageLaws).as_ref rx.storage
    change ok rx.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rx.storage) at ref
    rw [← Result.ok_injective ref] at rxCap
    exact rxCap
  have receiverFields : LoopbackTcpEchoAckFields receiver := {
    state := clientReceive.state
    ackOwed := rfl
    owes := rfl
    past := clientReady.past
    drained := clientReady.drained
    allAcked := clientReady.drainedMax.trans clientReady.drained
    empty := clientReady.empty
    fin := clientReceive.sendFin
    keepAlive := clientReady.keepAlive
    resend := clientReady.resend
    retry := clientReady.retry
    reset := clientReady.reset
    idle := clientReceive.idle
    ackTimer := clientReady.ackTimer
    persistTimer := clientReady.persistTimer
    wake := clientReady.wake
    receiveShift := clientReady.receiveShift
    edge := by
      change client.incarnation.recv.edge.val = next.val + 8186
      have before := clientReceive.recvEdge
      omega
    recvCap := cap
    recvLen := rxLen
    sendMss := clientReady.sendMss
    coldClear := clientReady.coldTxClear
    stamps := clientReceive.stampsOff
    network := congrArg conn.Ends.network clientReceive.ends
    checksum := ⟨by
      obtain ⟨sum, constant, sumEq⟩ := clientReceive.txBaseSum
      refine ⟨sum, constant, ?_⟩
      change client.incarnation.tx_base_sum.val =
        sum.val + client.incarnation.ends.local_port.val + client.incarnation.ends.remote_port.val
      rw [clientReceive.ends]
      exact sumEq,
      clientReceive.txMaxLen⟩
    now := clientReceive.now }
  obtain ⟨fourth⟩ := bare_ip_loopback_tcp_echo_fourth_poll_from_take third receiver receiverFields
    flows segment segmentVal take now changed synced udpErr udpCount tcpCount pending spareQuiet
  have clientLookup := row_of_of_same_entries third.readback.tcpEntries lookup
  obtain ⟨app⟩ := bare_ip_loopback_tcp_echo_client_application_after_ack fourth clientHandle out outFits
    clientLookup (fresh.of_same third.readback.tcpEntries) receiverFields clientReady.owned rxStart rxCap rxWf rxBytes
    clientReceive.earlyLen clientReady.coldRxClear
  let cleared := loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)
  have appRows : app.read.tcp.host.rows = loopbackTcpRowsOf third.sent cleared extra := by
    rw [app.host]
  have appClock : app.read.tcp.host.clock = 0#u64 := by rw [app.host]; exact fourth.clock
  have receivedHost : fourth.receivedHost = { third.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf third.sent receiver extra, flows := flows } :=
    congrArg Prod.snd (Result.ok_injective ((fourth.received segment segmentVal).symm.trans take))
  have appCookie : app.read.tcp.host.cookie_sent_at = none := by
    rw [app.host, fourth.readback.hostCookie, receivedHost]
    exact third.readback.hostCookie.trans cookie
  have ackFits : (fourth.frame.val.drop 20).length ≤ Usize.max := by
    rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) fourth.frame.length_ineq
  let acknowledgment : Slice U8 := Slice.from (fourth.frame.val.drop 20) ackFits
  have ackVal : acknowledgment.val = fourth.frame.val.drop 20 := Slice.from_val _ _
  obtain ⟨wire⟩ := fourth.wireFields receiverFields.network acknowledgment ackVal
  have receiverEnds : receiver.incarnation.ends = client.incarnation.ends := rfl
  rw [receiverEnds, clientReceive.ends] at wire
  have posWire : seq.wire clientSeq = ok fourth.sequence :=
    (congrArg seq.wire clientReceive.sendMax).symm.trans fourth.seqWire
  have ackWire : seq.wire third.endSeq = ok fourth.acknowledgment :=
    (congrArg seq.wire nextEq).symm.trans fourth.ackWire
  have clientLocal : cleared.incarnation.ends.local_port = clientPort :=
    congrArg conn.Ends.local_port clientReceive.ends
  obtain ⟨serverAcked, ackFlows, took, _, una, serverNext, max, empty, buffer, recv, owes, wake, serverReadback⟩ :=
    loopback_echo_server_take_final_ack_with_readback third.sent cleared extra serverReady.toLoopbackEchoFinalAckFields clientLocal portsNe listen
      app.read.tcp.host appRows appClock appCookie acknowledgment fourth.sequence fourth.acknowledgment
      posWire ackWire wire
  let hostRx : AppVecTcpHost := { app.read.tcp.host with
    rows := loopbackTcpRowsOf serverAcked cleared extra, flows := ackFlows }
  have takeAck (bytes : Slice U8) (same : bytes.val = fourth.frame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory app.read.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        bytes .Taken false 0#u64 app.read.tcp.host.device_mtu = ok (.Row 0#usize, hostRx) := by
    rw [show bytes = acknowledgment from Slice.ext _ _ (same.trans ackVal.symm)]
    exact took
  have ow : hostRx.owed_len = 0#usize := by change app.read.tcp.host.owed_len = _; rw [app.host]; exact fourth.owed
  have df : hostRx.deferred_mask = 0#u8 := by change app.read.tcp.host.deferred_mask = _; rw [app.host]; exact fourth.deferred
  have report : hostRx.reports_owed = false := by change app.read.tcp.host.reports_owed = _; rw [app.host]; exact fourth.reports
  have tr : hostRx.turn = loopbackEchoClientTurn extra := by change app.read.tcp.host.turn = _; rw [app.host]; exact fourth.turn
  have prepared : hostRx.prepared = .Nothing := by
    change app.read.tcp.host.prepared = _
    rw [app.host]
    exact fourth.readback.hostPrepared
  have clientWake : 0#u64 < receiver.incarnation.timers.wake := clientReceive.wakeLater
  obtain ⟨fifth⟩ := bare_ip_loopback_tcp_echo_fifth_poll_from_take fourth clientHandle out app hostRx serverAcked
    takeAck rfl ow df report appClock
    (by change app.read.tcp.host.micros = _; rw [app.host]; exact fourth.readback.hostMicros) tr prepared (third.readback.now.trans now)
    (third.readback.changed.trans changed)
    (third.readback.socketConfig.trans (synced.trans third.readback.stackConfig.symm))
    (by rw [third.readback.udp]; exact udpErr) (by rw [third.readback.udp]; exact udpCount)
    (by rwa [third.readback.tcpCount]) (third.readback.pending.trans pending)
    wake owes clientWake spareQuiet
  have peerSendNext : receiver.incarnation.send.next = serverAcked.incarnation.recv.next := by
    change client.incarnation.send.next = _
    rw [recv, serverReady.recvNextEq, ← clientReceive.sendMax]
    exact clientReady.drainedMax.symm
  have peerRecvNext : receiver.incarnation.recv.next = serverAcked.incarnation.send.una :=
    nextEq.trans una.symm
  have serverPeer : serverAcked.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := receiver.incarnation.ends.remote_port
        remote_port := receiver.incarnation.ends.local_port } := by
    rw [serverReadback.ends, serverReady.ends, receiverEnds, clientReceive.ends]
  have finalCount : fifth.socketsAfter.tcp.count ≠ 0#usize := by
    rw [fifth.readback.tcpCount, app.count, fourth.readback.tcpCount, third.readback.tcpCount]
    exact tcpCount
  have finalUdp : fifth.socketsAfter.udp = ss.udp := by
    rw [fifth.readback.udp, app.otherSockets, fourth.readback.udp, third.readback.udp]
  have nativeFin := clientReady.finFields
  have receiverFinFields : LoopbackEchoClientFinFields receiver := {
    cold := nativeFin.cold
    sendRing := nativeFin.sendRing
    flight := nativeFin.flight
    sackedEmpty := nativeFin.sackedEmpty
    issCycle := nativeFin.issCycle
    congestion := nativeFin.congestion
    recovery := nativeFin.recovery
    rttConfigValid := nativeFin.rttConfigValid
    rtt := nativeFin.rtt
    earlyLen := nativeFin.earlyLen
    lastKeepAlive := nativeFin.lastKeepAlive
    twAtFar := nativeFin.twAtFar
    sendWindow := ⟨nativeFin.sendWindow.1, loopback_received_row_open (rx := rx) (next := next) (wl := line) nativeFin.sendWindow.2 (by decide)⟩
    sendShift := nativeFin.sendShift
    recvFin := nativeFin.recvFin
    agreedEcn := nativeFin.agreedEcn
    again := ⟨nativeFin.again.generation, nativeFin.again.initialClear, nativeFin.again.cwnd, nativeFin.again.sendStart, nativeFin.again.sendCapacity,
      nativeFin.again.ackDelay, nativeFin.again.timerHold, nativeFin.again.rttConfig, nativeFin.again.rtoRange⟩ }
  exact ⟨{
    receiver, receiverFields, receiverFinFields, receiverOwned := clientReady.owned, receiverNoReports := clientReady.noReports
    receiverMax := clientReady.drainedMax, receiverSeqBound := clientReady.seqBound
    receiverPastIss := clientReady.pastIss, receiverHot := clientReady.planHot
    receiverColdRxClear := clientReady.coldRxClear
    receiverRetransmit := clientReady.retransmit, receiverTimeWait := clientReady.timeWait
    receiverIdleTimer := clientReady.idleTimer, receiverRto := clientReady.rtoPositive
    clientLookup, inputPending := third.readback.pending.trans pending
    inputNow := third.readback.now.trans now, inputChanged := third.readback.changed.trans changed
    inputConfig := third.readback.socketConfig.trans (synced.trans third.readback.stackConfig.symm)
    inputUdpErr := by rw [third.readback.udp]; exact udpErr
    inputUdpCount := by rw [third.readback.udp]; exact udpCount
    spareQuiet, fourth, app, serverAcked, hostRx, hostExact := rfl, fifth
    serverUna := una, serverNext, serverMax := max, serverSentEmpty := empty
    serverRecvBuffer := buffer, serverRecv := recv, serverOwes := owes, serverWake := wake
    serverReadback, finalCookie := fifth.readback.hostCookie.trans appCookie
    finalCount, finalUdpErr := by rw [finalUdp]; exact udpErr
    finalUdpCount := by rw [finalUdp]; exact udpCount
    serverPeer, peerSendNext, peerRecvNext }⟩

/-- Keep the state and the original owned client handle from the earlier
public polls and the exact reached server application. -/
theorem bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets}
    {clientHandle accepted : sockets.TcpHandle} {scratch : Slice U8}
    {server client clientAcked : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientSeq : U64} {host : AppVecTcpHost}
    (first : LoopbackTcpEchoFirstPoll ifc ss clientHandle server client extra
      clientPort serverPort clientSeq serverSeq)
    (fresh : LoopbackNoneShown ss.tcp)
    (received : LoopbackTcpEchoServerReceive first)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent extra)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter accepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
      first.sent extra scratch)
    (third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame host
      (loopbackEchoClearedReceive
        (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line)))
      clientAcked extra serverPort clientPort serverSeq received.next)
    (clientReceive : LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort
      received.next serverSeq 8186#u16)
    (clientReady : LoopbackEchoClientReplyAfterAck clientAcked)
    (serverReady : LoopbackEchoServerFinalAckFields third.sent serverPort clientPort
      serverSeq third.endSeq received.next)
    (out : Slice U8) (outFits : 6 ≤ out.length) (portsNe : serverPort ≠ clientPort)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (cookie : host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
      third.sent extra clientHandle out third.endSeq) := by
  have entries : app.consumed.tcp.entries = ss.tcp.entries := by
    rw [app.consumedState]
    exact second.readback.tcpEntries.trans first.readback.tcpEntries
  have lookup := row_of_of_same_entries entries first.clientLookup
  have config : app.consumed.config_gen = second.ifcAfter.stack.config_gen := by
    rw [app.consumedState]
    exact second.readback.socketConfig.trans (first.readback.socketConfig.trans
      (synced.trans (second.readback.stackConfig.trans first.readback.stackConfig).symm))
  exact bare_ip_loopback_tcp_echo_fourth_fifth_after_third third clientReceive clientReady serverReady
    clientHandle out outFits lookup (fresh.of_same entries) portsNe listen cookie
    (second.readback.now.trans (first.readback.now.trans now))
    (second.readback.changed.trans (first.readback.changed.trans changed)) config
    (by rw [app.consumedState]; change second.socketsAfter.udp.udp.send_error = none
        rw [second.readback.udp, first.readback.udp]; exact udpErr)
    (by rw [app.consumedState]; change second.socketsAfter.udp.count = 0#usize
        rw [second.readback.udp, first.readback.udp]; exact udpCount)
    (by rw [app.consumedState]; change second.socketsAfter.tcp.count ≠ 0#usize
        rw [second.readback.tcpCount, first.readback.tcpCount]; exact tcpCount)
    (by
      rw [app.consumedState]
      exact second.readback.pending.trans (first.readback.pending.trans pending)) spareQuiet

/-- Close the same owned client socket and emit the initial FIN after
the actual fifth echo poll has drained both send queues. -/
theorem LoopbackTcpEchoFourthFifth.firstClose
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {packet : Slice U8}
    {serverSent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientHandle : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    (result : LoopbackTcpEchoFourthFifth ifc ss packet serverSent extra clientHandle out serverEnd) :
    Nonempty (LoopbackTcpFirstClosePoll result.fourth.ifcAfter result.fifth.socketsAfter
      clientHandle result.serverAcked (loopbackEchoClientDrained result.receiver) extra) := by
  have positive : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  exact bare_ip_loopback_tcp_first_close_after_echo result.fourth clientHandle out result.app
    result.hostRx result.hostExact result.fifth result.clientLookup result.receiverFields
    result.receiverOwned result.receiverNoReports result.receiverMax
    ⟨by rw [result.receiverFinFields.sendWindow.1]; decide, result.receiverFinFields.sendWindow.2⟩ result.receiverSeqBound
    result.receiverPastIss result.receiverHot result.receiverRetransmit
    (by rw [result.receiverTimeWait]; exact positive)
    (by rw [result.receiverIdleTimer]; exact positive) result.receiverRto result.serverWake
    result.serverOwes result.spareQuiet result.inputPending result.inputNow result.inputChanged
    result.inputConfig result.inputUdpErr result.inputUdpCount

#print axioms bare_ip_loopback_tcp_echo_fourth_fifth_after_third
#print axioms bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application
#print axioms LoopbackTcpEchoFourthFifth.firstClose

end StackGlue.Poll
