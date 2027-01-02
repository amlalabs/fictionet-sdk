import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSecondSendRows
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinFieldsReached

/-! # The echo reaches `AfterEcho`

The rows, the host and the sockets after the echo's fifth poll, read off the records that reached
them, for a table with or without the third row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- What the entry table says of the two handles, and of the third row. -/
structure NamedBetween (server client : sockets.TcpHandle) (spare : Option (LoopbackTcpRow × sockets.TcpEntry))
    (ss : Net.Sockets) (serverEntry clientEntry : sockets.TcpEntry) (serverGeneration clientGeneration : U64) : Prop where
  entries : ss.tcp.entries.val = loopbackEntriesList serverEntry clientEntry (spare.map Prod.snd)
  count : ss.tcp.count.val = 2 + spare.toList.length
  serverSlot : server.row = 0#u32
  serverMinted : server.tag ≠ 0#u64
  serverNamed : serverEntry.state = .Named
  serverTag : serverEntry.tag = server.tag
  serverOpened : serverEntry.opened = some serverGeneration
  serverFits : serverEntry.generation < core.num.U32.MAX
  serverMint : sockets.tag_of ss.tcp.set serverEntry.generation = ok server.tag
  clientSlot : client.row = 1#u32
  clientMinted : client.tag ≠ 0#u64
  clientNamed : clientEntry.state = .Named
  clientTag : clientEntry.tag = client.tag
  clientOpened : clientEntry.opened = some clientGeneration
  spareQuiet : ∀ row entry, spare = some (row, entry) → row.incarnation.state = .Listen ∧ row.owes = false ∧
    0#u64 < row.incarnation.timers.wake ∧ row.reports.pending = false ∧ entry.state = .Named

section

variable {serverPort clientPort : U16} {serverSeq serverEnd clientNext : U64}

/-- The server's row once its six octets are acknowledged. -/
theorem RowBetween.server_echoed {before after : LoopbackTcpRow}
    (ready : LoopbackEchoServerFinalAckFields before serverPort clientPort serverSeq serverEnd clientNext)
    (more : LoopbackEchoServerFinBeforeAck before) (read : LoopbackEchoServerAckReadback before after)
    (una : after.incarnation.send.una = serverEnd) (next : after.incarnation.send.next = serverEnd)
    (max : after.incarnation.send.max = serverEnd) (empty : after.send_buffer.len = 0#usize)
    (buffer : after.recv_buffer = before.recv_buffer) (recv : after.incarnation.recv = before.incarnation.recv)
    (owes : after.owes = false) (wake : 0#u64 < after.incarnation.timers.wake) (owned : before.orphaned = false) :
    RowBetween after .Established serverPort clientPort serverEnd clientNext 8186 8186 where
  state := read.state.trans ready.state
  ends := read.ends.trans ready.ends
  checksum := by
    have ends := read.ends
    obtain ⟨pc, pseudo, sum⟩ := ready.txBaseSum
    refine ⟨⟨pc, ?_, ?_⟩, ?_⟩
    · change fictionet_proto_tcp.segment.pseudo_const after.incarnation.ends.network = _
      rw [ends]
      exact pseudo
    · change after.incarnation.tx_base_sum.val =
        pc.val + after.incarnation.ends.local_port.val + after.incarnation.ends.remote_port.val
      rw [ends, read.txBaseSum, ready.ends]
      exact sum
    · change fictionet_proto_tcp.segment.max_segment_len after.incarnation.ends.network = ok after.incarnation.tx_max_len
      rw [ends, read.txMaxLen]
      exact ready.txMaxLen
  owned := read.ownership.trans owned
  now := read.now.trans ready.now
  owes := owes
  ackOwed := read.ackOwed
  idle := read.idle.trans ready.idle
  resend := read.resend
  keepAlive := read.keepAlive
  lastKeepAlive := read.lastKeepAlive.trans ready.keepAliveFar
  noFar := read.noFar
  reset := read.reset.trans more.reset
  reports := by rw [read.reports]; exact more.reportsPending
  ackDelay := by rw [read.settings]; exact ready.ackDelayZero
  issCycle := by rw [read.iss]; exact ready.issCycle
  pastIss := by
    have below := ready.issBelow
    have length := ready.endVal
    change after.incarnation.send.iss.val < after.incarnation.send.una.val
    rw [read.iss, una]
    omega
  sendUna := una
  sendNext := next
  sendMax := max
  sendWindow := ⟨by rw [read.window.1]; rfl, read.window.2⟩
  sendEmpty := empty
  sendRing := read.sendRing
  retry := read.retry
  flight := read.flight
  sackedEmpty := read.sackedEmpty
  congestion := read.congestion
  rttConfig := read.rttConfig
  rtt := read.rtt
  rto := read.rtoPositive more.defaultRttConfig more.initialRtoRange.1 more.initialRtoRange.2
  timerHold := read.timerHold
  received := by rw [recv]; exact ready.recvNextEq
  recvEdge := by rw [recv]; exact ready.recvEdge
  recvCapacity := by rw [buffer]; exact ready.recvBufCap
  early := by rw [read.early]; exact ready.earlyLen
  sendMss := by rw [read.agreed]; exact more.sendMss
  sendShift := by rw [read.agreed]; exact ready.sendShift
  receiveShift := by rw [read.agreed]; exact more.receiveShift
  stamps := by rw [read.agreed]; exact ready.stampsOff
  ecn := by rw [read.agreed]; exact more.ecnOff
  retransmitTimer := read.retransmit
  persistTimer := read.persistTimer
  ackTimer := read.ackTimer
  idleTimer := read.idleTimer
  wake := wake
  cold := read.cold
  warm := read.warm more.coldTxClear
  limited := read.limitedClear

end

section

variable {ifc : Net.Iface} {ss : Net.Sockets} {packet : Slice U8} {serverSent : LoopbackTcpRow}
  {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} {server client : sockets.TcpHandle} {out : Slice U8}
  {serverEnd : U64} {serverPort clientPort : U16} {serverSeq clientNext : U64}

/-- The client's row once it has read the six octets back. -/
private theorem client_echoed (echo : LoopbackTcpEchoFourthFifth ifc ss packet serverSent (spare.map Prod.fst) client out serverEnd)
    (ready : LoopbackEchoServerFinalAckFields serverSent serverPort clientPort serverSeq serverEnd clientNext) :
    RowBetween (loopbackEchoClearedReceive (loopbackPureAckSentRow echo.receiver)) .Established clientPort serverPort
      clientNext serverEnd 8186 8186 := by
  have row := echo.receiverFields
  have more := echo.receiverFinFields
  have peer := echo.serverPeer.symm.trans (echo.serverReadback.ends.trans ready.ends)
  have localPort : echo.receiver.incarnation.ends.local_port = clientPort := congrArg conn.Ends.remote_port peer
  have remotePort : echo.receiver.incarnation.ends.remote_port = serverPort := congrArg conn.Ends.local_port peer
  have ends : echo.receiver.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address, local_port := clientPort
        remote_port := serverPort } := by
    rw [← localPort, ← remotePort, ← row.network]
  have next : echo.receiver.incarnation.send.next = clientNext :=
    echo.peerSendNext.trans ((congrArg conn.Receiving.next echo.serverRecv).trans ready.recvNextEq)
  have una : echo.receiver.incarnation.send.una = clientNext := row.drained.symm.trans next
  have tx : echo.receiver.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
    have clear := congrArg UScalar.val row.coldClear
    rwa [UScalar.val_and] at clear
  have received : echo.receiver.incarnation.recv.next = serverEnd := echo.peerRecvNext.trans echo.serverUna
  exact {
    state := row.state, ends := ends, checksum := row.checksum, owned := echo.receiverOwned, now := row.now
    owes := rfl, ackOwed := rfl, idle := row.idle, resend := row.resend, keepAlive := row.keepAlive
    lastKeepAlive := more.lastKeepAlive, noFar := more.twAtFar, reset := row.reset, reports := echo.receiverNoReports
    ackDelay := more.again.ackDelay, issCycle := more.issCycle
    pastIss := by
      change echo.receiver.incarnation.send.iss < echo.receiver.incarnation.send.una
      rw [← row.drained]
      exact echo.receiverPastIss
    sendUna := una, sendNext := next, sendMax := echo.receiverMax.trans next
    sendWindow := ⟨congrArg UScalar.val more.sendWindow.1, more.sendWindow.2⟩
    sendEmpty := row.empty, sendRing := more.sendRing, retry := row.retry, flight := more.flight
    sackedEmpty := more.sackedEmpty, congestion := more.congestion, rttConfig := more.rttConfigValid, rtt := more.rtt
    rto := echo.receiverRto, timerHold := more.again.timerHold
    received := received
    recvEdge := by
      change echo.receiver.incarnation.recv.edge.val = serverEnd.val + 8186
      exact Eq.trans row.edge (congrArg (fun at_ : U64 => at_.val + 8186) received)
    recvCapacity := row.recvCap.moved, early := more.earlyLen, sendMss := row.sendMss, sendShift := more.sendShift
    receiveShift := row.receiveShift, stamps := row.stamps, ecn := more.agreedEcn
    retransmitTimer := echo.receiverRetransmit, persistTimer := row.persistTimer, ackTimer := row.ackTimer
    idleTimer := echo.receiverIdleTimer
    wake := by
      change 0#u64 < echo.receiver.incarnation.timers.wake
      rw [row.wake]
      exact far_positive
    cold := more.cold
    warm := by
      change coldTx echo.receiver = false
      cases h : coldTx echo.receiver with
      | false => rfl
      | true => exact False.elim (more.cold.1 h tx)
    limited := by
      have hot := echo.receiverHot
      change echo.receiver.incarnation.cold_mask.val &&& _ = 0
      rw [conn.COLD_LIMITED_val, ← show echo.receiver.incarnation.cold_mask.val &&& 17 &&& 16 =
        echo.receiver.incarnation.cold_mask.val &&& 16 by
          rw [Nat.and_assoc, show (17 : Nat) &&& 16 = 16 by decide], hot, Nat.zero_and] }

/-- `AfterEcho`, from the echo's records and the entry table. -/
theorem after_echo (echo : LoopbackTcpEchoFourthFifth ifc ss packet serverSent (spare.map Prod.fst) client out serverEnd)
    (ready : LoopbackEchoServerFinalAckFields serverSent serverPort clientPort serverSeq serverEnd clientNext)
    (more : LoopbackEchoServerFinBeforeAck serverSent) (armed : serverSent.incarnation.timers.retransmit ≠ seq.FAR)
    (owned : serverSent.orphaned = false) (serverLow : serverEnd.val < 2 ^ 34) (clientLow : clientNext.val + 6 < 2 ^ 34)
    {serverEntry clientEntry : sockets.TcpEntry}
    (named : NamedBetween server client spare echo.fifth.socketsAfter serverEntry clientEntry serverSent.generation
      2#u64) :
    Nonempty (AfterEcho server client serverPort clientPort spare (loopBegun echo.fourth.ifcAfter) echo.fifth.socketsAfter) := by
  have read := echo.serverReadback
  have back := echo.fifth.readback
  have client_ := client_echoed echo ready
  have host : echo.fifth.socketsAfter.tcp.host = { echo.app.read.tcp.host with
      rows := loopbackTcpRowsOf echo.serverAcked (loopbackEchoClearedReceive (loopbackPureAckSentRow echo.receiver))
        (spare.map Prod.fst)
      flows := echo.hostRx.flows } := echo.fifth.host.trans echo.hostExact
  have reached : echo.app.read.tcp.host = { echo.fourth.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf serverSent (loopbackEchoClearedReceive (loopbackPureAckSentRow echo.receiver))
        (spare.map Prod.fst) } := echo.app.host
  have tx : echo.receiver.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
    have clear := congrArg UScalar.val echo.receiverFields.coldClear
    rwa [UScalar.val_and] at clear
  have rx : echo.receiver.incarnation.cold_mask.val &&& conn.COLD_RX.val = 0 := by
    have clear := congrArg UScalar.val echo.receiverColdRxClear
    rwa [UScalar.val_and] at clear
  have again := echo.receiverFinFields.again
  refine ⟨{
    serverRow := echo.serverAcked, clientRow := loopbackEchoClearedReceive (loopbackPureAckSentRow echo.receiver)
    serverEntry := serverEntry, clientEntry := clientEntry, serverSeq := serverEnd, clientSeq := clientNext
    table := ?_
    serverBound := serverLow, clientBound := clientLow
    server := RowBetween.server_echoed ready more read echo.serverUna echo.serverNext echo.serverMax echo.serverSentEmpty
      echo.serverRecvBuffer echo.serverRecv echo.serverOwes echo.serverWake owned
    serverFin := ⟨read.fin.trans ready.sendFin, by rw [echo.serverRecv]; exact more.recvFin⟩
    serverSends := read.sendCapacity ready.sendCapacity
    serverRuns := read.early ▸ ready.early
    serverReports := read.reports.trans ready.reports
    serverWaits := read.timeWait
    serverWake := read.wakeFar armed
    serverEmpty := by rw [echo.serverRecvBuffer]; exact ⟨ready.recvBufStart, ready.recvBufLen⟩
    serverHot := by
      apply UScalar.eq_of_val_eq
      have hot := read.hot more.coldTxClear
      rw [Nat.and_or_distrib_left] at hot
      rw [UScalar.val_and]
      exact (Nat.or_eq_zero_iff.mp hot).1
    client := client_
    clientFin := ⟨echo.receiverFields.fin, echo.receiverFinFields.recvFin⟩
    clientWaits := echo.receiverTimeWait
    clientWake := echo.receiverFields.wake
    clientEmpty := ⟨rfl, rfl⟩
    clientHot := by
      change echo.receiver.incarnation.cold_mask.val &&& _ = 0
      rw [Nat.and_or_distrib_left, tx, rx]
      rfl
    clientCalm := echo.receiverFinFields.recovery
    again := ⟨again.generation, again.initialClear, again.cwnd, again.sendStart, again.sendCapacity, again.ackDelay,
      again.timerHold, again.rttConfig, again.rtoRange⟩ }⟩
  exact {
    quiet := { echo.fourth.quiet with }
    ifaceNow := echo.fourth.readback.now.trans echo.inputNow
    unchanged := echo.fourth.readback.changed.trans echo.inputChanged
    config := back.socketConfig.trans (by
      rw [echo.app.otherSockets]
      exact echo.fourth.readback.socketConfig.trans (echo.inputConfig.trans echo.fourth.readback.stackConfig.symm))
    udpError := echo.finalUdpErr
    noUdp := echo.finalNoUdp
    rows := echo.fifth.rows
    entries := named.entries
    count := named.count
    clock := by rw [host, reached]; exact echo.fourth.clock
    micros := by rw [host, reached]; exact echo.fourth.readback.hostMicros
    turn := by rw [host, reached]; exact echo.fourth.turn
    mtu := by rw [host, reached]; exact echo.fourth.mtu
    owed := by rw [host, reached]; exact echo.fourth.owed
    deferred := by rw [host, reached]; exact echo.fourth.deferred
    prepared := back.hostPrepared
    reportsOwed := by rw [host, reached]; exact echo.fourth.reports
    cookie := echo.finalCookie
    tableNow := back.tcpNow
    input := back.input
    touched := back.touched
    called := back.called
    reported := back.reported
    pending := back.pending.trans (echo.app.pending.trans (echo.fourth.readback.pending.trans echo.inputPending))
    room := back.room
    serverSlot := named.serverSlot, serverMinted := named.serverMinted, serverNamed := named.serverNamed
    serverTag := named.serverTag
    serverOpened := named.serverOpened.trans (congrArg some read.generation.symm)
    serverGeneration := named.serverFits, serverMint := named.serverMint
    clientSlot := named.clientSlot, clientMinted := named.clientMinted, clientNamed := named.clientNamed
    clientTag := named.clientTag
    clientOpened := named.clientOpened.trans (congrArg some again.generation.symm)
    spareQuiet := named.spareQuiet }

end

#print axioms RowBetween.server_echoed
#print axioms after_echo

end StackGlue.Poll.TcpLoopback
