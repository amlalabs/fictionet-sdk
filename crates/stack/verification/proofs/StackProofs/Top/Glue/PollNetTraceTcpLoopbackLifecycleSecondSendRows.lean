import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSeams
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached

/-! # The state after the echo, and the rows of the client's second send

`AfterEcho` is the state the echo leaves. The client's row sends `hello` once more and later takes
the ACK of it; the server's row takes the octets and keeps them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The echo is done: both sides read and acknowledged everything, and no frame is on the loopback. -/
structure AfterEcho (server client : sockets.TcpHandle) (serverPort clientPort : U16)
    (spare : Option (LoopbackTcpRow × sockets.TcpEntry)) (i : Net.Iface) (ss : Net.Sockets) where
  (serverRow clientRow : LoopbackTcpRow)
  (serverEntry clientEntry : sockets.TcpEntry)
  (serverSeq clientSeq : U64)
  table : TableBetween server client spare i ss serverRow clientRow serverEntry clientEntry
    (loopbackEchoClientTurn (spare.map Prod.fst))
  serverBound : serverSeq.val < 2 ^ 34
  clientBound : clientSeq.val + 6 < 2 ^ 34
  server : RowBetween serverRow .Established serverPort clientPort serverSeq clientSeq 8186 8186
  serverFin : serverRow.incarnation.send.fin = .None ∧ serverRow.incarnation.recv.fin = false
  serverSends : serverRow.send_buffer.storage.val.length = 8192
  serverReports : serverRow.reports = conn.Reports.EMPTY
  serverWaits : serverRow.incarnation.timers.time_wait = seq.FAR
  serverWake : serverRow.incarnation.timers.wake = seq.FAR
  serverEmpty : serverRow.recv_buffer.start = 0#usize ∧ serverRow.recv_buffer.len = 0#usize
  serverHot : serverRow.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  client : RowBetween clientRow .Established clientPort serverPort clientSeq serverSeq 8186 8186
  clientFin : clientRow.incarnation.send.fin = .None ∧ clientRow.incarnation.recv.fin = false
  clientWaits : clientRow.incarnation.timers.time_wait = seq.FAR
  clientWake : clientRow.incarnation.timers.wake = seq.FAR
  clientEmpty : clientRow.recv_buffer.start = 0#usize ∧ clientRow.recv_buffer.len = 0#usize
  clientHot : clientRow.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0
  clientCalm : clientRow.incarnation.congestion.recovery = .None
  again : LoopbackEchoClientAgainFields clientRow

section

variable {row : LoopbackTcpRow} {localPort remotePort : U16} {una recvNext : U64}

theorem far_positive : 0#u64 < seq.FAR := by
  change 0 < seq.FAR.val
  rw [seq.FAR_val]
  decide

theorem RowBetween.baseSum {state : conn.State} {window room : Nat}
    (h : RowBetween row state localPort remotePort una recvNext window room) :
    ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
      row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val := by
  obtain ⟨⟨pc, pseudo, sum⟩, _⟩ := h.checksum
  refine ⟨pc, pseudo, ?_⟩
  change row.incarnation.tx_base_sum.val =
    pc.val + row.incarnation.ends.local_port.val + row.incarnation.ends.remote_port.val at sum
  rw [h.ends] at sum
  exact sum

/-- What the native data receive reads of a row between the calls. -/
theorem RowBetween.receives
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (fin : row.incarnation.send.fin = .None)
    (empty : row.recv_buffer.start = 0#usize ∧ row.recv_buffer.len = 0#usize) (low : recvNext.val < 2 ^ 61) :
    LoopbackEchoReceiveRowFieldsAt row localPort remotePort una recvNext 8186#u16 8186 where
  state := h.state
  now := h.now
  ends := h.ends
  idle := h.idle
  sendUna := h.sendUna
  sendMax := h.sendMax
  sendWindow := h.sendWindow
  sendFin := fin
  sendBufLen := h.sendEmpty
  recvNextEq := h.received
  recvEdge := h.recvEdge
  sendShift := h.sendShift
  stampsOff := h.stamps
  ackDelayZero := h.ackDelay
  txBaseSum := h.baseSum
  txMaxLen := h.checksum.2
  recvBufStart := empty.1
  recvBufLen := empty.2
  recvBufCap := h.recvCapacity
  earlyLen := h.early
  wakeLater := h.wake
  keepAliveFar := h.lastKeepAlive
  recvBelowShift := low
  windowPos := by decide

/-- What six queued octets read of a row between the calls. -/
theorem RowBetween.sends
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (fin : row.incarnation.send.fin = .None) (empty : row.recv_buffer.len = 0#usize)
    (wake : row.incarnation.timers.wake = seq.FAR) (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (low : una.val < 2 ^ 34) (cwnd : 6 ≤ row.incarnation.congestion.cwnd.val) :
    LoopbackTcpEchoSendFields row localPort remotePort una recvNext 8186#u16 where
  sent := {
    seqBound := by rw [seq.CYCLE_val, seq.LIMIT_val]; omega
    sendNext := h.sendNext
    sendMax := h.sendMax
    sendUna := h.sendUna
    recvNextEq := h.received
    recvEdge := h.recvEdge
    receiveShift := h.receiveShift
    resend := h.resend
    idle := h.idle
    persistFar := h.persistTimer
    retransFar := h.retransmitTimer
    state := h.state
    keepAliveOwed := h.keepAlive
    reset := h.reset
    sendFin := fin
    noPathRetry := h.retry
    pastIss := h.sendUna ▸ h.pastIss
    sendEmpty := h.sendEmpty
    flight := h.flight }
  now := h.now
  wake := wake
  ends := h.ends
  txBaseSum := h.baseSum
  txMaxLen := h.checksum.2
  recvCap := h.recvCapacity
  recvLen := empty
  stampsOff := h.stamps
  txWarm := warm
  sendMss := h.sendMss
  windowRoom := by rw [h.sendWindow.1]; decide
  cwndRoom := cwnd

/-- The row that holds `hello` and owes its ACK, as the ACK's poll reads it. -/
theorem RowBetween.acknowledges
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (fin : row.incarnation.send.fin = .None) (wake : row.incarnation.timers.wake = seq.FAR)
    (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (length : rx.len = 6#usize) (capacity : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = recvNext.val + 6) :
    LoopbackTcpEchoAckFields (loopbackEchoReceivedRowAt row rx next line 8186#u16) 8180#u16 where
  state := h.state
  ackOwed := rfl
  owes := rfl
  past := by
    change row.incarnation.send.next ≠ row.incarnation.send.iss
    intro equal
    have past : row.incarnation.send.iss.val < row.incarnation.send.una.val := h.pastIss
    rw [h.sendUna, ← h.sendNext, equal] at past
    omega
  drained := h.sendNext.trans h.sendUna.symm
  allAcked := h.sendMax.trans h.sendUna.symm
  empty := h.sendEmpty
  fin := fin
  keepAlive := h.keepAlive
  resend := h.resend
  retry := h.retry
  reset := h.reset
  idle := h.idle
  ackTimer := h.ackTimer
  persistTimer := h.persistTimer
  wake := wake
  receiveShift := h.receiveShift
  edge := by
    change row.incarnation.recv.edge.val = next.val + 8180
    have edge := h.recvEdge
    omega
  recvCap := (loopback_ring_view_length rx).symm.trans capacity
  recvLen := length
  sendMss := h.sendMss
  coldClear := warm
  stamps := h.stamps
  network := congrArg conn.Ends.network h.ends
  checksum := h.checksum
  now := h.now

/-- The server's row once its ACK of the second `hello` is out. -/
theorem RowBetween.holding
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (capacity : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = recvNext.val + 6) :
    RowBetween (loopbackPureAckSentRow (loopbackEchoReceivedRowAt row rx next line 8186#u16)) .Established
      localPort remotePort una next 8186 8180 := by
  have edge : row.incarnation.recv.edge.val = next.val + 8180 := by
    have edge := h.recvEdge
    omega
  exact {
    state := h.state, ends := h.ends, checksum := h.checksum, owned := h.owned, now := h.now
    owes := rfl, ackOwed := rfl, idle := h.idle, resend := h.resend, keepAlive := h.keepAlive
    lastKeepAlive := h.lastKeepAlive, noFar := h.noFar, reset := h.reset, reports := h.reports
    ackDelay := h.ackDelay, issCycle := h.issCycle, pastIss := h.pastIss, sendUna := h.sendUna
    sendNext := h.sendNext, sendMax := h.sendMax, sendEmpty := h.sendEmpty
    sendWindow := ⟨h.sendWindow.1, loopback_received_row_open (rx := rx) (next := next) h.sendWindow.2 (by decide)⟩
    sendRing := h.sendRing, retry := h.retry, flight := h.flight, sackedEmpty := h.sackedEmpty
    congestion := h.congestion, rttConfig := h.rttConfig, rtt := h.rtt, rto := h.rto, timerHold := h.timerHold
    received := rfl, recvEdge := edge, recvCapacity := (loopback_ring_view_length rx).symm.trans capacity
    early := h.early, sendMss := h.sendMss, sendShift := h.sendShift, receiveShift := h.receiveShift
    stamps := h.stamps, ecn := h.ecn, retransmitTimer := h.retransmitTimer, persistTimer := h.persistTimer
    ackTimer := h.ackTimer, idleTimer := h.idleTimer, wake := h.wake, cold := h.cold, warm := h.warm
    limited := h.limited }

/-- The client's row with its second `hello` sent, as the ACK of it reads the row. -/
theorem RowBetween.awaits {sent : LoopbackTcpRow} {endSeq : U64}
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (timeWait : row.incarnation.timers.time_wait = seq.FAR)
    (empty : row.recv_buffer.start = 0#usize ∧ row.recv_buffer.len = 0#usize)
    (hot : row.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0)
    (calm : row.incarnation.congestion.recovery = .None) (low : una.val < 2 ^ 34) (recvLow : recvNext.val < 2 ^ 34)
    (kept : LoopbackTcpEchoSentPreserved row sent) (state : sent.incarnation.state = .Established)
    (sentUna : sent.incarnation.send.una = una) (sentNext : sent.incarnation.send.next = endSeq)
    (sentMax : sent.incarnation.send.max = endSeq) (end_ : endSeq.val = una.val + 6)
    (length : sent.send_buffer.len = 6#usize) (ring : RingWf (bufLaw vecTcpStorageLaws) sent.send_buffer)
    (flight : RowFlightWf (runsLaw vecTcpStorageLaws) sent ∧ sent.flight.retry_end = 0#u64)
    (ackOwed : sent.incarnation.ack_owed = false)
    (ackTimer : sent.incarnation.timers.ack = seq.FAR) (persist : sent.incarnation.timers.persist = seq.FAR)
    (quiet : 0#u64 < sent.incarnation.timers.wake ∧ sent.owes = false) (fin : row.incarnation.send.fin = .None) :
    LoopbackEchoFinalAckFields sent localPort remotePort una endSeq recvNext 8186#u64 where
  state := state
  now := kept.now.trans h.now
  ends := kept.ends.trans h.ends
  idle := kept.idle.trans h.idle
  keepAliveFar := kept.lastKeepAlive.trans h.lastKeepAlive
  issCycle := by rw [kept.sendIss]; exact h.issCycle
  issBelow := by
    rw [kept.sendIss, ← h.sendUna]
    exact h.pastIss
  sendUna := sentUna
  sendNext := sentNext
  sendMax := sentMax
  endVal := end_
  endLimit := by rw [end_, seq.LIMIT_val]; omega
  sendFin := kept.sendFin.trans fin
  sendWindow := LoopbackSendOpen.kept ⟨UScalar.eq_of_val_eq h.sendWindow.1, h.sendWindow.2⟩ (sentUna.trans h.sendUna.symm) kept.sendWindow
  recvNextEq := kept.receiveNext.trans h.received
  recvEdge := by rw [kept.receiveEdge]; exact h.recvEdge
  recvBelowShift := by omega
  sendShift := by rw [kept.agreed]; exact h.sendShift
  stampsOff := by rw [kept.agreed]; exact h.stamps
  ackDelayZero := by rw [kept.settings]; exact h.ackDelay
  txBaseSum := by rw [kept.ends, kept.txBase]; exact h.baseSum
  txMaxLen := by rw [kept.ends, kept.txMax]; exact h.checksum.2
  recvBufStart := by rw [kept.receiveRing]; exact empty.1
  recvBufLen := by rw [kept.receiveRing]; exact empty.2
  recvBufCap := by rw [kept.receiveRing]; exact h.recvCapacity
  earlyLen := by rw [kept.early]; exact h.early
  sendBufLen := length
  ackOwed := ackOwed
  resend := kept.resend.trans h.resend
  keepAliveOwed := kept.keepAliveOwed.trans h.keepAlive
  owes := quiet.2
  noPathRetry := flight.2
  ackTimer := ackTimer
  persistTimer := persist
  timeWaitTimer := kept.timeWait.trans timeWait
  idleTimer := kept.idleTimer.trans h.idleTimer
  wakeLater := quiet.1
  timerHold := kept.timerHold.trans h.timerHold
  coldHot := by
    apply UScalar.eq_of_val_eq
    have limited := h.limited
    rw [conn.COLD_LIMITED_val] at limited
    rw [conn.COLD_TX_val, conn.COLD_RX_val] at hot
    rw [UScalar.val_and, UScalar.val_or, kept.coldMask, conn.COLD_RX_val, conn.COLD_LIMITED_val, Nat.and_or_distrib_left,
      limited, Nat.or_zero, ← show row.incarnation.cold_mask.val &&& 3 &&& 2 = row.incarnation.cold_mask.val &&& 2 by
        rw [Nat.and_assoc, show (3 : Nat) &&& 2 = 2 by decide]]
    change row.incarnation.cold_mask.val &&& 3 = 0 at hot
    rw [hot]
    rfl
  congNone := by rw [kept.congestion]; exact calm
  cold := kept.postColdSound h.cold
  sendRing := ring
  sentSegments := flight.1
  sacked := by
    have none_ : sent.sacked.len = 0#usize := by rw [kept.sacked]; exact h.sackedEmpty
    refine ⟨?_, ?_, ?_⟩ <;> simp [TcpLayerSackInv.boardOf, none_, TcpProtoSpec.SackRecovery.Apart]
  congestion := by
    unfold CongestionWf
    rw [kept.congestion]
    exact h.congestion
  rttConfig := by rw [kept.rttConfig]; exact h.rttConfig
  rtt := by rw [kept.rtt]; exact h.rtt
  noFar := kept.twAtFar.trans h.noFar

/-- The client's row once the second `hello` is acknowledged. -/
theorem RowBetween.again {sent acked : LoopbackTcpRow} {endSeq : U64}
    (h : RowBetween row .Established localPort remotePort una recvNext 8186 8186)
    (kept : LoopbackTcpEchoSentPreserved row sent) (state : sent.incarnation.state = .Established)
    (read : LoopbackEchoServerAckReadback sent acked 8180#u64)
    (more : LoopbackEchoClientAgainFields row) (end_ : endSeq.val = una.val + 6)
    (una_ : acked.incarnation.send.una = endSeq) (next : acked.incarnation.send.next = endSeq)
    (max : acked.incarnation.send.max = endSeq) (empty : acked.send_buffer.len = 0#usize)
    (buffer : acked.recv_buffer = sent.recv_buffer) (recv : acked.incarnation.recv = sent.incarnation.recv)
    (hot : row.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0)
    (owes : acked.owes = false) (wake : 0#u64 < acked.incarnation.timers.wake) :
    RowBetween acked .Established localPort remotePort endSeq recvNext 8180 8186 where
  state := read.state.trans state
  ends := read.ends.trans (kept.ends.trans h.ends)
  checksum := by
    obtain ⟨⟨pc, pseudo, sum⟩, most⟩ := h.checksum
    have ends : acked.ends = row.ends := read.ends.trans kept.ends
    have base : acked.tx_base_sum = row.tx_base_sum := read.txBaseSum.trans kept.txBase
    have length : acked.tx_max_len = row.tx_max_len := read.txMaxLen.trans kept.txMax
    exact ⟨⟨pc, by rw [ends]; exact pseudo, by rw [ends, base]; exact sum⟩, by rw [ends, length]; exact most⟩
  owned := read.ownership.trans (kept.orphaned.trans h.owned)
  now := read.now.trans (kept.now.trans h.now)
  owes := owes
  ackOwed := read.ackOwed
  idle := read.idle.trans (kept.idle.trans h.idle)
  resend := read.resend
  keepAlive := read.keepAlive
  lastKeepAlive := read.lastKeepAlive.trans (kept.lastKeepAlive.trans h.lastKeepAlive)
  noFar := read.noFar
  reset := read.reset.trans (kept.reset.trans h.reset)
  reports := by rw [read.reports, kept.reports]; exact h.reports
  ackDelay := by rw [read.settings, kept.settings]; exact h.ackDelay
  issCycle := by rw [read.iss, kept.sendIss]; exact h.issCycle
  pastIss := by
    have past : row.incarnation.send.iss.val < row.incarnation.send.una.val := h.pastIss
    rw [h.sendUna] at past
    change acked.incarnation.send.iss.val < acked.incarnation.send.una.val
    rw [read.iss, kept.sendIss, una_, end_]
    omega
  sendUna := una_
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
  rto := read.rtoPositive (kept.rttConfig.trans more.rttConfig) (by rw [kept.rtt]; exact more.rtoRange.1)
    (by rw [kept.rtt]; exact more.rtoRange.2)
  timerHold := read.timerHold
  received := by rw [recv]; exact kept.receiveNext.trans h.received
  recvEdge := by rw [recv, kept.receiveEdge]; exact h.recvEdge
  recvCapacity := by rw [buffer, kept.receiveRing]; exact h.recvCapacity
  early := read.early
  sendMss := by rw [read.agreed, kept.agreed]; exact h.sendMss
  sendShift := by rw [read.agreed, kept.agreed]; exact h.sendShift
  receiveShift := by rw [read.agreed, kept.agreed]; exact h.receiveShift
  stamps := by rw [read.agreed, kept.agreed]; exact h.stamps
  ecn := by rw [read.agreed, kept.agreed]; exact h.ecn
  retransmitTimer := read.retransmit
  persistTimer := read.persistTimer
  ackTimer := read.ackTimer
  idleTimer := read.idleTimer
  wake := wake
  cold := read.cold
  warm := read.warm (by rw [kept.coldMask]; exact hot)
  limited := read.limitedClear

end

#print axioms RowBetween.receives
#print axioms RowBetween.sends
#print axioms RowBetween.acknowledges
#print axioms RowBetween.holding
#print axioms RowBetween.awaits
#print axioms RowBetween.again

end StackGlue.Poll.TcpLoopback
