import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSeams
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached

/-! # The server's row over the client's FIN, with six octets unread -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {row after : LoopbackTcpRow} {localPort remotePort : U16} {una recvNext : U64}

section

variable (r : RowBetween row .Established localPort remotePort una recvNext 8186 8180)

include r

/-- What the arrival of the FIN asks of the row: `recvNext` is past the peer's first cycle. -/
theorem RowBetween.fin_receive_ready (noFin : row.incarnation.send.fin = .None) (fresh : row.incarnation.recv.fin = false)
    (bound : una.val < 2 ^ 34) (recvSpace : 2 ^ 32 ≤ recvNext.val) (recvBound : recvNext.val < 2 ^ 34) : LoopbackFinReceiveReady row 8180 where
  state := r.state
  recvFin := fresh
  recvEdge := by rw [r.received]; exact r.recvEdge
  recvSpace := by rw [r.received]; exact recvSpace
  recvBound := by rw [r.received, seq.LIMIT_val]; omega
  synAcked := r.pastIss
  sendSpace := by
    have cycle := r.issCycle
    have past := r.pastIss
    change row.incarnation.send.iss.val < row.incarnation.send.una.val at past
    rw [seq.CYCLE_val] at cycle
    omega
  sendBound := by rw [r.sendUna]; omega
  sendDrained := r.sendMax.trans r.sendUna.symm
  sendWindow := ⟨UScalar.eq_of_val_eq r.sendWindow.1, r.sendWindow.2⟩
  sendShift := r.sendShift
  sendEmpty := r.sendEmpty
  finSent := .of_none noFin
  stamps := r.stamps
  ecn := r.ecn
  idle := r.idle
  lastKeepAlive := r.lastKeepAlive

theorem RowBetween.before_fin (noFin : row.incarnation.send.fin = .None) (holds : Holds row) :
    LoopbackFinPeerBeforeFields row 6#usize where
  past := by
    rw [r.sendNext, ← r.sendUna]
    exact Ne.symm (ne_of_lt r.pastIss)
  drained := r.sendNext.trans r.sendUna.symm
  fin := noFin
  keepAlive := r.keepAlive
  resend := r.resend
  retry := r.retry
  reset := r.reset
  ackTimer := r.ackTimer
  persistTimer := r.persistTimer
  wake := r.wake
  receiveShift := r.receiveShift
  recvCap := r.recvCapacity
  recvLen := holds.length
  sendMss := r.sendMss
  early := r.early
  warm := r.warm
  network := congrArg conn.Ends.network r.ends
  checksum := r.checksum
  now := r.now

/-- Once the FIN is acknowledged the row is settled again, in CLOSE-WAIT, one octet of window less. -/
theorem RowBetween.close_wait (received : LoopbackFinReceived row after) (readback : LoopbackFinOpenReadback row after)
    (next : U64) (nextAt : next.val = recvNext.val + 1) :
    RowBetween (loopbackPureAckSentRow after) .CloseWait localPort remotePort una next 8186 8179 := by
  have arrival := readback.arrival
  have hotTx : after.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
    have clear := congrArg UScalar.val (arrival.coldClear r.early r.warm)
    rwa [UScalar.val_and] at clear
  have warm : coldTx after = false := by
    apply Bool.eq_false_of_not_eq_true
    exact fun active => arrival.cold.1 active hotTx
  have hold : after.incarnation.ecn.timer_hold = false := by
    apply Bool.eq_false_of_not_eq_true
    intro held
    have active : coldTx after = true := by
      change after.ecn.timer_hold = true at held
      simp [coldTx, held, Bool.or_assoc]
    exact arrival.cold.1 active hotTx
  exact {
    state := received.state
    ends := arrival.ends.trans r.ends
    checksum := arrival.checksum r.checksum
    owned := received.ownership.trans r.owned
    now := arrival.now.trans r.now
    owes := rfl
    ackOwed := rfl
    idle := arrival.idle.trans r.idle
    resend := arrival.resend.trans r.resend
    keepAlive := arrival.keepAlive.trans r.keepAlive
    lastKeepAlive := arrival.lastKeepAlive.trans r.lastKeepAlive
    noFar := arrival.noFar.trans r.noFar
    reset := received.reset.trans r.reset
    reports := (congrArg conn.Reports.pending received.reports).trans r.reports
    ackDelay := (congrArg _ arrival.settings).trans r.ackDelay
    issCycle := by
      change seq.CYCLE.val ≤ after.incarnation.send.iss.val
      rw [readback.iss]
      exact r.issCycle
    pastIss := by
      change after.incarnation.send.iss < after.incarnation.send.una
      rw [readback.iss, received.sendUna]
      exact r.pastIss
    sendUna := received.sendUna.trans r.sendUna
    sendNext := received.sendNext.trans r.sendNext
    sendMax := received.sendMax.trans r.sendMax
    sendWindow := by
      refine ⟨?_, received.window.2⟩
      change after.incarnation.send.window.val = 8186
      rw [received.window.1]
      rfl
    sendEmpty := (congrArg (fun ring => ring.len) received.sendRing).trans r.sendEmpty
    sendRing := by change RingWf _ after.send_buffer; rw [received.sendRing]; exact r.sendRing
    retry := (congrArg (fun flight => flight.retry_end) arrival.flight).trans r.retry
    flight := RowFlightWf.of_frame r.flight arrival.flight readback.iss received.sendUna received.sendMax
      (congrArg (fun ring => ring.len) received.sendRing)
    sackedEmpty := (congrArg (fun runs => runs.len) arrival.sacked).trans r.sackedEmpty
    congestion := by
      change CongestionWf after.incarnation.congestion after.incarnation.cc.cubic
      rw [arrival.congestion, arrival.cc]
      exact r.congestion
    rttConfig := by
      change (RttProofs.config after.incarnation.rtt_config).Valid
      rw [arrival.rttConfig]
      exact r.rttConfig
    rtt := by
      change (RttProofs.tcp after.incarnation.rtt).Bounded
      rw [arrival.rtt]
      exact r.rtt
    rto := by
      have kept := r.rto
      change 0 < (rtoMs row).val at kept
      change 0 < (rtoMs (loopbackPureAckSentRow after)).val
      rw [rtoMs_val] at kept ⊢
      change 0 < min after.incarnation.rtt.rto.val seq.FAR.val
      rwa [arrival.rtt]
    timerHold := hold
    received := UScalar.eq_of_val_eq (received.next.trans (by rw [r.received, nextAt]))
    recvEdge := by
      change after.incarnation.recv.edge.val = next.val + 8179
      rw [received.edge, r.recvEdge, nextAt, Nat.add_assoc]
    recvCapacity := by
      change after.recv_buffer.storage.val.length = 8192
      rw [received.recvRing]
      exact r.recvCapacity
    early := arrival.early
    sendMss := by change after.incarnation.agreed.send_mss = _; rw [received.agreed]; exact r.sendMss
    sendShift := by change after.incarnation.agreed.send_shift = _; rw [received.agreed]; exact r.sendShift
    receiveShift := by change after.incarnation.agreed.receive_shift = _; rw [received.agreed]; exact r.receiveShift
    stamps := by change after.incarnation.agreed.stamps = _; rw [received.agreed]; exact r.stamps
    ecn := by change after.incarnation.agreed.ecn = _; rw [received.agreed]; exact r.ecn
    retransmitTimer := (congrArg conn.Timers.retransmit arrival.timers).trans r.retransmitTimer
    persistTimer := (congrArg conn.Timers.persist arrival.timers).trans r.persistTimer
    ackTimer := (congrArg conn.Timers.ack arrival.timers).trans r.ackTimer
    idleTimer := (congrArg conn.Timers.idle arrival.timers).trans r.idleTimer
    wake := by change 0#u64 < after.incarnation.timers.wake; rw [arrival.timers]; exact r.wake
    cold := arrival.cold
    warm := warm
    limited := arrival.limited.trans r.limited }

end

/-- The FIN leaves the unread octets where they were. -/
theorem Holds.close_wait (holds : Holds row) (received : LoopbackFinReceived row after) :
    Holds (loopbackPureAckSentRow after) := by
  have same : (loopbackPureAckSentRow after).recv_buffer = row.recv_buffer := received.recvRing
  exact ⟨same ▸ holds.start, same ▸ holds.length, same ▸ holds.ring, same ▸ holds.octets⟩

#print axioms RowBetween.fin_receive_ready
#print axioms RowBetween.before_fin
#print axioms RowBetween.close_wait
#print axioms Holds.close_wait

end StackGlue.Poll.TcpLoopback
