import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSeams
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientAckReady

/-! # The client's row over its close, its FIN, and the ACK of that FIN

Each step of the close asks for its own facts of the row. Here they come from the state between two
parts, and the last step gives the next such state back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {row sent after : LoopbackTcpRow} {localPort remotePort : U16} {una recvNext : U64} {window room : Nat}

/-- The bits of the mask of rare features that stand for sending and for a limited sender. -/
private theorem mask_clear (hot : row.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0)
    (limited : row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0) :
    row.incarnation.cold_mask.val &&& 17 = 0 := by
  rw [conn.COLD_TX_val] at hot
  rw [conn.COLD_LIMITED_val] at limited
  rw [show (17 : Nat) = 1 ||| 16 by decide, Nat.and_or_distrib_left, hot, limited]
  rfl

private theorem hot_bit {bits : Nat} (mask : Nat)
    (hot : mask &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0)
    (inside : (conn.COLD_TX.val ||| conn.COLD_RX.val) &&& bits = bits) : mask &&& bits = 0 := by
  rw [← inside, ← Nat.and_assoc, hot, Nat.zero_and]

/-- The close of a settled client leaves a row whose FIN can go out at once. -/
theorem RowBetween.fin_ready (r : RowBetween row .Established localPort remotePort una recvNext window 8186)
    (opens : 0 < window) (bound : una.val < 2 ^ 34) (empty : row.recv_buffer.len = 0#usize)
    (hot : row.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0) :
    LoopbackFinOperativeReady (loopbackClientCloseRow row) where
  state := .inl rfl
  queued := rfl
  sendEmpty := r.sendEmpty
  drainedUna := r.sendUna.trans r.sendNext.symm
  drainedMax := r.sendMax.trans r.sendNext.symm
  sendOpen := ⟨fun closed => by
    have none : row.incarnation.send.window.val = 0 := congrArg UScalar.val closed
    have := r.sendWindow.1
    omega, r.sendWindow.2⟩
  seqBound := by
    change row.incarnation.send.next.val + 1 ≤ U64.max
    rw [r.sendNext, U64.max_eq]
    omega
  pastIss := by
    change row.incarnation.send.iss < row.incarnation.send.next
    rw [r.sendNext, ← r.sendUna]
    exact r.pastIss
  resend := r.resend
  noPathRetry := r.retry
  keepAlive := r.keepAlive
  reset := r.reset
  idle := r.idle
  planWarm := by
    apply UScalar.eq_of_val_eq
    change ((row.incarnation.cold_mask &&& ~~~conn.COLD_IW) &&& planNewColdMask).val = 0
    rw [UScalar.val_and, UScalar.val_and, Nat.and_assoc,
      show (~~~conn.COLD_IW : U8).val &&& planNewColdMask.val = 17 by rw [conn.COLD_IW_eq, planNewColdMask_eq]; decide]
    exact mask_clear (hot_bit _ hot (by rw [conn.COLD_TX_val, conn.COLD_RX_val]; decide)) r.limited
  receiveShift := r.receiveShift
  recvEdge := by
    change row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186
    rw [r.received]
    exact r.recvEdge
  recvEmpty := empty
  recvCapacity := r.recvCapacity
  sendMss := r.sendMss
  stamps := r.stamps
  network := congrArg conn.Ends.network r.ends
  checksum := r.checksum
  now := r.now
  wake := r.wake
  owes := rfl

section sent

variable (r : RowBetween row .Established localPort remotePort una recvNext window 8186)
  (frame : LoopbackFinSentReadback (loopbackClientCloseRow row) sent)

include r frame

private theorem sent_una : sent.incarnation.send.una = una := frame.una.trans r.sendUna

private theorem sent_max : sent.incarnation.send.max.val = una.val + 1 :=
  frame.step.trans (congrArg (fun position : U64 => position.val + 1) r.sendNext)

omit r in
private theorem sent_iss : sent.incarnation.send.iss = row.incarnation.send.iss := by rw [frame.row]; rfl

private theorem sent_recv : sent.incarnation.recv.next = recvNext := by rw [frame.row]; exact r.received

omit r in
private theorem sent_mask : sent.incarnation.cold_mask = row.incarnation.cold_mask &&& ~~~conn.COLD_IW := by
  rw [frame.row]; rfl

private theorem sent_flight : ∀ iss una top text, FlightWf (runsLaw vecTcpStorageLaws) sent.flight iss una top text := by
  intro iss una top text
  obtain ⟨tracked, record, valid⟩ := TcpLayerFlight.flight_record_fin_total 20#u64 false (r.emptyFlight iss una top text)
  rwa [Result.ok_injective (record.symm.trans frame.flightCall)] at valid

private theorem sent_cold : ColdMaskSound sent :=
  loopback_cold_sound_first_fin frame rfl (loopback_cold_sound_client_close row r.state r.cold)

/-- What the arrival of an ACK of the FIN asks of the sender. -/
theorem RowBetween.advancing (bound : una.val < 2 ^ 34) (recvBound : recvNext.val < 2 ^ 34) :
    LoopbackFinAdvancingAckReady sent where
  state := .inl frame.state
  fin := by rw [sent_una r frame, ← r.sendNext]; exact frame.fin
  unitFlight := by rw [sent_max r frame, sent_una r frame]
  sendNext := frame.nextMax
  coldMask := sent_cold r frame
  sendRing := by rw [frame.row]; exact r.sendRing
  flight := ⟨sent_flight r frame _ _ _ _, by
    intro same
    have order := r.pastIss
    change row.incarnation.send.iss.val < row.incarnation.send.una.val at order
    rw [r.sendUna] at order
    rw [sent_iss frame] at same
    have value := congrArg UScalar.val same
    rw [sent_max r frame] at value
    omega⟩
  sacked := by
    have none : sent.sacked.len = 0#usize := by rw [frame.row]; exact r.sackedEmpty
    refine ⟨?_, ?_, ?_⟩ <;> simp [TcpLayerSackInv.boardOf, none, TcpProtoSpec.SackRecovery.Apart]
  issSpace := by rw [sent_iss frame]; exact r.issCycle
  pastIss := by
    rw [sent_iss frame, sent_una r frame, ← r.sendUna]
    exact r.pastIss
  maxBound := by rw [sent_max r frame, seq.LIMIT_val]; omega
  recvBound := by rw [sent_recv r frame, seq.LIMIT_val]; omega
  shift := by rw [frame.row]; change row.incarnation.agreed.send_shift.val ≤ 14; rw [r.sendShift]; decide
  congestion := by rw [frame.row]; exact r.congestion
  rttConfig := by rw [frame.row]; exact r.rttConfig
  rttBound := by rw [frame.row]; exact r.rtt

/-- The client takes that ACK on its short path. -/
theorem RowBetween.prediction (wake : 0#u64 < sent.incarnation.timers.wake) (opened : 0 < window) :
    LoopbackFinAckPredictionReads sent where
  idle := by rw [frame.row]; exact r.idle
  early := by rw [frame.row]; exact r.early
  keepAlive := by rw [frame.row]; exact r.lastKeepAlive
  sendWindow := by
    rw [frame.row]
    change 0 < row.incarnation.send.window.val
    rw [r.sendWindow.1]
    exact opened
  wake := wake
  noFar := by rw [frame.row]; exact r.noFar
  stamps := by rw [frame.row]; exact r.stamps
  shift := by rw [frame.row]; exact r.sendShift
  now := by rw [frame.row]; exact r.now

/-- The client is quiet after that ACK, as it was before its FIN. -/
theorem RowBetween.quiet_input {offered : U16} (step : window = offered.val + 1)
    (hot : row.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0)
    (waits : row.incarnation.timers.time_wait = seq.FAR) (calm : row.incarnation.congestion.recovery = .None)
    (wake : 0#u64 < sent.incarnation.timers.wake) : LoopbackFinQuietAckInput sent offered where
  window := by rw [frame.row]; exact ⟨r.sendWindow.1.trans step, r.sendWindow.2⟩
  warm := by
    apply UScalar.eq_of_val_eq
    rw [sent_mask frame, UScalar.val_and, UScalar.val_and, Nat.and_assoc,
      show (~~~conn.COLD_IW : U8).val &&& planNewColdMask.val = 17 by rw [conn.COLD_IW_eq, planNewColdMask_eq]; decide]
    exact mask_clear (hot_bit _ hot (by rw [conn.COLD_TX_val, conn.COLD_RX_val]; decide)) r.limited
  hotRx := by
    apply UScalar.eq_of_val_eq
    rw [sent_mask frame, UScalar.val_and, UScalar.val_and, Nat.and_assoc, UScalar.val_or,
      show (~~~conn.COLD_IW : U8).val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) =
        conn.COLD_RX.val ||| conn.COLD_LIMITED.val by
          rw [conn.COLD_IW_eq, conn.COLD_RX_val, conn.COLD_LIMITED_val]; decide,
      Nat.and_or_distrib_left, hot_bit _ hot (by rw [conn.COLD_TX_val, conn.COLD_RX_val]; decide), r.limited]
    rfl
  nonFast := by rw [frame.row]; change row.incarnation.congestion.recovery ≠ .Fast; rw [calm]; decide
  owned := by rw [frame.row]; exact r.owned
  noReports := by rw [frame.row]; exact r.reports
  reset := by rw [frame.row]; exact r.reset
  resend := by rw [frame.row]; exact r.resend
  keepAlive := by rw [frame.row]; exact r.keepAlive
  retry := frame.retry.trans r.retry
  noHold := by rw [frame.row]; exact r.timerHold
  ackOwed := by rw [frame.row]
  ackTimer := frame.ackTimer
  persist := frame.persist
  timeWait := frame.timeWait.trans waits
  idleTimer := frame.idleTimer.trans r.idleTimer
  wake := wake
  idle := by rw [frame.row]; exact r.idle
  now := by rw [frame.row]; exact r.now

/-- After the ACK the client is settled again, in FIN-WAIT-2, with the window the ACK gave it. -/
theorem RowBetween.fin_wait_two {offered : U16} (ack : LoopbackFinWaitTwoAckReadback sent after offered)
    (next : U64) (nextAt : sent.incarnation.send.max = next) :
    RowBetween { after with owes := false } .FinWait2 localPort remotePort next recvNext offered.val 8186 where
  state := ack.quiet.state
  ends := ack.ends.trans (by rw [frame.row]; exact r.ends)
  checksum := by
    change TxChecksumAndMtuOk after
    have kept : TxChecksumAndMtuOk sent := by rw [frame.row]; exact r.checksum
    unfold TxChecksumAndMtuOk conn.Conn.ends conn.Conn.tx_base_sum conn.Conn.tx_max_len at kept ⊢
    rw [ack.ends, ack.txSum, ack.txMax]
    exact kept
  owned := ack.owned
  now := ack.now.trans (by rw [frame.row]; exact r.now)
  owes := rfl
  ackOwed := ack.quiet.ack
  idle := ack.idle
  resend := ack.quiet.resend
  keepAlive := ack.quiet.keepAlive
  lastKeepAlive := ack.lastKeepAlive.trans (by rw [frame.row]; exact r.lastKeepAlive)
  noFar := ack.settled.noFar.trans (by rw [frame.row]; exact r.noFar)
  reset := ack.quiet.reset
  reports := ack.noReports
  ackDelay := by
    change after.settings.ack_delay_ms = 0#u64
    rw [ack.settled.settings, frame.row]
    exact r.ackDelay
  issCycle := by
    change seq.CYCLE.val ≤ after.incarnation.send.iss.val
    rw [ack.settled.iss, sent_iss frame]
    exact r.issCycle
  pastIss := by
    change after.incarnation.send.iss.val < after.incarnation.send.una.val
    have order := r.pastIss
    change row.incarnation.send.iss.val < row.incarnation.send.una.val at order
    rw [r.sendUna] at order
    rw [ack.settled.iss, sent_iss frame, ack.sendUna, sent_max r frame]
    omega
  sendUna := ack.sendUna.trans nextAt
  sendNext := ack.sendNext.trans nextAt
  sendMax := ack.sendMax.trans nextAt
  sendWindow := by
    refine ⟨?_, ack.sendWindow.2⟩
    change after.incarnation.send.window.val = offered.val
    rw [ack.sendWindow.1]
    exact loopback_window_val offered
  sendEmpty := ack.quiet.empty
  sendRing := ack.sendRing
  retry := ack.quiet.noPathRetry
  emptyFlight := by
    change ∀ iss una top text, FlightWf (runsLaw vecTcpStorageLaws) after.flight iss una top text
    rw [ack.settled.flight]
    exact sent_flight r frame
  sackedEmpty := ack.settled.sackedEmpty
  congestion := ack.settled.congestion
  rttConfig := by
    change (RttProofs.config after.incarnation.rtt_config).Valid
    rw [ack.settled.rttConfig, frame.row]
    exact r.rttConfig
  rtt := ack.settled.rtt
  rto := ack.settled.rto (by rw [frame.row]; exact r.rto)
  timerHold := by
    change after.incarnation.ecn.timer_hold = false
    rw [ack.settled.ecn, frame.row]
    exact r.timerHold
  received := by
    change after.incarnation.recv.next = recvNext
    rw [ack.recv]
    exact sent_recv r frame
  recvEdge := by
    change after.incarnation.recv.edge.val = recvNext.val + 8186
    rw [ack.recv, frame.row]
    exact r.recvEdge
  recvCapacity := by
    change after.recv_buffer.storage.val.length = 8192
    rw [ack.recvRing, frame.row]
    exact r.recvCapacity
  early := by
    change after.early.len = 0#usize
    rw [ack.settled.early, frame.row]
    exact r.early
  sendMss := by change after.incarnation.agreed.send_mss = _; rw [ack.agreed, frame.row]; exact r.sendMss
  sendShift := by change after.incarnation.agreed.send_shift = _; rw [ack.agreed, frame.row]; exact r.sendShift
  receiveShift := by change after.incarnation.agreed.receive_shift = _; rw [ack.agreed, frame.row]; exact r.receiveShift
  stamps := by change after.incarnation.agreed.stamps = _; rw [ack.agreed, frame.row]; exact r.stamps
  ecn := by change after.incarnation.agreed.ecn = _; rw [ack.agreed, frame.row]; exact r.ecn
  retransmitTimer := ack.settled.retransmitTimer
  persistTimer := ack.persist
  ackTimer := ack.ackTimer
  idleTimer := ack.idleTimer
  wake := ack.quiet.wake
  cold := ack.settled.cold
  warm := ack.coldTxFalse
  limited := by
    have warm := congrArg UScalar.val ack.quiet.warm
    rw [UScalar.val_and, planNewColdMask_eq] at warm
    change after.incarnation.cold_mask.val &&& 25 = 0 at warm
    change after.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0
    rw [conn.COLD_LIMITED_val, show (16 : Nat) = 25 &&& 16 by decide, ← Nat.and_assoc, warm, Nat.zero_and]

end sent

#print axioms RowBetween.fin_ready
#print axioms RowBetween.advancing
#print axioms RowBetween.prediction
#print axioms RowBetween.quiet_input
#print axioms RowBetween.fin_wait_two

end StackGlue.Poll.TcpLoopback
