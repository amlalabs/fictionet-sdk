import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerClose

/-! The exact CloseWait row is ready for the reverse FIN after native close. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

theorem loopback_queued_server_mask (row : LoopbackTcpRow)
    (txClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (limitedClear : row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0) :
    (loopbackServerCloseRow row).incarnation.cold_mask &&& planNewColdMask = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have tx := congrArg UScalar.val txClear
  rw [UScalar.val_and] at tx
  change (row.incarnation.cold_mask.val &&& (~~~conn.COLD_IW).val) &&&
    planNewColdMask.val = 0
  rw [Nat.and_assoc,
    show (~~~conn.COLD_IW).val &&& planNewColdMask.val =
        conn.COLD_TX.val ||| conn.COLD_LIMITED.val by
      rw [conn.COLD_IW_eq, planNewColdMask_eq, conn.COLD_TX_val, conn.COLD_LIMITED_val]; decide,
    Nat.and_or_distrib_left, tx, limitedClear]
  rfl

/-- The peer's ACK emission retains the receive readbacks, and the actual
server close clears the initial-window bit before planning a reverse FIN. -/
theorem loopback_reverse_fin_ready_after_peer_ack {before receiver : LoopbackTcpRow}
    (ready : LoopbackFinReceiveReady before) (original : LoopbackFinPeerBeforeFields before)
    (received : LoopbackFinReceived before receiver) (readback : LoopbackFinOpenReadback before receiver)
    (pastIss : before.incarnation.send.iss < before.incarnation.send.next)
    (limited : before.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0) :
    LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)) := by
  have fields := loopback_fin_peer_ack_fields_of_receive ready original received readback
  have limitedNow := readback.arrival.limited.trans limited
  have mask := loopback_queued_server_mask (loopbackPureAckSentRow receiver) fields.coldClear limitedNow
  refine {
    state := rfl
    queued := rfl
    empty := fields.empty
    drainedUna := fields.drained.symm
    drainedMax := ?_
    sendOpen := by
      refine ⟨?_, received.window.2⟩
      change receiver.incarnation.send.window ≠ 0#u64
      rw [received.window.1]
      decide
    seqBound := ?_
    pastIss := ?_
    resend := fields.resend
    noPathRetry := fields.retry
    keepAlive := fields.keepAlive
    reset := fields.reset
    idle := fields.idle
    coldClear := ?_
    planWarm := mask
    shift := fields.receiveShift
    edge := fields.edge
    recvCap := fields.recvCap
    recvLen := fields.recvLen
    mss := fields.sendMss
    stamps := fields.stamps
    network := fields.network
    checksum := fields.checksum
    now := fields.now
    wake := fields.wake
    owes := rfl }
  · change receiver.incarnation.send.max = receiver.incarnation.send.next
    rw [received.sendMax, received.sendNext, ready.sendDrained, original.drained]
  · change receiver.incarnation.send.next.val + 1 ≤ U64.max
    rw [received.sendNext, original.drained, U64.max_eq]
    have h := ready.sendBound
    omega
  · change receiver.incarnation.send.iss < receiver.incarnation.send.next
    rwa [readback.iss, received.sendNext]
  · apply UScalar.eq_of_val_eq
    have tx := congrArg UScalar.val fields.coldClear
    rw [UScalar.val_and] at tx
    change (receiver.incarnation.cold_mask.val &&& (~~~conn.COLD_IW).val) &&& conn.COLD_TX.val = 0
    rwa [Nat.and_assoc, show (~~~conn.COLD_IW).val &&& conn.COLD_TX.val = conn.COLD_TX.val by
      rw [conn.COLD_IW_eq, conn.COLD_TX_val]; decide]

/-- Native FIN receive, pure ACK emission and the remaining close preserve
the retransmit and idle timer inputs used to arm this reverse FIN. -/
theorem loopback_reverse_fin_timing_after_peer_ack {before receiver : LoopbackTcpRow}
    (readback : LoopbackFinOpenReadback before receiver) :
    (loopbackPureAckSentRow receiver).incarnation.timers = before.incarnation.timers ∧
    rtoMs (loopbackServerCloseRow (loopbackPureAckSentRow receiver)) = rtoMs before := by
  refine ⟨readback.arrival.timers, ?_⟩
  unfold rtoMs
  change (if receiver.incarnation.rtt.rto > UScalar.cast .U128 seq.FAR then seq.FAR
    else UScalar.cast .U64 receiver.incarnation.rtt.rto) = _
  rw [readback.arrival.rtt]

#print axioms loopback_reverse_fin_ready_after_peer_ack
#print axioms loopback_reverse_fin_timing_after_peer_ack

end StackGlue.Poll
