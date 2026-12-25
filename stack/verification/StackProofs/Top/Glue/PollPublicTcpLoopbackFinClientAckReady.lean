import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckPredictedTake
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckQuietReadback
import TcpLayer.Lemmas.Flight.FinHistory

/-! The actual first FIN sender holds the native advancing-ACK inputs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private theorem client_close_mask (client : LoopbackTcpRow) (bits : Nat)
    (disjoint : (~~~conn.COLD_IW : U8).val &&& bits = bits) :
    (loopbackClientCloseRow client).incarnation.cold_mask.val &&& bits =
      client.incarnation.cold_mask.val &&& bits := by
  change (client.incarnation.cold_mask &&& ~~~conn.COLD_IW).val &&& bits = _
  rw [UScalar.val_and, Nat.and_assoc, disjoint]

theorem loopback_cold_sound_client_close (client : LoopbackTcpRow)
    (state : client.incarnation.state = .Established) (sound : ColdMaskSound client) :
    ColdMaskSound (loopbackClientCloseRow client) := by
  let queued := loopbackClientCloseRow client
  have tx : coldTx queued = coldTx client := by
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed conn.Conn.send_cold
      conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only [queued, loopbackClientCloseRow]
    rw [state]
    rfl
  have rx : coldRx queued = coldRx client := rfl
  constructor
  · intro active
    rw [client_close_mask client conn.COLD_TX.val (by rw [conn.COLD_IW_eq, conn.COLD_TX_val]; decide)]
    exact sound.1 (tx ▸ active)
  · intro active
    rw [client_close_mask client conn.COLD_RX.val (by rw [conn.COLD_IW_eq, conn.COLD_RX_val]; decide)]
    exact sound.2 (rx ▸ active)

theorem loopback_cold_sound_first_fin {before sent : LoopbackTcpRow}
    (frame : LoopbackFinSentReadback before sent)
    (state : before.incarnation.state = .FinWait1) (sound : ColdMaskSound before) :
    ColdMaskSound sent := by
  have mask : sent.incarnation.cold_mask = before.incarnation.cold_mask := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.cold_mask) frame.row
    exact kept
  have tx : coldTx sent = coldTx before := by
    conv_lhs => rw [frame.row]
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed conn.Conn.send_cold
      conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only
    rw [frame.state, state]
  have rx : coldRx sent = coldRx { before with incarnation.retrans.r1_advised := sent.incarnation.retrans.r1_advised } := by
    conv_lhs => rw [frame.row]
    rfl
  exact loopback_sent_cold_sound before sent mask tx rx frame.r1 sound

/-- Native readbacks of the exact sent client row after close poll one. -/
structure LoopbackFirstFinClientAckFields (sent : LoopbackTcpRow) : Prop where
  advancing : LoopbackFinAdvancingAckReady sent
  prediction : LoopbackFinAckPredictionReads sent
  quietInput : LoopbackFinQuietAckInput sent
  empty : sent.send_buffer.len = 0#usize
  owned : sent.orphaned = false
  reportsPending : sent.reports.pending = false
  recvFin : sent.incarnation.recv.fin = false
  recvEdge : sent.incarnation.recv.edge.val = sent.incarnation.recv.next.val + 8186
  recvCap : sent.recv_buffer.storage.val.length = 8192
  recvLen : sent.recv_buffer.len = 0#usize
  receiveShift : sent.incarnation.agreed.receive_shift = 0#u8
  sendMss : sent.incarnation.agreed.send_mss = 1460#u64
  network : sent.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TxChecksumAndMtuOk sent
  agreedEcn : sent.incarnation.agreed.ecn = .Off
  reset : sent.reset = .None
  resend : sent.incarnation.resend = .No
  keepAliveOwed : sent.incarnation.keep_alive_owed = .No
  recovery : sent.incarnation.congestion.recovery = .None
  hotRx : sent.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8
  ackTimer : sent.incarnation.timers.ack = seq.FAR
  persistTimer : sent.incarnation.timers.persist = seq.FAR
  timeWait : sent.incarnation.timers.time_wait = seq.FAR
  idleTimer : sent.incarnation.timers.idle = seq.FAR

/-- The exact reached first FIN sends one control sequence number from the
same drained client, with its retained ring, flight, scoreboard and clocks. -/
theorem LoopbackTcpEchoFourthFifth.first_fin_client_ack_fields
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {packet out : Slice U8}
    {sentServer : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientHandle : sockets.TcpHandle} {serverEnd : U64}
    (echo : LoopbackTcpEchoFourthFifth ifc ss packet sentServer extra clientHandle out serverEnd)
    (first : LoopbackTcpFirstClosePoll echo.fourth.ifcAfter echo.fifth.socketsAfter
      clientHandle echo.serverAcked (loopbackEchoClientDrained echo.receiver) extra)
    (sendLimit : echo.receiver.incarnation.send.next.val + 1 ≤ seq.LIMIT.val)
    (recvLimit : echo.receiver.incarnation.recv.next.val < seq.LIMIT.val) :
    LoopbackFirstFinClientAckFields first.sent := by
  let client := loopbackEchoClientDrained echo.receiver
  let queued := loopbackClientCloseRow client
  have frame : LoopbackFinSentReadback queued first.sent := first.sentReadback
  have fields := echo.receiverFields
  have native := echo.receiverFinFields
  have state : first.sent.incarnation.state = .FinWait1 := frame.state
  have una : first.sent.incarnation.send.una = echo.receiver.incarnation.send.next :=
    frame.una.trans fields.drained.symm
  have step : first.sent.incarnation.send.max.val = echo.receiver.incarnation.send.next.val + 1 := frame.step
  have next : first.sent.incarnation.send.next = first.sent.incarnation.send.max := frame.nextMax
  have receive : first.sent.incarnation.recv.next = echo.receiver.incarnation.recv.next := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.recv.next) frame.row
    exact kept
  have iss : first.sent.incarnation.send.iss = echo.receiver.incarnation.send.iss := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.send.iss) frame.row
    exact kept
  have cold : ColdMaskSound first.sent :=
    loopback_cold_sound_first_fin frame rfl (loopback_cold_sound_client_close client fields.state native.cold)
  have flight : RowFlightWf (runsLaw vecTcpStorageLaws) first.sent := by
    have prior : FlightWf (runsLaw vecTcpStorageLaws) queued.flight first.sent.incarnation.send.iss.val
        first.sent.incarnation.send.una.val first.sent.incarnation.send.max.val
        (textStart first.sent + first.sent.send_buffer.len.val) := native.emptyFlight _ _ _ _
    obtain ⟨tracked, record, valid⟩ := TcpLayerFlight.flight_record_fin_total 20#u64 false prior
    rw [Result.ok_injective (record.symm.trans frame.flightCall)] at valid
    exact valid
  have sackLen : first.sent.sacked.len = 0#usize := by rw [frame.row]; exact native.sackedEmpty
  have mask : first.sent.incarnation.cold_mask = queued.incarnation.cold_mask := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.cold_mask) frame.row
    exact kept
  have nativeWarm : first.sent.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [mask, UScalar.val_and, TcpEffect.planNewColdMask_eq]
    change (echo.receiver.incarnation.cold_mask &&& ~~~conn.COLD_IW).val &&& 25 = 0
    rw [UScalar.val_and, Nat.and_assoc, show (~~~conn.COLD_IW : U8).val &&& 25 = 17 by rw [conn.COLD_IW_eq]; decide]
    exact echo.receiverHot
  have noHold : first.sent.incarnation.ecn.timer_hold = false := by
    have warm := congrArg UScalar.val nativeWarm
    rw [UScalar.val_and, TcpEffect.planNewColdMask_eq] at warm
    change first.sent.incarnation.cold_mask.val &&& 25 = 0 at warm
    have tx : first.sent.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
      rw [conn.COLD_TX_val]
      have keep : first.sent.incarnation.cold_mask.val &&& 25 &&& 1 =
          first.sent.incarnation.cold_mask.val &&& 1 := by
        rw [Nat.and_assoc, show (25 : Nat) &&& 1 = 1 by decide]
      rw [← keep, warm, Nat.zero_and]
    apply Bool.eq_false_of_not_eq_true
    intro hold
    have nativeTx : coldTx first.sent = true := by
      change first.sent.ecn.timer_hold = true at hold
      simp [coldTx, hold, Bool.or_assoc]
    exact cold.1 nativeTx tx
  have hotRx : first.sent.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [mask, UScalar.val_and, UScalar.val_or]
    rw [client_close_mask client (conn.COLD_RX.val ||| conn.COLD_LIMITED.val)
      (by rw [conn.COLD_IW_eq, conn.COLD_RX_val, conn.COLD_LIMITED_val]; decide)]
    change echo.receiver.incarnation.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0
    have rx := congrArg UScalar.val echo.receiverColdRxClear
    rw [UScalar.val_and] at rx
    have limited : echo.receiver.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0 := by
      rw [conn.COLD_LIMITED_val]
      have slice : echo.receiver.incarnation.cold_mask.val &&& 17 &&& 16 =
          echo.receiver.incarnation.cold_mask.val &&& 16 := by
        rw [Nat.and_assoc, show (17 : Nat) &&& 16 = 16 by decide]
      rw [← slice, echo.receiverHot, Nat.zero_and]
    rw [Nat.and_or_distrib_left, rx, limited]
    rfl
  exact {
    advancing := {
      state := .inl state
      fin := by rw [una]; exact frame.fin
      unitFlight := by rw [una]; exact step
      sendNext := next
      coldMask := cold
      sendRing := by rw [frame.row]; exact native.sendRing
      flight := ⟨flight, by
        intro same
        have order := echo.receiverPastIss
        change echo.receiver.incarnation.send.iss.val < echo.receiver.incarnation.send.next.val at order
        rw [iss] at same
        have value := congrArg UScalar.val same
        rw [step] at value
        omega⟩
      sacked := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [TcpLayerSackInv.boardOf, sackLen, TcpProtoSpec.SackRecovery.Apart]
      issSpace := by rw [iss]; exact native.issCycle
      pastIss := by rw [iss, una]; exact echo.receiverPastIss
      maxBound := by rw [step]; exact sendLimit
      recvBound := by rw [receive]; exact recvLimit
      shift := by rw [frame.row]; change echo.receiver.incarnation.agreed.send_shift.val ≤ 14
                  rw [native.sendShift]; decide
      congestion := by rw [frame.row]; exact native.congestion
      rttConfig := by rw [frame.row]; exact native.rttConfigValid
      rttBound := by rw [frame.row]; exact native.rtt }
    prediction := {
      idle := by rw [frame.row]; exact fields.idle
      early := by rw [frame.row]; exact native.earlyLen
      keepAlive := by rw [frame.row]; exact native.lastKeepAlive
      sendWindow := by rw [frame.row]; change 0#u64 < echo.receiver.incarnation.send.window
                       rw [native.sendWindow.1]; decide
      wake := first.sentWake
      noFar := by rw [frame.row]; exact native.twAtFar
      stamps := by rw [frame.row]; exact fields.stamps
      shift := by rw [frame.row]; exact native.sendShift
      now := by rw [frame.row]; exact fields.now }
    quietInput := {
      window := by rw [frame.row]; exact ⟨congrArg UScalar.val native.sendWindow.1, native.sendWindow.2⟩
      warm := nativeWarm
      hotRx
      nonFast := by rw [frame.row]; change echo.receiver.incarnation.congestion.recovery ≠ .Fast
                    rw [native.recovery]; decide
      owned := by rw [frame.row]; exact echo.receiverOwned
      noReports := by rw [frame.row]; exact echo.receiverNoReports
      reset := by rw [frame.row]; exact fields.reset
      resend := by rw [frame.row]; exact fields.resend
      keepAlive := by rw [frame.row]; exact fields.keepAlive
      retry := frame.retry.trans fields.retry
      noHold
      ackOwed := by rw [frame.row]
      ackTimer := frame.ackTimer
      persist := frame.persist
      timeWait := frame.timeWait.trans echo.receiverTimeWait
      idleTimer := frame.idleTimer.trans echo.receiverIdleTimer
      wake := first.sentWake
      idle := by rw [frame.row]; exact fields.idle
      now := by rw [frame.row]; exact fields.now }
    empty := by rw [frame.row]; exact fields.empty
    owned := by rw [frame.row]; exact echo.receiverOwned
    reportsPending := by rw [frame.row]; exact echo.receiverNoReports
    recvFin := by rw [frame.row]; exact native.recvFin
    recvEdge := by rw [frame.row]; exact fields.edge
    recvCap := by rw [frame.row]; exact fields.recvCap
    recvLen := by rw [frame.row]; rfl
    receiveShift := by rw [frame.row]; exact fields.receiveShift
    sendMss := by rw [frame.row]; exact fields.sendMss
    network := by rw [frame.row]; exact fields.network
    checksum := by rw [frame.row]; exact fields.checksum
    agreedEcn := by rw [frame.row]; exact native.agreedEcn
    reset := by rw [frame.row]; exact fields.reset
    resend := by rw [frame.row]; exact fields.resend
    keepAliveOwed := by rw [frame.row]; exact fields.keepAlive
    recovery := by rw [frame.row]; exact native.recovery
    hotRx
    ackTimer := frame.ackTimer
    persistTimer := frame.persist
    timeWait := frame.timeWait.trans echo.receiverTimeWait
    idleTimer := frame.idleTimer.trans echo.receiverIdleTimer }

#print axioms LoopbackTcpEchoFourthFifth.first_fin_client_ack_fields

end StackGlue.Poll
