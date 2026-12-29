import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAfterEcho
import TcpLayer.Effect.Conn.ReportsEmpty
import TcpLayer.Effect.Conn.IcmpReportNone
import StackProofs.Lemmas.StandardMessages

/-! # The actual echo and first peer FIN give the released server input -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- These report sources are absent before the fixture's final close. -/
structure LoopbackInactiveCloseReports (row : LoopbackTcpRow) : Prop where
  urgent : row.reports.urgent = false
  icmp : row.reports.icmp.active = false
  r1 : row.reports.r1 = false
  abandoned : row.reports.abandoned = 0#u64

/-- The close clears the initial-window bit and leaves the two bits that mark rare state. -/
theorem loopback_server_close_cold_sound (receiver : LoopbackTcpRow)
    (state : receiver.incarnation.state = .CloseWait) (cold : ColdMaskSound receiver) :
    ColdMaskSound (loopbackServerCloseRow receiver) := by
  let queued := loopbackServerCloseRow receiver
  have tx : coldTx queued = coldTx receiver := by
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed conn.Conn.send_cold
      conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only [queued, loopbackServerCloseRow]
    rw [state]
    rfl
  have rx : coldRx queued = coldRx receiver := rfl
  have mask (bits : Nat) (keep : (~~~conn.COLD_IW : U8).val &&& bits = bits) :
      queued.incarnation.cold_mask.val &&& bits = receiver.incarnation.cold_mask.val &&& bits := by
    change (receiver.incarnation.cold_mask &&& ~~~conn.COLD_IW).val &&& bits = _
    rw [UScalar.val_and, Nat.and_assoc, keep]
  constructor
  · intro active
    change queued.incarnation.cold_mask.val &&& conn.COLD_TX.val ≠ 0
    rw [mask conn.COLD_TX.val (by rw [conn.COLD_IW_eq, conn.COLD_TX_val]; decide)]
    exact cold.1 (tx ▸ active)
  · intro active
    change queued.incarnation.cold_mask.val &&& conn.COLD_RX.val ≠ 0
    rw [mask conn.COLD_RX.val (by rw [conn.COLD_IW_eq, conn.COLD_RX_val]; decide)]
    exact cold.2 (rx ▸ active)

private theorem released_server_cold_sound (receiver : LoopbackTcpRow)
    (state : receiver.incarnation.state = .CloseWait) (cold : ColdMaskSound receiver) :
    ColdMaskSound (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) :=
  loopback_server_close_cold_sound (loopbackPureAckSentRow receiver) state cold

/-- The released queued server preserves the actual server's drained ring,
flight, SACK, congestion, RTT and prediction fields through peer FIN input. -/
theorem LoopbackTcpEchoFirstTwoClose.released_server_last_ack_before_fin
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {handle : sockets.TcpHandle}
    {out : Slice U8} {serverPort clientPort : U16} {serverSeq serverEnd clientNext : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra handle out serverEnd}
    (two : LoopbackTcpEchoFirstTwoClose echo)
    (original : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext)
    (inactive : LoopbackInactiveCloseReports sent) :
    LoopbackLastAckBeforeFin (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) := by
  let row := loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)
  have ack := echo.serverReadback
  have arrival := two.readback.arrival
  have reports : row.reports = sent.reports := two.received.reports.trans ack.reports
  refine {
    cold := released_server_cold_sound two.receiver two.received.state arrival.cold
    sendRing := ?_
    flight := RowFlightWf.of_frame ack.flight arrival.flight two.readback.iss two.received.sendUna
      two.received.sendMax (congrArg (fun ring => ring.len) two.received.sendRing)
    sackedEmpty := ?_
    issCycle := ?_
    sendLimit := ?_
    recvLimit := ?_
    congestion := ?_
    rttConfig := ?_
    rtt := ?_
    early := arrival.early
    lastKeepAlive := arrival.lastKeepAlive.trans two.ready.lastKeepAlive
    sendWindow := ?_
    noFar := arrival.noFar.trans ack.noFar
    sendShift := ?_
    urgent := ?_
    icmp := ?_
    r1 := ?_
    abandoned := ?_ }
  · change RingWf _ two.receiver.send_buffer
    rw [two.received.sendRing]
    exact ack.sendRing
  · change two.receiver.sacked.len = 0#usize
    rw [arrival.sacked]
    exact ack.sackedEmpty
  · change seq.CYCLE.val ≤ two.receiver.incarnation.send.iss.val
    rw [two.readback.iss, ack.iss]
    exact original.issCycle
  · change two.receiver.incarnation.send.next.val + 1 ≤ seq.LIMIT.val
    rw [two.received.sendNext, two.peer.drained]
    have bound := two.ready.sendBound
    rw [seq.LIMIT_val]
    omega
  · change two.receiver.incarnation.recv.next.val < seq.LIMIT.val
    rw [two.received.next]
    exact two.ready.recvBound
  · change CongestionWf two.receiver.incarnation.congestion two.receiver.incarnation.cc.cubic
    rw [arrival.congestion, arrival.cc]
    exact ack.congestion
  · change (RttProofs.config two.receiver.incarnation.rtt_config).Valid
    rw [arrival.rttConfig]
    exact ack.rttConfig
  · change (RttProofs.tcp two.receiver.incarnation.rtt).Bounded
    rw [arrival.rtt]
    exact ack.rtt
  · change 0#u64 < two.receiver.incarnation.send.window
    rw [two.received.window.1]
    decide
  · change two.receiver.incarnation.agreed.send_shift = 0#u8
    rw [two.received.agreed]
    exact two.ready.sendShift
  · change row.reports.urgent = false
    rw [reports]
    exact inactive.urgent
  · change row.reports.icmp.active = false
    rw [reports]
    exact inactive.icmp
  · change row.reports.r1 = false
    rw [reports]
    exact inactive.r1
  · change row.reports.abandoned = 0#u64
    rw [reports]
    exact inactive.abandoned

/-- The actual opened, echoed, and released server has no report to drain
before the final ACK queues its native Normal close report. -/
theorem LoopbackTcpEchoFirstTwoClose.released_server_last_ack_before_fin_actual
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {handle : sockets.TcpHandle}
    {out : Slice U8} {serverPort clientPort : U16} {serverSeq serverEnd clientNext : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra handle out serverEnd}
    (two : LoopbackTcpEchoFirstTwoClose echo)
    (original : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext) :
    LoopbackLastAckBeforeFin (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) := by
  apply two.released_server_last_ack_before_fin original
  constructor <;> simp only [original.reports, conn.Reports.EMPTY_eq, conn.IcmpReport.NONE_eq]

#print axioms LoopbackTcpEchoFirstTwoClose.released_server_last_ack_before_fin_actual
#print axioms LoopbackTcpEchoFirstTwoClose.released_server_last_ack_before_fin

end StackGlue.Poll
