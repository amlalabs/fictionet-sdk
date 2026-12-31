import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSeams
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseAckReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckReached

/-! # The two rows before the server closes, as the steps of the close need them

The server has six octets unread and 8179 to its right edge. The client's FIN is acknowledged. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {server client : sockets.TcpHandle} {serverPort clientPort : U16}
  {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} {i : Net.Iface} {ss : Net.Sockets}

/-- The server's row is ready to send its FIN once its application has closed. -/
theorem AfterFin.serverReady (a : AfterFin server client serverPort clientPort spare i ss) :
    LoopbackReverseFinReady (loopbackServerCloseRow a.serverRow) 8179#u16 6#usize where
  state := rfl
  queued := rfl
  empty := a.server.sendEmpty
  drainedUna := a.server.sendUna.trans a.server.sendNext.symm
  drainedMax := a.server.sendMax.trans a.server.sendNext.symm
  sendOpen := ⟨fun closed => by
    have none : a.serverRow.incarnation.send.window.val = 0 := congrArg UScalar.val closed
    have := a.server.sendWindow.1
    omega, a.server.sendWindow.2⟩
  seqBound := by
    change a.serverRow.incarnation.send.next.val + 1 ≤ U64.max
    rw [a.server.sendNext, U64.max_eq]
    have := a.serverBound
    omega
  pastIss := by
    change a.serverRow.incarnation.send.iss < a.serverRow.incarnation.send.next
    rw [a.server.sendNext, ← a.server.sendUna]
    exact a.server.pastIss
  resend := a.server.resend
  noPathRetry := a.server.retry
  keepAlive := a.server.keepAlive
  reset := a.server.reset
  idle := a.server.idle
  coldClear := by
    apply UScalar.eq_of_val_eq
    have tx := congrArg UScalar.val a.serverHot
    rw [UScalar.val_and] at tx
    change (a.serverRow.incarnation.cold_mask.val &&& (~~~conn.COLD_IW).val) &&& conn.COLD_TX.val = 0
    rwa [Nat.and_assoc, show (~~~conn.COLD_IW).val &&& conn.COLD_TX.val = conn.COLD_TX.val by
      rw [conn.COLD_IW_eq, conn.COLD_TX_val]; decide]
  planWarm := loopback_queued_server_mask a.serverRow a.serverHot a.server.limited
  shift := a.server.receiveShift
  edge := by
    change a.serverRow.incarnation.recv.edge.val = a.serverRow.incarnation.recv.next.val + _
    rw [a.server.received]
    exact a.server.recvEdge
  recvCap := a.server.recvCapacity
  recvLen := a.holds.length
  mss := a.server.sendMss
  stamps := a.server.stamps
  network := congrArg conn.Ends.network a.server.ends
  checksum := a.server.checksum
  now := a.server.now
  wake := a.server.wake
  owes := rfl

/-- What the last ACK needs of the server's row, before the FIN is sent. -/
theorem AfterFin.serverBeforeFin (a : AfterFin server client serverPort clientPort spare i ss) :
    LoopbackLastAckBeforeFin (loopbackServerCloseRow a.serverRow) where
  cold := loopback_server_close_cold_sound a.serverRow a.server.state a.server.cold
  sendRing := a.server.sendRing
  flight := a.server.flight
  sackedEmpty := a.server.sackedEmpty
  issCycle := a.server.issCycle
  sendLimit := by
    change a.serverRow.incarnation.send.next.val + 1 ≤ seq.LIMIT.val
    rw [a.server.sendNext, seq.LIMIT_val]
    have := a.serverBound
    omega
  recvLimit := by
    change a.serverRow.incarnation.recv.next.val < seq.LIMIT.val
    rw [a.server.received, seq.LIMIT_val]
    have := a.clientBound
    omega
  congestion := a.server.congestion
  rttConfig := a.server.rttConfig
  rtt := a.server.rtt
  early := a.server.early
  lastKeepAlive := a.server.lastKeepAlive
  sendWindow := by
    change 0 < a.serverRow.incarnation.send.window.val
    rw [a.server.sendWindow.1]
    decide
  noFar := a.server.noFar
  sendShift := a.server.sendShift
  urgent := by change a.serverRow.reports.urgent = false; rw [a.serverReports, conn.Reports.EMPTY_eq]
  icmp := by
    change a.serverRow.reports.icmp.active = false
    rw [a.serverReports, conn.Reports.EMPTY_eq, conn.IcmpReport.NONE_eq]
  r1 := by change a.serverRow.reports.r1 = false; rw [a.serverReports, conn.Reports.EMPTY_eq]
  abandoned := by change a.serverRow.reports.abandoned = 0#u64; rw [a.serverReports, conn.Reports.EMPTY_eq]

private theorem past_cycle {row : LoopbackTcpRow} {state : conn.State} {localPort remotePort : U16} {una recvNext : U64}
    {window room : Nat} (row_ : RowBetween row state localPort remotePort una recvNext window room) :
    2 ^ 32 < una.val := by
  have cycle := row_.issCycle
  have past : row.incarnation.send.iss.val < row.incarnation.send.una.val := row_.pastIss
  rw [row_.sendUna] at past
  rw [seq.CYCLE_val] at cycle
  omega

/-- Both directions are past the first cycle of sequence numbers. -/
theorem AfterFin.seqSpace (a : AfterFin server client serverPort clientPort spare i ss) :
    2 ^ 32 < a.serverSeq.val ∧ 2 ^ 32 < a.clientSeq.val :=
  ⟨past_cycle a.server, past_cycle a.client⟩

/-- The client's row is ready for the server's FIN. -/
theorem AfterFin.clientReady (a : AfterFin server client serverPort clientPort spare i ss) :
    LoopbackReverseFinReceiveReady a.clientRow 8179#u16 where
  state := a.client.state
  recvFin := a.clientFin.2
  recvEdge := by rw [a.client.received]; exact a.client.recvEdge
  recvSpace := by rw [a.client.received]; exact Nat.le_of_lt a.seqSpace.1
  recvBound := by
    rw [a.client.received, seq.LIMIT_val]
    have := a.serverBound
    omega
  synAcked := a.client.pastIss
  sendSpace := by rw [a.client.sendUna]; exact Nat.le_of_lt a.seqSpace.2
  sendBound := by
    rw [a.client.sendUna]
    have := a.clientBound
    omega
  sendDrained := a.client.sendMax.trans a.client.sendUna.symm
  sendWindow := ⟨UScalar.eq_of_val_eq (a.client.sendWindow.1.trans (loopback_window_val 8179#u16).symm), a.client.sendWindow.2⟩
  sendShift := a.client.sendShift
  sendEmpty := a.client.sendEmpty
  finSent := .of_sent a.clientFin.1 (by
    rw [a.client.sendNext]
    change a.clientFinAt.val < a.clientSeq.val
    rw [a.finAt]
    exact Nat.lt_succ_self _)
  stamps := a.client.stamps
  ecn := a.client.ecn
  idle := a.client.idle
  lastKeepAlive := a.client.lastKeepAlive

/-- The client's row answers that FIN from TIME-WAIT. -/
theorem AfterFin.clientInput (a : AfterFin server client serverPort clientPort spare i ss) :
    LoopbackReverseFinAckInput a.clientRow where
  quiet := {
    sent := ⟨a.clientFinAt, a.clientFin.1, by
      rw [a.client.sendNext]
      change a.clientFinAt.val < a.clientSeq.val
      rw [a.finAt]
      exact Nat.lt_succ_self _⟩
    empty := a.client.sendEmpty
    drained := a.client.sendNext.trans a.client.sendUna.symm
    past := by
      rw [a.client.sendNext, ← a.client.sendUna]
      exact (ne_of_lt a.client.pastIss).symm
    resend := a.client.resend
    keepAlive := a.client.keepAlive
    noPathRetry := a.client.retry
    reset := a.client.reset }
  receiveShift := a.client.receiveShift
  recvCap := a.client.recvCapacity
  recvLen := a.clientEmpty
  sendMss := a.client.sendMss
  network := congrArg conn.Ends.network a.client.ends
  checksum := a.client.checksum
  early := a.client.early
  cold := a.client.warm
  now := a.client.now

end StackGlue.Poll.TcpLoopback
