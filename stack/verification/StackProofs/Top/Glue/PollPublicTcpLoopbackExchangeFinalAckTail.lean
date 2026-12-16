import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckSendCount

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedAckState

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

/-- The native final ACK preserves these receive and header inputs while
installing the peer's decoded send window. -/
structure LoopbackFinalAckNativeDataFrame (before after : LoopbackTcpRow) (window : U16) : Prop where
  recv : after.incarnation.recv = before.incarnation.recv
  recvBuffer : after.recv_buffer = before.recv_buffer
  early : after.early = before.early
  idle : after.incarnation.idle = before.incarnation.idle
  ends : after.incarnation.ends = before.incarnation.ends
  agreed : after.incarnation.agreed = before.incarnation.agreed
  txBase : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  sendWindow : after.incarnation.send.window = core.convert.num.FromU64U16.from window
  sendFin : after.incarnation.send.fin = .None

/-- Native established readback after the advancing ACK and readiness update. -/
structure LoopbackFinalAckEstablishedDataFrame (before after : LoopbackTcpRow)
    (window : U16) extends LoopbackFinalAckNativeDataFrame before after window where
  hotMask : window = 8192#u16 → after.incarnation.cold_mask.val &&& 19 = 0
  reply : window = 8192#u16 → LoopbackFinalAckReplyFields after
  reports : after.reports = before.reports

private theorem final_ack_open_data_frame (before opened : LoopbackTcpRow)
    (wireSeq : U32) (window : U16) (ack : U64)
    (call : arrive.Conn.ack_of_syn bRef bMut eRef eMut before wireSeq window ack = ok opened)
    (shift : before.incarnation.agreed.send_shift = 0#u8)
    (fin : before.incarnation.send.fin = .None) :
    LoopbackFinalAckNativeDataFrame before opened window ∧
      opened.incarnation.send_cold.iw_sent = before.incarnation.send_cold.iw_sent ∧
      opened.incarnation.timers = before.incarnation.timers := by
  let wnd := core.convert.num.FromU64U16.from window
  have nativeShift : (wnd <<< before.incarnation.agreed.send_shift) = ok wnd := by
    rw [shift]
    obtain ⟨u, run, val⟩ := Library.ok_of_spec (U64.ShiftLeft_spec wnd 0#u8 (by decide))
    rwa [show u = wnd from UScalar.eq_of_val_eq (by simpa using val.1)] at run
  cases (TcpEffect.ack_of_syn_effect bRef bMut eRef eMut before wireSeq window ack opened).mp call with
  | established _ _ readShift _ refresh | finWait1 _ _ readShift _ refresh | other _ readShift _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Result.ok_injective (readShift.symm.trans nativeShift), fin⟩, rfl, rfl⟩

private theorem loopback_ack_window_kept (row : LoopbackTcpRow)
    (position priorUna ack window : U64) (h1 : row.incarnation.send.wl1 = position)
    (h2 : row.incarnation.send.wl2 = ack) (hw : row.incarnation.send.window = window) :
    arrive.Conn.take_window bRef bMut eRef eMut row position priorUna ack window = ok row := by
  refine (TcpEffect.take_window_effect bRef bMut eRef eMut row position priorUna ack window row).mpr
    (.matched ?_ h1 h2)
  rw [TcpEffect.update_window_scaled_eq]
  congr 1
  unfold TcpEffect.updateWindowScaled
  split
  · rw [← hw, ← h1, ← h2]
    simp only [lt_irrefl, ↓reduceIte]
  · rfl

/-- Construct the native prediction tail on the reached server following
checksum acceptance of the final ACK. The result is the row written by the
prediction branch, including its native readiness update. -/
theorem bare_ip_loopback_tcp_server_final_ack_tail_timer_frame
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (seg : arrive.Seg)
    (seqEq : seg.seq = pre.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat pre.srvNext64.val)
    (noStamps : seg.stamps = none) :
    ∃ (opening advanced finalRow : LoopbackTcpRow) (unsent : U64),
      seq.lift_seq pre.serverAfter.incarnation.send.una seg.ack =
        ok pre.srvNext64 ∧
      TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut pre.serverAfter seg
        pre.srvNext64 opening ∧
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening seg.window)
        pre.srvNext64 seg.stamps = ok advanced ∧
      arrive.Conn.take_window bRef bMut eRef eMut advanced advanced.incarnation.recv.next
        opening.incarnation.send.una pre.srvNext64
        (core.convert.num.FromU64U16.from seg.window) = ok advanced ∧
      arrive.Conn.after_ack bRef bMut eRef eMut advanced = ok (.Go, advanced) ∧
      conn.Conn.unsent bRef bMut eRef eMut (tsAfter advanced seg.stamps) = ok unsent ∧
      finalRow = owedAfter (tsAfter advanced seg.stamps) unsent ∧
      finalRow.incarnation.state = .Established ∧
      finalRow.incarnation.send.una = pre.srvNext64 ∧
      finalRow.incarnation.send.max = pre.srvNext64 ∧
      finalRow.incarnation.recv.next = pre.cliNext64 ∧
      finalRow.reports.pending = false ∧ LoopbackFinalAckServerQuiet finalRow ∧
      finalRow.incarnation.timers.wake = seq.FAR ∧
      finalRow.incarnation.last_keep_alive = pre.serverAfter.incarnation.last_keep_alive ∧
      LoopbackFinalAckEstablishedDataFrame pre.serverAfter finalRow seg.window := by
  obtain ⟨lifted, _⟩ := bare_ip_loopback_tcp_server_ack_opened_from_fields pre fields seg seqEq ackEq
  obtain ⟨opening, openCall, state, una, top, recv, wl1, wl2, sendWindow, _, _, openBuffer, openFlight, cold,
    iss, _, fin, openReports, openStorage⟩ :=
    bare_ip_loopback_tcp_server_ack_of_syn_with_storage_from_fields pre fields seg.window
  have due : TcpEffect.AckOfSynDue pre.serverAfter pre.srvNext64 :=
    ⟨Or.inl pre.afterState, by rw [pre.afterUna, pre.srvNextVal]; omega⟩
  have exactOpenCall := openCall
  rw [← seqEq] at openCall
  have nativeOpening : TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut pre.serverAfter
      seg pre.srvNext64 opening := .ackOfSyn due openCall
  have cycle : seq.CYCLE.val ≤ opening.incarnation.send.iss.val := by
    rw [iss, pre.srvIssVal]; omega
  have limit : pre.srvNext64.val ≤ seq.LIMIT.val := by
    rw [pre.srvNextVal, pre.srvIssVal, seq.LIMIT_val]
    have bound : pre.srvIss32.val < 2 ^ 32 := pre.srvIss32.hBounds
    have cycVal : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    rw [cycVal]; omega
  obtain ⟨advanced, advance, advState, advUna, advMax, advRecv, advLen, advWl1, advWl2, advWin,
    advIss, advFin, advReports, readback⟩ :=
    loopback_server_advance_final_ack_with_readback opening seg.window pre.srvNext64
      state fin (una.trans iss.symm) top (by rw [iss, pre.srvNextVal]) cycle limit cold
      (openStorage storage)
  have advRecvNext : advanced.incarnation.recv.next = pre.cliNext64 := by
    rw [advRecv]; exact recv
  have takeWindow := loopback_ack_window_kept advanced advanced.incarnation.recv.next
    opening.incarnation.send.una pre.srvNext64 (core.convert.num.FromU64U16.from seg.window)
    (advWl1.trans (wl1.trans advRecvNext.symm)) (advWl2.trans wl2) (advWin.trans sendWindow)
  have afterAck : arrive.Conn.after_ack bRef bMut eRef eMut advanced = ok (.Go, advanced) :=
    TcpEffect.after_ack_not_acked_eq bRef bMut eRef eMut (by
      rintro ⟨finAt, e, _⟩
      rw [advFin] at e
      cases e)
  have noTimestamp : tsAfter advanced seg.stamps = advanced := by
    rw [noStamps]; unfold tsAfter; cases advanced.agreed.stamps <;> rfl
  obtain ⟨unsent, unsentRun⟩ : ∃ u, conn.Conn.unsent bRef bMut eRef eMut advanced = ok u := by
    rw [conn.Conn.unsent_eq, TcpEffect.sub0_eq, Std.bind_ok, lift, Std.bind_ok, TcpEffect.sub0_eq]
    exact ⟨_, rfl⟩
  have empty : advanced.send_buffer.len.val = 0 := by
    rw [advLen, openBuffer, fields.sendBufLen]
    rfl
  have noOutput :=
    loopback_final_ack_server_quiet_with_timer_frame pre fields opening advanced seg.window unsent exactOpenCall
      advance readback empty advFin top (advIss.trans iss) una unsentRun
  obtain ⟨openedData, openedCount, openedTimers⟩ := final_ack_open_data_frame _ _ pre.cliAck32 seg.window pre.srvNext64 exactOpenCall
    fields.sendShift fields.sendFin
  let input : LoopbackTcpRow := { loopbackServerAckAdvanceInput opening seg.window with recovery_exit := none }
  have advanceInner : arrive.Conn.advance_una_inner bRef bMut eRef eMut input pre.srvNext64 seg.stamps false =
      ok advanced := by
    rw [noStamps]
    rw [TcpEffect.advance_una_eq] at advance
    exact advance
  have stores := TcpLayerArrive.una_step_receive_storage bRef bMut eRef eMut input seg pre.srvNext64
    true (fun _ => false) false false advanced (by simpa only [ite_true] using advanceInner)
  have advancedSendBuffer :
      advanced.send_buffer = { pre.serverAfter.send_buffer with start := 0#usize, len := 0#usize } := by
    obtain ⟨consumed, _, _, buffer, _, _⟩ := readback.flight.updates
    cases buffer with
    | clear _ clear =>
      rw [TcpEffect.ring_clear_eq] at clear
      rw [← Result.ok_injective clear, openBuffer]
    | consume small _ =>
      rw [openBuffer, fields.sendBufLen] at small
      exact False.elim (Nat.not_lt_zero _ small)
  have openedHold : opening.incarnation.ecn.timer_hold = false := by
    cases (TcpEffect.ack_of_syn_effect bRef bMut eRef eMut pre.serverAfter pre.cliAck32
      seg.window pre.srvNext64 opening).mp exactOpenCall with
    | established _ _ _ _ refresh | finWait1 _ _ _ _ refresh | other _ _ _ refresh =>
      obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
      exact fields.noTimerHold
  have advancedReply (window : seg.window = 8192#u16) :
      advanced.incarnation.cold_mask.val &&& 19 = 0 ∧ LoopbackFinalAckReplyFields advanced := by
    have openedRun := exactOpenCall
    rw [window] at openedRun
    obtain ⟨hot, cong⟩ :=
      loopback_server_ack_of_syn_hot_mask pre.serverAfter opening pre.cliAck32 pre.srvNext64
        pre.afterState fields.sendFin fields.sendShift fields.sendWindow
        (fields.nativeColdTx.trans pre.beforeColdTx) (fields.nativeColdRx.trans pre.beforeColdRx)
        (by rw [fields.mask]; exact pre.beforeHot) openedRun
    have noFast : opening.incarnation.congestion.recovery ≠ .Fast := by
      rw [cong, fields.recovery]
      decide
    obtain ⟨kept, grows⟩ := loopback_server_advance_final_ack_hot_fields opening advanced seg.window
      pre.srvNext64 none hot noFast advance
    have cwndEq : opening.incarnation.congestion.cwnd.val = 4380 := by rw [cong, fields.cwnd]
    have bound : opening.incarnation.congestion.cwnd.val ≤ 1073725440 := by rw [cwndEq]; decide
    have cwnd := grows bound
    rw [cwndEq] at cwnd
    have count := loopback_advance_una_inner_keeps_iw_sent advanceInner hot noFast
    have rxLimited : (input.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val]
      exact loopback_hot_mask_projection hot 18 (by decide)
    have finalRecovery := TcpEffect.advance_una_inner_hot_recovery_none bRef bMut eRef eMut
      advanceInner rxLimited noFast
    have timers := openedTimers.trans fields.timers
    obtain ⟨openedRtt, openedConfig⟩ :=
      loopback_server_ack_of_syn_retains_rtt _ _ _ _ _ exactOpenCall
    have originalRto : opening.incarnation.rtt.rto = 1000#u128 := by
      rw [openedRtt]
      exact fields.rttInitial
    have rtoRange := readback.rtoRange seg noStamps (openedConfig.trans fields.rttConfigDefault)
      (by rw [originalRto]; decide) (by rw [originalRto]; decide)
    have openedRetry : opening.flight.retry_end = 0#u64 := by rw [openFlight, fields.flightRetryEnd]
    have flight := readback.emptyFlight (openStorage storage).flight top
      (by rw [iss, pre.srvNextVal]) openedRetry
    exact ⟨kept, {
      sendStart := by rw [advancedSendBuffer]
      sendStorage := by rw [advancedSendBuffer]; exact fields.sendBufStorage
      retransmitFar := readback.retransmit top openedHold
      cwnd := Nat.le_trans (by decide) cwnd
      iwSent := count.trans (openedCount.trans fields.iwSentZero)
      issBound := by
        rw [advIss, iss, pre.srvIssVal, seq.CYCLE_val]
        have wire := pre.srvIss32.hBounds
        change pre.srvIss32.val < 4294967296 at wire
        have max : U64.max = 18446744073709551615 := by scalar_tac
        omega
      issFloor := readback.issFloor
      issBelow := by rw [advIss, iss, advUna, pre.srvNextVal]; omega
      timeWait := by rw [readback.timeWaitTimer, timers]; unfold conn.Timers.NONE; rfl
      idleTimer := by rw [readback.idleTimer, timers]; unfold conn.Timers.NONE; rfl
      noTimerHold := (congrArg conn.EcnState.timer_hold readback.ecn).trans openedHold
      coldSound := readback.coldSound
      recovery := finalRecovery
      congestionWf := readback.congestionWf
      rttConfig := readback.rttConfig
      rttBounded := readback.rttBounded
      defaultRttConfig := readback.sameRttConfig.trans (openedConfig.trans fields.rttConfigDefault)
      initialRtoRange := rtoRange
      rtoPositive := by
        change 0 < (TcpEffect.rtoMs advanced).val
        rw [TcpEffect.rtoMs_val_of_bounded advanced rtoRange.2]
        exact Nat.lt_of_lt_of_le (by decide) rtoRange.1
      sackedLen := readback.sackedLen
      emptyFlight := flight }⟩
  have nativeData : LoopbackFinalAckNativeDataFrame pre.serverAfter advanced seg.window := by
    exact ⟨advRecv.trans openedData.recv, stores.1.trans openedData.recvBuffer,
      stores.2.trans openedData.early, readback.idle.trans openedData.idle,
      readback.ends.trans openedData.ends, readback.agreed.trans openedData.agreed,
      readback.txBase.trans openedData.txBase, readback.txMax.trans openedData.txMax,
      advWin.trans openedData.sendWindow, advFin⟩
  rw [← noStamps] at advance
  rw [← noTimestamp] at unsentRun
  refine ⟨opening, advanced, owedAfter (tsAfter advanced seg.stamps) unsent, unsent, lifted,
    nativeOpening, advance, takeWindow, afterAck, unsentRun, rfl, ?_, ?_, ?_, ?_, ?_, ?last⟩
  all_goals rw [noTimestamp]
  case last =>
    refine ⟨noOutput.1, noOutput.2.1, noOutput.2.2, ?_⟩
    unfold owedAfter
    split
    · exact ⟨⟨nativeData.recv, nativeData.recvBuffer, nativeData.early, nativeData.idle,
        nativeData.ends, nativeData.agreed, nativeData.txBase, nativeData.txMax,
        nativeData.sendWindow, nativeData.sendFin⟩,
        fun w => (advancedReply w).1, fun w => by
          obtain ⟨start, buf, timer, cwnd, count, issBound, floor, below, timeWait, idleTimer,
            hold, cold, recovery, cong, rconfig, rtt, sameConfig, range, rto, sack, flight⟩ := (advancedReply w).2
          exact ⟨start, buf, timer, cwnd, count, issBound, floor, below, timeWait, idleTimer,
            hold, cold, recovery, cong, rconfig, rtt, sameConfig, range, rto, sack, flight⟩,
        advReports.trans openReports⟩
    · exact ⟨nativeData, fun w => (advancedReply w).1, fun w => (advancedReply w).2,
        advReports.trans openReports⟩
  all_goals unfold owedAfter; split
  all_goals first
    | exact advState
    | exact advUna
    | exact advMax
    | exact advRecvNext
    | rw [advReports, openReports]; exact pre.afterReportsPending

theorem bare_ip_loopback_tcp_server_final_ack_tail_quiet_from_fields
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (seg : arrive.Seg)
    (seqEq : seg.seq = pre.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat pre.srvNext64.val)
    (noStamps : seg.stamps = none) :
    ∃ (opening advanced finalRow : LoopbackTcpRow) (unsent : U64),
      seq.lift_seq pre.serverAfter.incarnation.send.una seg.ack =
        ok pre.srvNext64 ∧
      TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut pre.serverAfter seg
        pre.srvNext64 opening ∧
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening seg.window)
        pre.srvNext64 seg.stamps = ok advanced ∧
      arrive.Conn.take_window bRef bMut eRef eMut advanced advanced.incarnation.recv.next
        opening.incarnation.send.una pre.srvNext64
        (core.convert.num.FromU64U16.from seg.window) = ok advanced ∧
      arrive.Conn.after_ack bRef bMut eRef eMut advanced = ok (.Go, advanced) ∧
      conn.Conn.unsent bRef bMut eRef eMut (tsAfter advanced seg.stamps) = ok unsent ∧
      finalRow = owedAfter (tsAfter advanced seg.stamps) unsent ∧
      finalRow.incarnation.state = .Established ∧
      finalRow.incarnation.send.una = pre.srvNext64 ∧
      finalRow.incarnation.send.max = pre.srvNext64 ∧
      finalRow.incarnation.recv.next = pre.cliNext64 ∧
      finalRow.reports.pending = false ∧ LoopbackFinalAckServerQuiet finalRow := by
  obtain ⟨opening, advanced, finalRow, unsent, lifted, openRun, advance, window, after, unsentRun,
      finalEq, state, una, max, recv, noReport, quiet, _, _, _⟩ :=
    bare_ip_loopback_tcp_server_final_ack_tail_timer_frame pre fields storage seg seqEq ackEq noStamps
  exact ⟨opening, advanced, finalRow, unsent, lifted, openRun, advance, window, after, unsentRun,
    finalEq, state, una, max, recv, noReport, quiet⟩

theorem bare_ip_loopback_tcp_server_final_ack_tail_quiet
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (seg : arrive.Seg)
    (seqEq : seg.seq = p2.synAckTx.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat p2.synAckTx.srvNext64.val)
    (noStamps : seg.stamps = none) :
    ∃ (opening advanced finalRow : LoopbackTcpRow) (unsent : U64),
      seq.lift_seq p2.synAckTx.serverAfter.incarnation.send.una seg.ack =
        ok p2.synAckTx.srvNext64 ∧
      TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut p2.synAckTx.serverAfter seg
        p2.synAckTx.srvNext64 opening ∧
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening seg.window)
        p2.synAckTx.srvNext64 seg.stamps = ok advanced ∧
      arrive.Conn.take_window bRef bMut eRef eMut advanced advanced.incarnation.recv.next
        opening.incarnation.send.una p2.synAckTx.srvNext64
        (core.convert.num.FromU64U16.from seg.window) = ok advanced ∧
      arrive.Conn.after_ack bRef bMut eRef eMut advanced = ok (.Go, advanced) ∧
      conn.Conn.unsent bRef bMut eRef eMut (tsAfter advanced seg.stamps) = ok unsent ∧
      finalRow = owedAfter (tsAfter advanced seg.stamps) unsent ∧
      finalRow.incarnation.state = .Established ∧
      finalRow.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      finalRow.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      finalRow.incarnation.recv.next = p2.cliNext64 ∧
      finalRow.reports.pending = false ∧ LoopbackFinalAckServerQuiet finalRow :=
  bare_ip_loopback_tcp_server_final_ack_tail_quiet_from_fields p2.finalAckPredecessor
    fields storage seg seqEq ackEq noStamps


/-- Construct the native prediction tail on the reached server following
checksum acceptance of the final ACK. The result is the row written by the
prediction branch, including its native readiness update. -/
theorem bare_ip_loopback_tcp_server_final_ack_tail
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (seg : arrive.Seg)
    (seqEq : seg.seq = p2.synAckTx.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat p2.synAckTx.srvNext64.val)
    (noStamps : seg.stamps = none) :
    ∃ (opening advanced finalRow : LoopbackTcpRow) (unsent : U64),
      seq.lift_seq p2.synAckTx.serverAfter.incarnation.send.una seg.ack =
        ok p2.synAckTx.srvNext64 ∧
      TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut p2.synAckTx.serverAfter seg
        p2.synAckTx.srvNext64 opening ∧
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening seg.window)
        p2.synAckTx.srvNext64 seg.stamps = ok advanced ∧
      arrive.Conn.take_window bRef bMut eRef eMut advanced advanced.incarnation.recv.next
        opening.incarnation.send.una p2.synAckTx.srvNext64
        (core.convert.num.FromU64U16.from seg.window) = ok advanced ∧
      arrive.Conn.after_ack bRef bMut eRef eMut advanced = ok (.Go, advanced) ∧
      conn.Conn.unsent bRef bMut eRef eMut (tsAfter advanced seg.stamps) = ok unsent ∧
      finalRow = owedAfter (tsAfter advanced seg.stamps) unsent ∧
      finalRow.incarnation.state = .Established ∧
      finalRow.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      finalRow.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      finalRow.incarnation.recv.next = p2.cliNext64 ∧
      finalRow.reports.pending = false := by
  obtain ⟨opening, advanced, finalRow, unsent, lifted, nativeOpening, advance, takeWindow, afterAck,
    unsentRun, finalEq, state, una, max, recv, reports, _⟩ :=
    bare_ip_loopback_tcp_server_final_ack_tail_quiet p2 fields storage seg seqEq ackEq noStamps
  exact ⟨opening, advanced, finalRow, unsent, lifted, nativeOpening, advance, takeWindow, afterAck,
    unsentRun, finalEq, state, una, max, recv, reports⟩

#print axioms bare_ip_loopback_tcp_server_final_ack_tail_quiet
#print axioms bare_ip_loopback_tcp_server_final_ack_tail

end StackGlue.Poll
