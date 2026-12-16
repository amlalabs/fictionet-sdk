import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail
import TcpLayer.Effect.Arrive.UpdateWindowScaled

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec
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
      finalRow.incarnation.last_keep_alive = pre.serverAfter.incarnation.last_keep_alive := by
  obtain ⟨lifted, _⟩ := bare_ip_loopback_tcp_server_ack_opened_from_fields pre fields seg seqEq ackEq
  obtain ⟨opening, openCall, state, una, top, recv, wl1, wl2, sendWindow, _, _, openBuffer, _, cold,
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
  rw [← noStamps] at advance
  rw [← noTimestamp] at unsentRun
  refine ⟨opening, advanced, owedAfter (tsAfter advanced seg.stamps) unsent, unsent, lifted,
    nativeOpening, advance, takeWindow, afterAck, unsentRun, rfl, ?_, ?_, ?_, ?_, ?_, ?last⟩
  all_goals rw [noTimestamp]
  case last => exact noOutput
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
      finalEq, state, una, max, recv, noReport, quiet, _, _⟩ :=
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
