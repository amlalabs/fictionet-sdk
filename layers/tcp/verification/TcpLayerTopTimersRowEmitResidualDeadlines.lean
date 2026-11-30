import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopDataGeneralGoReadsReopens
import TcpLayerTopDataSend
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopTimersEmitRow
import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynRecvRstObs
import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersTickShared
import TcpLayerTopTimersRowEmitActive
import TcpLayerTopRowPeerFinSynAcked
import TcpProtoSpec.Progress

/-! # TcpLayerTopTimersRowEmitResidual: TIME-WAIT anchor, keep-alive and user-timeout deadlines, SND state and owed replies after a sent entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PostSlot

/-- `twAnchor` is unchanged by appending a `.sent` event once already in `TIME-WAIT`. -/
theorem twAnchor_snoc_sent_in_tw (a : Agreed) (p : List Event) (tx : Tx)
    (htw : timeWait a p = true) :
    twAnchor a (p ++ [.sent tx]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> simp [htw]

/-- `keepAliveDeadline` strictly below `seq.FAR` implies full eligibility and strict progress. -/
theorem keepAliveDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : keepAliveDeadline row' < seq.FAR.val)
    (hka_pos : row'.keep_alive_ms ≠ seq.FAR → 1 ≤ row'.keep_alive_ms.val) :
    row'.keep_alive_ms ≠ seq.FAR ∧
    row'.keep_alive_owed = conn.KeepAlive.No ∧
    (row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2) ∧
    row'.send.max = row'.send.una ∧
    row'.keep_alive_from.val < keepAliveDeadline row' := by
  unfold keepAliveDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hcond hpr
  · exact absurd hlt (Nat.lt_irrefl _)
  · have hka_ne : row'.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
    have helig : row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2 := by
      cases hs : row'.state <;> simp [hs] at hcond ⊢
    have hmu : row'.send.max = row'.send.una :=
      Classical.not_not.mp (fun h => hcond (Or.inr (Or.inr (Or.inl h))))
    have howed : row'.keep_alive_owed = conn.KeepAlive.No := by
      cases ho : row'.keep_alive_owed <;> simp [ho] at hcond ⊢
    have h1 := hka_pos hka_ne
    exact ⟨hka_ne, howed, helig, hmu, by omega⟩
  · have hka_ne : row'.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
    have helig : row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2 := by
      cases hs : row'.state <;> simp [hs] at hcond ⊢
    have hmu : row'.send.max = row'.send.una :=
      Classical.not_not.mp (fun h => hcond (Or.inr (Or.inr (Or.inl h))))
    have howed : row'.keep_alive_owed = conn.KeepAlive.No := by
      cases ho : row'.keep_alive_owed <;> simp [ho] at hcond ⊢
    have h1 := hka_pos hka_ne
    exact ⟨hka_ne, howed, helig, hmu, by omega⟩

/-- `userTimeoutDeadline` strictly below `seq.FAR` implies full activity and strict progress. -/
theorem userTimeoutDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : userTimeoutDeadline row' < seq.FAR.val)
    (hft' : HasFourTuple row'.state)
    (hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val) :
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
       row'.send.una ≠ row'.send.iss) ∧
    (row'.send.una.val < row'.send.max.val ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val)) ∧
    min row'.outstanding_since.val row'.last_heard.val < userTimeoutDeadline row' := by
  unfold userTimeoutDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hc1 hc2 hc3 hc4
  · exact absurd hlt (Nat.lt_irrefl _)
  · exact absurd hlt (Nat.lt_irrefl _)
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inl hc3, by omega⟩
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inr hc4, by omega⟩
  · exact absurd hlt (Nat.lt_irrefl _)

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none ∧ (sndState a p).synAcked = false := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton init e ih =>
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hinit : ourSyns init = [] := by
      cases e with
      | sent t =>
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; exact h
      | _ =>
        simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          Event.tx?, List.append_nil] at h
        exact h
    obtain ⟨hi, hsa⟩ := ih hinit
    change (sndStep a (sndState a init) (init, e)).iss = none ∧
      (sndStep a (sndState a init) (init, e)).synAcked = false
    cases e with
    | sent t =>
      have hnsyn : t.seg.isSyn = false := by
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; rfl
      unfold sndStep
      dsimp only
      split
      · exact ⟨hi, hsa⟩
      · simp [hi, hnsyn, hsa]
    | received r =>
      unfold sndStep
      dsimp only
      simp [hi, hsa]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      exact ⟨hi, hsa⟩

/-- `owedStep` on `.sent` never creates an owed reply from an empty list. -/
theorem owedReplies_ne_nil_of_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hne : owedReplies a (p ++ [.sent tx]) ≠ []) :
    owedReplies a p ≠ [] := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent] at hne
  intro h0
  rw [h0] at hne
  unfold TcpProtoSpec.owedStep at hne
  dsimp only at hne
  split at hne <;> simp [removeAnsweredRst] at hne

end PostSlot

end TcpLayerTopTimersRowEmitResidual
