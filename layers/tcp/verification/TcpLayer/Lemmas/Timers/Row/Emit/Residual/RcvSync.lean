import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopTimersRowEmitResidual: rcv_sync and no owed RST after the emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep deviceMtu slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (RecordsInv deviceMtu RowRecords deviceMtu RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw rowPathCong_after_emit
  rowSackCong_after_emit recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section TouchedFields

/-- **100% unconditional `rcv_sync` discharge** across `Layer.emit` (using `emitSendLocal_receiveState_snoc`,
`sentAcks_snoc_sent`, and `SentPost.ack_set` / `SentPost.ack_clear`), given the reachability bound
`hearly_fin : row.recv.fin = false → row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val`. -/
theorem rcv_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {b : output.Built} {now end1 : U64}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' b now end1)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row b.plan.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (_hack_iff : tx.seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hedge_lt : row'.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hearly_fin : row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val) :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rcv_sync := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  have hpr : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  rw [hpr]
  intro hft' hnss'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  have hnss : row.state ≠ .SynSent := by
    intro hss
    apply hnss'
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e.trans hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
  obtain ⟨rs, hrs, hnxt, hfd, hfin, hpf, hsa1, hsa2, hq⟩ := hrm0.rcv_sync hft hnss
  have hedge_le : row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val := by
    by_cases ha : (b.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]
  have hrs' : receiveState inc.agreed (inc.proto ++ [.sent tx]) = some rs := by
    rw [emitSendLocal_receiveState_snoc inc.agreed inc.proto row b.plan.seq tx hloc]; exact hrs
  have hpf' : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
    unfold peerFinSeq
    rw [emitSendLocal_receiveState_snoc inc.agreed inc.proto row b.plan.seq tx hloc]
  have hkf : keptPeerFin row' = keptPeerFin row := by
    unfold keptPeerFin
    dsimp only [conn.Conn.recv, conn.Conn.recv_cold] at hearly_fin ⊢
    simp only [hcore.recv_fin_eq, hcore.recv_next_eq, hcore.recv_cold_eq]
    by_cases hrf : row.incarnation.recv.fin = false
    swap
    · simp [hrf]
    rcases hearly_fin hrf with hfar | hlt
    · have hlim_lt : seq.LIMIT.val - 1 < seq.FAR.val := by
        rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
      have h1 : ¬ row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by
        rw [hfar]; omega
      have h2 : ¬ row.incarnation.recv_cold.early_fin.val < row.incarnation.recv.edge.val := by
        rw [hfar]; omega
      simp [h1, h2]
    · have hlt' : row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by omega
      simp [hlt, hlt']
  dsimp only [conn.Conn.recv] at hsa1 hsa2
  refine ⟨rs, hrs', by dsimp only [conn.Conn.recv]; rw [hcore.recv_next_eq]; exact hnxt,
    by dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hfd,
    fun hrf => by
      dsimp only [conn.Conn.recv] at hrf; rw [hcore.recv_fin_eq] at hrf
      rw [hkf]; exact hfin hrf,
    by rw [hpf']; dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hpf,
    ?_, ?_,
    fun y hy => by rw [hcore.early_eq]; exact hq y hy⟩
  · -- `sentAcks` monotonicity (clause 1)
    dsimp only [conn.Conn.recv]
    rw [hcore.recv_next_eq, TcpLayerTopTimersSendRfc.sentAcks_snoc_sent]
    intro w hw y hle hin
    by_cases hack : tx.seg.header.flags.ack = true
    · rw [hack, hno_rst] at hw
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_append, List.mem_filterMap,
        List.mem_singleton] at hw
      rcases hw with ⟨sa, hsa, hrem⟩ | rfl
      · rw [hack_val hack] at hrem
        obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrem
        rw [hw1] at hin
        rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
        unfold Before.inRange32 at hin ⊢
        simp only [decide_eq_true_eq] at hin ⊢
        omega
      · rw [hack_val hack] at hin
        have hw_le := hwin_le hack
        rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
        unfold Before.inRange32 at hin ⊢
        simp only [decide_eq_true_eq] at hin ⊢
        omega
    · have haf : tx.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
      rw [haf] at hw
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hw
      have h0 := hsa1 w hw y hle hin
      rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at h0 ⊢
      unfold Before.inRange32 at h0 ⊢
      simp only [decide_eq_true_eq] at h0 ⊢
      omega
  · -- `remainingWindow` bound (clause 2)
    dsimp only [conn.Conn.recv]
    rw [hcore.recv_next_eq, TcpLayerTopTimersSendRfc.sentAcks_snoc_sent]
    intro sa hsa w hrem
    by_cases hack : tx.seg.header.flags.ack = true
    · rw [hack, hno_rst] at hsa
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_append, List.mem_filterMap,
        List.mem_singleton] at hsa
      rcases hsa with ⟨sa0, hsa0, hrem0⟩ | rfl
      · rw [hack_val hack] at hrem0
        obtain ⟨hw1, hw2⟩ := hsa2 sa0 hsa0 sa hrem0
        unfold remainingWindow at hrem
        rw [hw1] at hrem
        have hle_self : le32 (UInt32.ofNat row.incarnation.recv.next.val)
            (UInt32.ofNat row.incarnation.recv.next.val) = true := by
          rw [← TcpProtoSpec.SerialEquivalence.le32_eq]; unfold Before.le32; simp
        simp only [hle_self, ↓reduceIte, UInt32.sub_self, UInt32.toNat_zero, Nat.sub_zero] at hrem
        split at hrem
        · obtain rfl := Option.some.inj hrem
          exact ⟨rfl, by omega⟩
        · cases hrem
      · rw [hack_val hack] at hrem
        unfold remainingWindow at hrem
        have hle_self : le32 (UInt32.ofNat row.incarnation.recv.next.val)
            (UInt32.ofNat row.incarnation.recv.next.val) = true := by
          rw [← TcpProtoSpec.SerialEquivalence.le32_eq]; unfold Before.le32; simp
        simp only [hle_self, ↓reduceIte, UInt32.sub_self, UInt32.toNat_zero, Nat.sub_zero] at hrem
        have hwl := hwin_le hack
        cases hsyn_w : tx.seg.isSyn <;> simp only [hsyn_w, ↓reduceIte, Bool.false_eq_true] at hrem hwl
        all_goals
          split at hrem
          · obtain rfl := Option.some.inj hrem
            exact ⟨rfl, hwl⟩
          · cases hrem
    · have haf : tx.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
      rw [haf] at hsa
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsa
      obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrem
      exact ⟨hw1, by omega⟩

theorem no_owed_rst_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hno_rst : tx.seg.header.flags.rst = false)
    (h0 : ∀ o, Reply.rst o ∉ owedReplies a p) :
    ∀ o, Reply.rst o ∉ owedReplies a (p ++ [.sent tx]) := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent]
  intro o ho
  unfold TcpProtoSpec.owedStep at ho
  dsimp only at ho
  rw [hno_rst] at ho
  simp only [Bool.false_eq_true, ↓reduceIte] at ho
  cases hq : owedReplies a p with
  | nil => rw [hq] at ho; cases ho
  | cons r rest =>
    rw [hq] at ho
    dsimp only at ho
    split at ho
    · exact h0 o (by rw [hq]; exact (List.mem_filter.mp ho).1)
    · exact h0 o (by rw [hq]; exact List.mem_cons_of_mem r (List.mem_filter.mp ho).1)

end TouchedFields

#print axioms rcv_sync_after_emit

end TcpLayerTopTimersRowEmitResidual
