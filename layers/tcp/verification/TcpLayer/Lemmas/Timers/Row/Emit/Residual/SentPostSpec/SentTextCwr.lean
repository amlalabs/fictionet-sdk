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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (SentTup tupToConn sentTupChanged)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  reopenKept_of_emit rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec

/-- Standalone preservation lemma for `output.Conn.sent_cold`. -/
theorem sent_cold_preserves {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    SentColdPres now x y := by
  have hsc_tail : ∀ (a z : conn.Conn B E),
      ColdMaskSound a →
      a.incarnation.send_cold.ts_offset = x.incarnation.send_cold.ts_offset →
      (a.incarnation.send_cold.path_mss, a.incarnation.send_cold.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) →
      { a with incarnation.send_cold := x.incarnation.send_cold } = x →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM a pl prev_max end1 now = ok z →
      SentColdPres now x z := by
    intro a z hcmsa htso hpm hax hz
    unfold TcpLayerTopTimersEmitSent.sentColdTail at hz
    obtain ⟨r1, hr1, hz⟩ := bind_ok_inv hz
    have hr1_f : ColdMaskSound r1 ∧
        r1.incarnation.state = a.incarnation.state ∧ r1.reopen = a.reopen ∧
        r1.incarnation.send = a.incarnation.send ∧ r1.incarnation.recv = a.incarnation.recv ∧
        r1.incarnation.agreed = a.incarnation.agreed ∧ r1.incarnation.congestion = a.incarnation.congestion ∧
        r1.incarnation.cc = a.incarnation.cc ∧ r1.incarnation.rtt = a.incarnation.rtt ∧
        r1.incarnation.ecn = a.incarnation.ecn ∧ r1.incarnation.timers = a.incarnation.timers ∧
        r1.incarnation.retrans.r2_syn_ms = a.incarnation.retrans.r2_syn_ms ∧
        r1.incarnation.retrans.una_since = a.incarnation.retrans.una_since ∧
        r1.incarnation.idle = a.incarnation.idle ∧ r1.incarnation.ack_owed = a.incarnation.ack_owed ∧
        r1.incarnation.last_ack_sent = a.incarnation.last_ack_sent ∧
        r1.incarnation.keep_alive_owed = a.incarnation.keep_alive_owed ∧
        r1.incarnation.probes_unanswered = a.incarnation.probes_unanswered ∧
        r1.incarnation.keep_alive_from = a.incarnation.keep_alive_from ∧
        r1.incarnation.outstanding_since = a.incarnation.outstanding_since ∧
        r1.incarnation.keep_alive_at = a.incarnation.keep_alive_at ∧
        r1.incarnation.user_timeout_at = a.incarnation.user_timeout_at ∧
        r1.incarnation.send_cold = a.incarnation.send_cold ∧
        r1.settings = a.settings ∧ r1.owes = a.owes ∧ r1.reset = a.reset ∧
        r1.send_buffer = a.send_buffer ∧ r1.recv_buffer = a.recv_buffer ∧
        ((a.incarnation.retrans.probe_since = seq.FAR ∨ a.incarnation.retrans.probe_since.val ≤ now.val) →
          (r1.incarnation.retrans.probe_since = seq.FAR ∨ r1.incarnation.retrans.probe_since.val ≤ now.val)) ∧
        (r1.incarnation.probe_answered = conn.Answered.Yes → a.incarnation.probe_answered = conn.Answered.Yes) ∧
        r1.incarnation.retrans.first_handoff = a.incarnation.retrans.first_handoff := by
      split at hr1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hr1
        obtain rfl := ok_inj hr1
        split
        · exact ⟨hcmsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
        · by_cases htxt_z : 0 < pl.text.val
          · rw [ite_eq_left htxt_z]
            refine ⟨⟨fun h => hcmsa.1 h, fun h => hcmsa.2 h⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, (fun h => by cases h), rfl⟩
            intro hp; dsimp only; split; exact Or.inr (le_refl _); exact hp
          · rw [ite_eq_right htxt_z]
            refine ⟨⟨fun h => hcmsa.1 h, fun h => hcmsa.2 h⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, id, rfl⟩
            intro hp; dsimp only; split; exact Or.inr (le_refl _); exact hp
      · obtain rfl := ok_inj hr1
        exact ⟨hcmsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    obtain ⟨hcms1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
      e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, eHandoff⟩ := hr1_f
    obtain ⟨⟨ea, _⟩, hea, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair, lift, bind_ok] at hz
    have hea_eq : ea = r1.incarnation.agreed.ecn := by
      cases h : r1.incarnation.agreed.ecn <;> rw [h] at hea <;> exact (Prod.mk.inj (ok_inj hea)).1.symm
    obtain ⟨r2, hr2, hz⟩ := bind_ok_inv hz
    have hr2_f : ColdMaskSound r2 ∧
        r2.incarnation.state = r1.incarnation.state ∧ r2.reopen = r1.reopen ∧
        r2.incarnation.send = r1.incarnation.send ∧ r2.incarnation.recv = r1.incarnation.recv ∧
        r2.incarnation.agreed = r1.incarnation.agreed ∧ r2.incarnation.congestion = r1.incarnation.congestion ∧
        r2.incarnation.cc = r1.incarnation.cc ∧ r2.incarnation.rtt = r1.incarnation.rtt ∧
        r2.incarnation.ecn.ece_owed = r1.incarnation.ecn.ece_owed ∧
        r2.incarnation.ecn.reduced_until = r1.incarnation.ecn.reduced_until ∧
        r2.incarnation.ecn.timer_hold = r1.incarnation.ecn.timer_hold ∧
        r2.incarnation.timers = r1.incarnation.timers ∧ r2.incarnation.retrans = r1.incarnation.retrans ∧
        r2.incarnation.idle = r1.incarnation.idle ∧ r2.incarnation.ack_owed = r1.incarnation.ack_owed ∧
        r2.incarnation.last_ack_sent = r1.incarnation.last_ack_sent ∧
        r2.incarnation.keep_alive_owed = r1.incarnation.keep_alive_owed ∧
        r2.incarnation.probes_unanswered = r1.incarnation.probes_unanswered ∧
        r2.incarnation.keep_alive_from = r1.incarnation.keep_alive_from ∧
        r2.incarnation.outstanding_since = r1.incarnation.outstanding_since ∧
        r2.incarnation.keep_alive_at = r1.incarnation.keep_alive_at ∧
        r2.incarnation.user_timeout_at = r1.incarnation.user_timeout_at ∧
        r2.incarnation.probe_answered = r1.incarnation.probe_answered ∧
        r2.incarnation.send_cold = r1.incarnation.send_cold ∧
        r2.settings = r1.settings ∧ r2.owes = r1.owes ∧ r2.reset = r1.reset ∧
        r2.send_buffer = r1.send_buffer ∧ r2.recv_buffer = r1.recv_buffer := by
      have hag_id : ({ r1.incarnation.agreed with ecn := ea } : conn.Agreed) = r1.incarnation.agreed := by
        cases h : r1.incarnation.agreed; rw [h] at hea_eq; simp only at hea_eq; subst hea_eq; rfl
      split at hr2
      · obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        obtain rfl := ok_inj (hmask.symm.trans hr2)
        exact ⟨(TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hr2).2,
          rfl, rfl, rfl, rfl, hag_id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hr2
        have hr1_eq : { r1 with incarnation := { r1.incarnation with agreed := { r1.incarnation.agreed with ecn := ea } } } = r1 := by
          rw [hag_id]
        exact ⟨by rw [hr1_eq]; exact hcms1, rfl, rfl, rfl, rfl, hag_id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcms2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
      f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩ := hr2_f
    obtain ⟨⟨rc, _⟩, hrc, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair, lift, bind_ok] at hz
    have hrc_eq : rc = r2.incarnation.congestion.recovery := by
      cases h : r2.incarnation.congestion.recovery <;> rw [h] at hrc <;> exact (Prod.mk.inj (ok_inj hrc)).1.symm
    obtain ⟨sc0, hsc0, hz⟩ := bind_ok_inv hz
    have hsc0_f : sc0.ts_offset = r2.incarnation.send_cold.ts_offset ∧
        (sc0.path_mss, sc0.first_syn_ack) = (r2.incarnation.send_cold.path_mss, r2.incarnation.send_cold.first_syn_ack) ∧
        sc0.urgent_active = r2.incarnation.send_cold.urgent_active ∧
        sc0.prev_loss_end = r2.incarnation.send_cold.prev_loss_end := by
      obtain ⟨t0, ht0, htf, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
        r2.incarnation.send_cold r2.incarnation.send.una r2.incarnation.send.iss pl.seq prev_max end1
        r2.incarnation.send.window (pl.flags &&& arrive.SYN) _
      obtain rfl := ok_inj (ht0.symm.trans hsc0)
      exact ⟨by rw [htf], by rw [htf], by rw [htf], by rw [htf]⟩
    obtain ⟨_, _, hz⟩ := bind_ok_inv hz
    obtain ⟨sc1, hsc1, hz⟩ := bind_ok_inv hz
    have hsc1_f : sc1.ts_offset = sc0.ts_offset ∧ (sc1.path_mss, sc1.first_syn_ack) = (sc0.path_mss, sc0.first_syn_ack) ∧
        sc1.urgent_active = sc0.urgent_active ∧ sc1.prev_loss_end = sc0.prev_loss_end := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, hz⟩ := bind_ok_inv hz
    obtain ⟨i4, hi4, hz⟩ := bind_ok_inv hz
    have hi4_nz : (i4 != 0#u64) = true → (sc1.prev_loss_end != 0#u64) = true := by
      split at hi4
      · rename_i hc; simp only [Bool.and_eq_true] at hc; intro _; exact hc.1.1.1
      · obtain rfl := ok_inj hi4; exact id
    obtain ⟨⟨st2, _⟩, hst2, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair] at hz
    have hst2_eq : st2 = r2.incarnation.agreed.stamps := by
      cases h : r2.incarnation.agreed.stamps <;> rw [h] at hst2 <;> exact (Prod.mk.inj (ok_inj hst2)).1.symm
    have hcg_id : ({ r2.incarnation.congestion with recovery := rc } : congestion.Congestion) = r2.incarnation.congestion := by
      cases h : r2.incarnation.congestion; rw [h] at hrc_eq; simp only at hrc_eq; subst hrc_eq; rfl
    have hag2_id : ({ r2.incarnation.agreed with stamps := st2 } : conn.Agreed) = r2.incarnation.agreed := by
      cases h : r2.incarnation.agreed; rw [h] at hst2_eq; simp only at hst2_eq; subst hst2_eq; rfl
    have hdone : ∀ (sc_fin : conn.SendCold),
        z = { r2 with
          incarnation := { r2.incarnation with
            agreed := { r2.incarnation.agreed with stamps := st2 },
            congestion := { r2.incarnation.congestion with recovery := rc },
            send_cold := sc_fin } } →
        sc_fin.ts_offset = sc1.ts_offset → (sc_fin.path_mss, sc_fin.first_syn_ack) = (sc1.path_mss, sc1.first_syn_ack) →
        sc_fin.urgent_active = sc1.urgent_active →
        ((sc_fin.prev_loss_end != 0#u64) = true → (sc1.prev_loss_end != 0#u64) = true) →
        SentColdPres now x z := by
      intro sc_fin hzeq htso' hpm' hua' hple'
      subst hzeq
      have hua_r2 : sc_fin.urgent_active = r2.incarnation.send_cold.urgent_active :=
        hua'.trans (hsc1_f.2.2.1.trans hsc0_f.2.2.1)
      have hple_r2 : (sc_fin.prev_loss_end != 0#u64) = true →
          (r2.incarnation.send_cold.prev_loss_end != 0#u64) = true := by
        intro h; have h1 := hple' h; rwa [hsc1_f.2.2.2, hsc0_f.2.2.2] at h1
      have ha_eqs : PreparedSendRowKept x a := by
        rw [← hax]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨by
        constructor
        · intro hct; apply hcms2.1
          by_cases hplz : (sc_fin.prev_loss_end != 0#u64) = true
          · have hplr := hple_r2 hplz
            unfold coldTx; dsimp only [conn.Conn.send_cold]; rw [hplr]; simp
          · have hplzf : (sc_fin.prev_loss_end != 0#u64) = false := Bool.eq_false_iff.mpr hplz
            unfold coldTx at hct ⊢
            dsimp only [conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.agreed,
              conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send] at hct ⊢
            rw [hst2_eq, hrc_eq, hua_r2, hplzf] at hct
            cases hplr : (r2.incarnation.send_cold.prev_loss_end != 0#u64)
            · simpa only [Bool.false_or, Bool.or_false] using hct
            · simp only [Bool.true_or, Bool.or_true]
        · intro hcr; apply hcms2.2
          by_cases hplz : (sc_fin.prev_loss_end != 0#u64) = true
          · have hplr := hple_r2 hplz
            unfold coldRx; dsimp only [conn.Conn.send_cold]; rw [hplr]; simp
          · have hplzf : (sc_fin.prev_loss_end != 0#u64) = false := Bool.eq_false_iff.mpr hplz
            unfold coldRx at hcr ⊢
            dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
              conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
            rw [hrc_eq, hua_r2, hplzf] at hcr
            cases hplr : (r2.incarnation.send_cold.prev_loss_end != 0#u64)
            · simpa only [Bool.false_or, Bool.or_false] using hcr
            · simp only [Bool.true_or, Bool.or_true],
        f1.trans (e1.trans ha_eqs.state), f2.trans (e2.trans ha_eqs.reopen),
        f3.trans (e3.trans ha_eqs.send), f4.trans (e4.trans ha_eqs.recv),
        hag2_id.trans (f5.trans (e5.trans ha_eqs.agreed)),
        hcg_id.trans (f6.trans (e6.trans ha_eqs.congestion)),
        f7.trans (e7.trans ha_eqs.cc),
        f8.trans (e8.trans ha_eqs.rtt),
        f9.trans (by rw [e9, ha_eqs.ecn]),
        f10.trans (by rw [e9, ha_eqs.ecn]),
        f11.trans (by rw [e9, ha_eqs.ecn]),
        f12.trans (e10.trans ha_eqs.timers),
        (congrArg conn.RetransLimits.r2_syn_ms f13).trans (e11.trans (congrArg conn.RetransLimits.r2_syn_ms ha_eqs.retrans)),
        (congrArg conn.RetransLimits.una_since f13).trans (e12.trans (congrArg conn.RetransLimits.una_since ha_eqs.retrans)),
        f14.trans (e13.trans ha_eqs.idle),
        f15.trans (e14.trans ha_eqs.ack_owed),
        f16.trans (e15.trans ha_eqs.last_ack_sent),
        f17.trans (e16.trans ha_eqs.keep_alive_owed),
        f18.trans (e17.trans ha_eqs.probes_unanswered),
        f19.trans (e18.trans ha_eqs.keep_alive_from),
        f20.trans (e19.trans ha_eqs.outstanding_since),
        f21.trans (e20.trans ha_eqs.keep_alive_at),
        f22.trans (e21.trans ha_eqs.user_timeout_at),
        htso'.trans (hsc1_f.1.trans (hsc0_f.1.trans ((congrArg conn.SendCold.ts_offset f24).trans ((congrArg conn.SendCold.ts_offset e22).trans htso)))),
        hpm'.trans (hsc1_f.2.1.trans (hsc0_f.2.1.trans
          ((congrArg (fun q : conn.SendCold => (q.path_mss, q.first_syn_ack)) f24).trans
            ((congrArg (fun q : conn.SendCold => (q.path_mss, q.first_syn_ack)) e22).trans hpm)))),
        f25.trans (e23.trans ha_eqs.settings),
        f26.trans (e24.trans ha_eqs.owes),
        f27.trans (e25.trans ha_eqs.reset),
        f28.trans (e26.trans ha_eqs.send_buffer),
        f29.trans (e27.trans ha_eqs.recv_buffer),
        fun hp => by rw [f13]; exact e28 (by rw [ha_eqs.retrans]; exact hp),
        fun hp => by rw [← ha_eqs.probe_answered]; exact e29 (f23 ▸ hp),
        by rw [f13, eHandoff, ha_eqs.retrans]⟩
    split at hz
    · split at hz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
    · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
  have hsc_lim :
      let sc := TcpLayerTopTimersEmitSent.scLimited x pl prev_max
      sc.ts_offset = x.incarnation.send_cold.ts_offset ∧
      (sc.path_mss, sc.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) ∧
      sc.urgent_active = x.incarnation.send_cold.urgent_active ∧
      sc.prev_loss_end = x.incarnation.send_cold.prev_loss_end := ⟨rfl, rfl, rfl, rfl⟩
  have hcms_sc : ∀ (sc_in : conn.SendCold),
      sc_in.urgent_active = x.incarnation.send_cold.urgent_active →
      sc_in.prev_loss_end = x.incarnation.send_cold.prev_loss_end →
      ColdMaskSound { x with incarnation.send_cold := sc_in } := by
    intro sc_in hua hple
    refine ⟨fun hct => hcmsx.1 ?_, fun hcr => hcmsx.2 ?_⟩
    · simpa only [coldTx, hua, hple, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn,
        conn.Conn.agreed, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send] using hct
    · simpa only [coldRx, hua, hple, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
        conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] using hcr
  have hsc_restore : ∀ (sc_in : conn.SendCold),
      { { x with incarnation.send_cold := sc_in } with incarnation.send_cold := x.incarnation.send_cold } = x := by
    intro sc_in; rfl
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hy
  let sc := TcpLayerTopTimersEmitSent.scLimited x pl prev_max
  let counted := { sc with iw_sent := (TcpLayerTopTimersEmitSent.scIW x pl prev_max end1).iw_sent }
  split at hy
  · split at hy
    · obtain rfl := ok_inj hy
      exact ⟨hcms_sc counted hsc_lim.2.2.1 hsc_lim.2.2.2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsc_lim.1, hsc_lim.2.1, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    · exact hsc_tail { x with incarnation.send_cold := counted } y
        (hcms_sc counted hsc_lim.2.2.1 hsc_lim.2.2.2) hsc_lim.1 hsc_lim.2.1 (hsc_restore counted) hy
  · exact hsc_tail { x with incarnation.send_cold := sc } y
      (hcms_sc sc hsc_lim.2.2.1 hsc_lim.2.2.2) hsc_lim.1 hsc_lim.2.1 (hsc_restore sc) hy

theorem sent_cold_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
    (sound : ColdMaskSound row)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.ecn.cwr_owed = sentCwrAfter row plan prevMax := by
  obtain ⟨out, outRun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cwr, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM row plan prevMax endSeq now sound
  rw [run] at outRun
  obtain rfl := ok_inj outRun
  exact cwr

theorem sent_text_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now largest : U64)
    (sound : ColdMaskSound row)
    (run :
      let before := { row with incarnation.send_cold.largest_flight_segment := largest }
      (if (row.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) != 0#u8) = true
      then output.Conn.sent_cold bR bM eR eM before plan prevMax endSeq now
      else ok before) = ok sent) :
    sent.incarnation.ecn.cwr_owed = sentCwrAfter row plan prevMax := by
  let before := { row with incarnation.send_cold.largest_flight_segment := largest }
  change (if _ then output.Conn.sent_cold bR bM eR eM before plan prevMax endSeq now
    else ok before) = ok sent at run
  split at run
  · have soundBefore : ColdMaskSound before := sound
    have readback := sent_cold_cwr bR bM eR eM (row := before) (sent := sent)
      (plan := plan) (prevMax := prevMax) (endSeq := endSeq) (now := now) soundBefore run
    exact readback
  · rename_i noCold
    obtain rfl := ok_inj run
    unfold sentCwrAfter
    split
    · rename_i clear
      have tx : coldTx row = true := by simp [coldTx, conn.Conn.agreed, clear.2.1]
      exact (noCold (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (sound.1 tx)).1).elim
    · rfl

theorem sent_cold_ts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    TsSent pl now x y := by
  obtain ⟨y', hy', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hts1, hts0, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM x pl prev_max end1 now hcmsx
  obtain rfl := ok_inj (hy.symm.trans hy')
  exact ⟨hts1, hts0⟩

end SentPostSpec
end TcpLayerTopTimersRowEmitResidual
