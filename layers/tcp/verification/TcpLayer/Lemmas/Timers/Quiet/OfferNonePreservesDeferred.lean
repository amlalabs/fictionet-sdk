import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Lemmas.PathRetry.PlanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

theorem plan_text_le_1460 {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hmss : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait → c.incarnation.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    pl.text.val ≤ 1460 := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (output.Planned.Segment pl) → o = some pl := by
    intro o h; rw [TcpEffect.segment_or_nothing_eq] at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); rfl
  have hecn_hold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_ecn_hold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    have htail : ∀ {out : output.Planned},
        TcpEffect.PlanEcnHoldTail iR iM eR eM c1 unsent out → out = .Segment pl → pl.text.val ≤ 1460 := by
      intro out ht heq
      match ht with
      | .bare_fin .. | .keep_alive .. =>
        cases heq; have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      | .ack (ack_ok := ho) .. =>
        cases heq; rw [plan_ack_text_zero iR iM eR eM c1 _ ho]; exact Nat.zero_le _
      | .no_ack .. =>
        by_cases hu : unsent > 0#u64 <;> simp [hu] at heq
    have hrun := (TcpEffect.plan_ecn_hold_effect iR iM eR eM c1 unsent (.Segment pl)).mp h
    generalize hout : (output.Planned.Segment pl) = out at hrun
    match hrun with
    | .data (mss := m) (avail := i) (smin := i1) (text := txt)
        (mss_ok := hm_ok) (avail_ok := hi) (min1_ok := hi1) (min2_ok := htxt) .. =>
      cases hout
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      have hi_le := sendable_unsent_le_mss iR iM eR eM c1 unsent m i hi
      have hi1_le := TcpEffect.min64_val hi1
      have htxt_le := TcpEffect.min64_val htxt
      dsimp only; omega
    | .zero_text (tail_run := ht) .. => exact htail ht hout.symm
    | .no_room (tail_run := ht) .. => exact htail ht hout.symm
  have htx_tail : ∀ (c1 : conn.Conn B E) (unsent m ts_room : U64) (epHolds : Bool) {out : output.Planned},
      m.val ≤ 1460 →
      TcpEffect.PlanNewTxTail iR iM eR eM c1 unsent m ts_room epHolds out →
      out = .Segment pl → pl.text.val ≤ 1460 := by
    intro c1 unsent m ts_room epHolds out hm htail heq
    match htail with
    | .persist_probe (fits_ok := hf0) (min_ok := hf) .. =>
      cases heq
      have h1 := fits_le_mss iR iM eR eM c1 unsent m _ hf0
      have h2 := TcpEffect.min64_val hf
      have h1u : (1#u64).val = 1 := rfl
      dsimp only; split <;> omega
    | .keep_alive .. =>
      cases heq; have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
    | .ack (ack_ok := ho) .. =>
      cases heq; rw [plan_ack_text_zero iR iM eR eM c1 _ ho]; exact Nat.zero_le _
    | .no_ack .. =>
      by_cases hu : unsent > 0#u64 <;> simp [hu] at heq
  have htx_text : ∀ (c1 : conn.Conn B E) (unsent : U64) (counted : Bool) (m ts_room txt : U64),
      TcpEffect.PlanNewTxText iR iM eR eM c1 unsent counted m ts_room txt → txt.val ≤ m.val := by
    intro c1 unsent counted m ts_room txt htxt
    match htxt with
    | .no_room .. | .sack_cwnd_full .. => exact Nat.zero_le _
    | .direct (sendable_ok := hi) (raw_ok := hraw) .. =>
      have h1 := sendable_pick_le_mss iR iM eR eM c1 counted unsent m _ hi
      have h2 := TcpEffect.min64_val hraw
      omega
    | .sack_capped (sendable_ok := hi) (raw_ok := hraw) (capped_ok := hcap) .. =>
      have h1 := sendable_pick_le_mss iR iM eR eM c1 counted unsent m _ hi
      have h2 := TcpEffect.min64_val hraw
      have h3 := TcpEffect.min64_val hcap
      omega
  have hnew_tx : ∀ (c1 : conn.Conn B E) (unsent : U64) (counted : Bool),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_tx iR iM eR eM c1 unsent counted = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent counted hm h
    have hrun := (TcpEffect.plan_new_tx_effect iR iM eR eM c1 unsent counted (.Segment pl)).mp h
    generalize hout : (output.Planned.Segment pl) = out at hrun
    match hrun with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [← hout] at hecn
      exact hecn_hold c1 unsent hm hecn
    | .send (mss := m) (text := txt) (mss_ok := hm_ok) (text_run := htxt) .. =>
      cases hout
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      have htxt_le := htx_text c1 unsent counted m _ txt htxt
      dsimp only; omega
    | .zero_text (mss := m) (mss_ok := hm_ok) (tail_run := htail) ..
    | .held_by_ep (mss := m) (mss_ok := hm_ok) (tail_run := htail) .. =>
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      exact htx_tail c1 unsent m _ _ (by omega) htail hout.symm
  have hnew_text : ∀ (c1 : conn.Conn B E) (unsent txt : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 → txt.val ≤ c1.incarnation.agreed.send_mss.val →
      output.Conn.plan_new_text iR iM eR eM c1 unsent txt = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent txt hm htm h
    have hrun := (TcpEffect.plan_new_text_effect iR iM eR eM c1 unsent txt (.Segment pl)).mp h
    generalize hout : (output.Planned.Segment pl) = out at hrun
    match hrun with
    | .segment .. => cases hout; dsimp only; omega
    | .persist (fits_ok := hf_ok) .. =>
      cases hout
      have hf_le := fits_le_mss iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss _ hf_ok
      have h1u : (1#u64).val = 1 := rfl
      dsimp only; split <;> omega
    | .keep_alive .. =>
      cases hout; have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
    | .ack (ack_ok := ho) .. =>
      cases hout; rw [plan_ack_text_zero iR iM eR eM _ _ ho]; exact Nat.zero_le _
    | .no_ack .. =>
      by_cases hu : unsent > 0#u64 <;> simp [hu] at hout
  have hlimited : ∀ (c1 : conn.Conn B E) (unsent : U64) (chosen : output.Plan),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_limited_transmit iR iM eR eM c1 unsent = ok (some chosen) →
      chosen.text.val ≤ 1460 := by
    intro c1 unsent chosen hm limited
    have hrun := (TcpEffect.plan_limited_transmit_effect iR iM eR eM c1 unsent (some chosen)).mp limited
    generalize hout : (some chosen : Option output.Plan) = out at hrun
    match hrun with
    | .skipped .. | .blocked .. => cases hout
    | .planned (mss_ok := mssResult) (umin_ok := uminResult) (text_ok := textResult) .. =>
      obtain rfl := Option.some.inj hout
      have mssBound := data_mss_cold_le iR iM eR eM c1 _ mssResult
      have uminBound := TcpEffect.min64_val uminResult
      have textBound := TcpEffect.min64_val textResult
      dsimp only; omega
  have hnew_cold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_cold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    have hrun := (TcpEffect.plan_new_cold_effect iR iM eR eM c1 unsent (.Segment pl)).mp h
    generalize hout : (output.Planned.Segment pl) = out at hrun
    match hrun with
    | .limited_transmit (lt_ok := hlt) =>
      cases hout
      exact hlimited c1 unsent pl hm hlt
    | .initial (initial_ok := hinit) .. =>
      rw [← hout] at hinit
      have hinit_run := (TcpEffect.plan_new_initial_effect iR iM eR eM c1 unsent (.Segment pl)).mp hinit
      match hinit_run with
      | .cold_tx (tx_ok := htx) .. => exact hnew_tx c1 unsent true hm htx
      | .hot_pos (counted_ok := hcnt) (text_ok := htxt) .. =>
        have htm := sendable_pick_le_mss iR iM eR eM c1 true unsent c1.incarnation.agreed.send_mss _ hcnt
        exact hnew_text c1 unsent _ hm htm htxt
      | .hot_zero (text_ok := htxt) .. =>
        exact hnew_text c1 unsent 0#u64 hm (Nat.zero_le _) htxt
    | .tx (tx_ok := htx) .. =>
      rw [← hout] at htx
      exact hnew_tx c1 unsent false hm htx
  have hnew : ∀ (c1 : conn.Conn B E), c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new iR iM eR eM c1 = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 hm h
    match (TcpEffect.plan_new_effect iR iM eR eM c1 (.Segment pl)).mp h with
    | .ack_only (ack_ok := ho) (seg_ok := hs) .. =>
      rw [plan_ack_text_zero iR iM eR eM _ pl (hseg _ hs ▸ ho)]; exact Nat.zero_le _
    | .cold (cold_ok := hcold) .. => exact hnew_cold c1 _ hm hcold
    | .warm_zero (text_ok := htxt) .. => exact hnew_text c1 0#u64 0#u64 hm (Nat.zero_le _) htxt
    | .warm_pos (sendable_ok := hsend) (text_ok := htxt) .. =>
      exact hnew_text c1 _ _ hm
        (sendable_unsent_le_mss iR iM eR eM c1 _ c1.incarnation.agreed.send_mss _ hsend) htxt
  have hopen : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait →
      output.Conn.plan_open iR iM eR eM c = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro hft hns hntw h
    have hm := hmss hft hns hntw
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp h with
    | syn _ ho h => rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg _ h ▸ ho)]; exact Nat.zero_le _
    | pathRetry _ _ _ retry _ =>
      obtain ⟨_, _, _, hmss, _⟩ := TcpLayerFlight.plan_path_retry_some_pure retry
      omega
    | pathRetryAck _ _ _ _ _ ho1 =>
      rw [plan_ack_text_zero iR iM eR eM _ _ ho1]; exact Nat.zero_le _
    | fresh _ _ _ h => exact hnew c hm h
    | owed _ _ h =>
      have howed_run := (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h
      generalize howed_out : (output.Planned.Segment pl) = out at howed_run
      match howed_run with
      | .none (new_ok := hnew_ok) .. =>
        rw [← howed_out] at hnew_ok
        exact hnew c hm hnew_ok
      | .held .. => cases howed_out
      | .held_ack (ack_some := ho1) .. =>
        cases howed_out
        rw [plan_ack_text_zero iR iM eR eM _ _ ho1]; exact Nat.zero_le _
      | .direct (resend_some := ho) .. =>
        cases howed_out
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
        | .lost (lost_ok := hl) .. =>
          have hrun := (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp hl
          generalize hout : (some pl : Option output.Plan) = out at hrun
          match hrun with
          | .no_hole .. | .blocked .. => cases hout
          | .planned (mss_ok := hm_ok) (min_mss_ok := hi6) (text_ok := htxt) (plan_ok := hp1) .. =>
            obtain rfl := Option.some.inj hout
            have hte := plan_again_text_eq iR iM eR eM _ _ _ pl hp1
            have hm_le := data_mss_le iR iM eR eM _ _ hm_ok
            have hi6_le := TcpEffect.min64_val hi6
            have htxt_le := TcpEffect.min64_val htxt
            rw [hte]; omega
        | .first (first_ok := hf) .. =>
          have hrun := (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp hf
          generalize hout : (some pl : Option output.Plan) = out at hrun
          match hrun with
          | .dropped .. => cases hout
          | .probe .. =>
            obtain rfl := Option.some.inj hout
            have h1 : (1#u64 : U64).val = 1 := rfl
            dsimp only; omega
          | .planned (mss_ok := hm_ok) (min1_ok := hi3) (min2_ok := hi4) (again_ok := hp1) .. =>
            obtain rfl := Option.some.inj hout
            have hte := plan_again_text_eq iR iM eR eM _ _ _ pl hp1
            have hm_le := data_mss_le iR iM eR eM _ _ hm_ok
            have hi3_le := TcpEffect.min64_val hi3
            have hi4_le := TcpEffect.min64_val hi4
            rw [hte]; omega
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp hp with
  | ack _ ho hp => rw [plan_ack_text_zero iR iM eR eM c pl (hseg _ hp ▸ ho)]; exact Nat.zero_le _
  | syn _ ho hp => rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg _ hp ▸ ho)]; exact Nat.zero_le _
  | synReceived _ hp =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hp with
    | syn _ ho hp => rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg _ hp ▸ ho)]; exact Nat.zero_le _
    | fin _ _ _ => have : (0#u64).val = 0 := rfl; dsimp only; omega
    | ack _ _ ho hp => rw [plan_ack_text_zero iR iM eR eM _ pl (hseg _ hp ▸ ho)]; exact Nat.zero_le _
  | opened state hp =>
    exact hopen (by rcases state with e | e | e | e | e | e <;> rw [e] <;> trivial)
      (by rcases state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h)
      (by rcases state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h) hp

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- If a row at `at_` has `COLD_DEFERRED` set before `Tcp.offer` returns `none` (with `owed_len = 0`
and `0 < cap`), then the resulting row at `at_` STILL has `COLD_DEFERRED` set. -/
theorem offer_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff, _, h⟩ := bind_ok_inv h
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_preserves_deferred mem hRows
        ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row row' howed hcap
        (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hrow' hdef h
    · simp only [hle, ↓reduceIte] at h
      exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h
  · simp only [hwfar, ↓reduceIte] at h
    exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h

end QuietHost
end TcpLayerTopTimersQuiet
