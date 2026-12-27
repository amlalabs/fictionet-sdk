import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Arrive.OfferedSyn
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
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.Resent
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total

/-! # TcpLayerTopRowsInvPlusPrepare: what output.Conn.sent keeps of the path and the congestion state -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! ## Section 5: `Layer.emit` & `Layer.unsent` on `Prepared.Row at_` over `TcpTopInvPlus` -/

section RowEmitAndUnsentPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem sent_cold_preserves_path_cmss_reopen {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r r' : conn.Conn B E) (pl : output.Plan) (pm ex now : U64)
    (hsound : ColdMaskSound r)
    (hrun : output.Conn.sent_cold bR bM eR eM r pl pm ex now = ok r') :
    r'.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss ∧
    r'.incarnation.congestion.mss = r.incarnation.congestion.mss ∧
    r'.reopen = r.reopen := by
  obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted bR bM eR eM hrun
  obtain ⟨r1, hr1, _, _, _, _, _, _, _, hcong, _, _, _, _, hreop, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM r pl pm ex now hcnt hsound
  obtain rfl := ok_inj (hrun.symm.trans hr1)
  refine ⟨?_, congrArg (·.mss) hcong, hreop⟩
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq bR bM eR eM r pl pm ex now hcnt] at hrun
  dsimp only at hrun
  have htail : ∀ (r0 out : conn.Conn B E),
      r0.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl pm ex now = ok out →
      out.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
    intro r0 out hpm ht
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_pm : s1.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact hpm
        · dsimp only; split <;> exact hpm
      · obtain rfl := ok_inj hs1; exact hpm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_pm : s2.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs2
      · obtain ⟨_, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        rw [hmask] at hs2; obtain rfl := ok_inj hs2; exact hs1_pm
      · obtain rfl := ok_inj hs2; exact hs1_pm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨sc0, hsc0, ht⟩ := bind_ok_inv ht
    have hsc0_pm : sc0.path_mss = s2.incarnation.send_cold.path_mss := by
      split at hsc0
      · obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0; obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0
        obtain rfl := ok_inj hsc0; rfl
      · obtain rfl := ok_inj hsc0; rfl
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨sc1, hsc1, ht⟩ := bind_ok_inv ht
    have hsc1_pm : sc1.path_mss = sc0.path_mss := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; rfl
      · obtain rfl := ok_inj hsc1; rfl
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · split at ht
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
    · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
  let sc_lim := TcpLayerTopTimersEmitSent.scLimited r pl pm counted
  let sc_cnt : conn.SendCold := { sc_lim with iw_sent := (TcpLayerTopTimersEmitSent.scIW r pl pm ex).iw_sent }
  split at hrun
  · split at hrun
    · obtain rfl := ok_inj hrun; rfl
    · exact htail { r with incarnation.send_cold := sc_cnt } r' rfl hrun
  · exact htail { r with incarnation.send_cold := sc_lim } r' rfl hrun

/-- **100% Unconditional** preservation of `send_cold.path_mss`, `congestion.mss`, and
reopen state (`reopen = c.reopen ∨ reopen.from_tw = false`) across `output.Conn.sent`
on any row satisfying `ColdMaskSound`. -/
theorem sent_preserves_path_and_cmss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (b : output.Built) (now : U64)
    (hcms : ColdMaskSound c)
    (hsent : output.Conn.sent bR bM eR eM c b now = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  have resent_p : ∀ (tracked : flight.Flight E) r_out, output.Conn.resent bR bM eR eM { c with incarnation.wait_v6 := 0#u128, flight := tracked } b.plan.seq b.plan.text c.incarnation.send.max = ok r_out →
      r_out.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      r_out.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (r_out.reopen = c.reopen ∨ r_out.reopen.from_tw = false) ∧ ColdMaskSound r_out := by
    intro tracked r_out hro
    match (TcpEffect.resent_effect bR bM eR eM { c with incarnation.wait_v6 := 0#u128, flight := tracked } b.plan.seq b.plan.text c.incarnation.send.max r_out).mp hro with
    | .not_resend .. => exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
    | .first .. => exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
    | .other .. => exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
  match (TcpEffect.sent_effect bR bM eR eM c b now c1).mp hsent with
  | .mk (f0 := f0) (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4)
      (self5 := self5) (self6 := self6) (self7 := self7) (endSeq := endSeq)
      (idle := _) (timerChanged1 := _) (timerChanged2 := _)
      _ hresend hidle hend hkarn _ hack hretrans hsynfin htail =>
    have hs1_p : self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self1.reopen = c.reopen ∨ self1.reopen.from_tw = false) ∧ ColdMaskSound self1 := by
      cases hresend with
      | no_resend _ => exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
      | resent_text _ _ hro => exact resent_p f0 _ hro
      | waits _ _ _ => exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
      | resent_empty _ _ _ hro => exact resent_p f0 _ hro
    have hs2_p : self2.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self2.reopen = c.reopen ∨ self2.reopen.from_tw = false) ∧ ColdMaskSound self2 := by
      cases hidle with
      | off _ => exact hs1_p
      | on _ hs2 =>
        rw [TcpEffect.idle_sent_eq] at hs2
        obtain rfl := ok_inj hs2
        exact ⟨hs1_p.1, hs1_p.2.1, hs1_p.2.2.1, ⟨fun h => hs1_p.2.2.2.1 h, fun h => hs1_p.2.2.2.2 h⟩⟩
    have hs3_p : self3.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self3.reopen = c.reopen ∨ self3.reopen.from_tw = false) ∧ ColdMaskSound self3 := by
      cases hend with
      | plain _ _ => exact hs2_p
      | syn_only _ _ _ _ _ => exact hs2_p
      | with_fin _ _ _ _ _ hs4p _ _ =>
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4p
        obtain rfl := ok_inj hs4p
        refine ⟨hs2_p.1, hs2_p.2.1, ?_, ?_⟩
        · dsimp only
          cases self2.incarnation.state
          all_goals dsimp only
          case SynReceived =>
            cases self2.reopen.from_tw
            all_goals exact Or.inr rfl
          all_goals exact hs2_p.2.2.1
        · constructor
          · intro hct; apply hs2_p.2.2.2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hs2_p.2.2.2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
    have hs4_p : self4.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self4.reopen = c.reopen ∨ self4.reopen.from_tw = false) ∧ ColdMaskSound self4 := by
      cases hkarn with
      | skip _ => exact hs3_p
      | karn _ hs4 =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
        obtain rfl := ok_inj hs4
        split <;> [exact hs3_p; (split <;> exact hs3_p)]
    have hs5_p : self5.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self5.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self5.reopen = c.reopen ∨ self5.reopen.from_tw = false) ∧ ColdMaskSound self5 := by
      cases hack with
      | no_ack _ => exact hs4_p
      | ack_syn _ _ hc0 =>
        cases (TcpEffect.offered_syn_effect bR bM eR eM _ _ _).mp hc0 with
        | offered => exact hs4_p
      | ack _ _ hc0 =>
        cases (TcpEffect.offered_effect bR bM eR eM _ _ _).mp hc0 with
        | offered => exact hs4_p
    have hs6_p : self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self6.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self6.reopen = c.reopen ∨ self6.reopen.from_tw = false) ∧
        (b.plan.text = 0#u64 → ColdMaskSound self6) := by
      match hretrans with
      | .skip _ => exact ⟨hs5_p.1, hs5_p.2.1, hs5_p.2.2.1, fun _ => hs5_p.2.2.2⟩
      | .empty _ _ _ => exact ⟨hs5_p.1, hs5_p.2.1, hs5_p.2.2.1, fun _ => TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask c self5 self5 b.plan endSeq now _ _ hs5_p.2.2.2⟩
      | .text_hot (has_text := htxt) .. =>
        exact ⟨hs5_p.1, hs5_p.2.1, hs5_p.2.2.1, fun h0 => by rw [h0] at htxt; exact absurd htxt (by decide)⟩
      | .text_cold (largest := largest) (has_text := htxt) (cold_ok := hsc0) .. =>
        obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM
          (TcpEffect.sentWithLargest self5 largest) _ b.plan
          c.incarnation.send.max endSeq now ⟨hs5_p.2.2.2.1, hs5_p.2.2.2.2⟩ hsc0
        exact ⟨p1.trans hs5_p.1, p2.trans hs5_p.2.1,
          hs5_p.2.2.1.imp (p3.trans ·) (by rw [p3]; exact ·),
          fun h0 => by rw [h0] at htxt; exact absurd htxt (by decide)⟩
    have hs7_p : self7.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        self7.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (self7.reopen = c.reopen ∨ self7.reopen.from_tw = false) := by
      cases hsynfin with
      | skip _ => exact ⟨hs6_p.1, hs6_p.2.1, hs6_p.2.2.1⟩
      | cold _ htxt0 _ hsc0 =>
        obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM self6 self7 b.plan
          c.incarnation.send.max endSeq now (hs6_p.2.2.2 htxt0) hsc0
        exact ⟨p1.trans hs6_p.1, p2.trans hs6_p.2.1,
          hs6_p.2.2.1.imp (p3.trans ·) (by rw [p3]; exact ·)⟩
    let preserves (final : conn.Conn B E) : Prop :=
      final.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        final.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        (final.reopen = c.reopen ∨ final.reopen.from_tw = false)
    match htail with
    | .mk (self8 := self8) (self9 := self9) (arm_idle_run := harm_idle) (settle_run := hsettle) .. =>
      have hs8_p : preserves self8 := by
        cases harm_idle with
        | off _ => exact hs7_p
        | on _ harm =>
          obtain ⟨_, _, _, _, harm', _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
          obtain rfl := ok_inj (harm.symm.trans harm')
          exact hs7_p
      have hs9_p : preserves self9 := by
        cases hsettle with
        | unchanged _ => exact hs8_p
        | settle _ _ => exact hs8_p
      dsimp only [TcpEffect.sentFinalRow]
      split <;> exact hs9_p

end RowEmitAndUnsentPlus

#print axioms sent_preserves_path_and_cmss

end TcpLayerTopRowsInvPlusPrepare
