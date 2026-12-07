import FictionetLayerTcp
import TcpLayer.Effect.Seq.Sub0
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.Sent

/-! # TcpLayerTopTimersRowUnsent: what sent keeps of the static send state -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4B_UnsentRel
open TcpLayerTopFrame
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private def SendStaticEq {B E : Type} (row x : conn.Conn B E) : Prop :=
  x.generation = row.generation ∧ x.incarnation.ends = row.incarnation.ends ∧
  x.bound = row.bound ∧ x.reports = row.reports ∧ x.reset = row.reset ∧
  x.now = row.now ∧
  x.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
  (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  (HasFourTuple x.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
  (x.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
  (x.incarnation.state = .Listen ↔ row.incarnation.state = .Listen)

private theorem sent_cold_static {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row x y : conn.Conn B E) (pl : output.Plan) (m0 e0 t0 : U64)
    (hx : SendStaticEq row x)
    (hsc : output.Conn.sent_cold iR iM eR eM x pl m0 e0 t0 = ok y) :
    SendStaticEq row y := by
  have htail : ∀ (x0 : conn.Conn B E), SendStaticEq row x0 →
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM x0 pl m0 e0 t0 = ok y →
      SendStaticEq row y := by
    intro x0 hx0 htl
    unfold TcpLayerTopTimersEmitSent.sentColdTail at htl
    simp only [lift, bind_ok] at htl
    obtain ⟨s1, hs1_tl, htl⟩ := bind_ok_inv htl
    have hs1_s : SendStaticEq row s1 := by
      split at hs1_tl
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1_tl
        obtain rfl := ok_inj hs1_tl
        repeat' split
        all_goals exact hx0
      · obtain rfl := ok_inj hs1_tl; exact hx0
    obtain ⟨⟨e, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨s2, hs2_tl, htl⟩ := bind_ok_inv htl
    have hs2_s : SendStaticEq row s2 := by
      split at hs2_tl
      · obtain ⟨mask, hmask, hdef⟩ :=
          TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
            { s1 with
              incarnation := { s1.incarnation with
                agreed := { s1.incarnation.agreed with ecn := e },
                ecn := { s1.incarnation.ecn with cwr_owed := false } } }
        rw [hmask] at hs2_tl
        obtain rfl := ok_inj hs2_tl
        exact ⟨hs1_s.1, hs1_s.2.1, hs1_s.2.2.1, hs1_s.2.2.2.1, hs1_s.2.2.2.2.1,
          hs1_s.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.1,
          hdef.trans hs1_s.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.2.2⟩
      · obtain rfl := ok_inj hs2_tl; exact hs1_s
    obtain ⟨⟨r, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨sc, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b2, _, htl⟩ := bind_ok_inv htl
    obtain ⟨sc1, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b3, _, htl⟩ := bind_ok_inv htl
    obtain ⟨i4, _, htl⟩ := bind_ok_inv htl
    obtain ⟨⟨s, b4⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    split at htl
    · split at htl
      · obtain rfl := ok_inj htl; exact hs2_s
      · obtain rfl := ok_inj htl; exact hs2_s
    · obtain rfl := ok_inj htl; exact hs2_s
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hsc
  dsimp only at hsc
  have hx' : ∀ sc', SendStaticEq row { x with incarnation := { x.incarnation with send_cold := sc' } } :=
    fun _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
  split at hsc
  · split at hsc
    · obtain rfl := ok_inj hsc; exact hx
    · exact htail _ (hx' _) hsc
  · exact htail _ (hx' _) hsc

theorem sent_static_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (b : output.Built) (now : U64)
    (hsent : output.Conn.sent iR iM eR eM row b now = ok after) :
    after.generation = row.generation ∧
    after.incarnation.ends = row.incarnation.ends ∧
    after.bound = row.bound ∧
    after.reports = row.reports ∧
    after.reset = row.reset ∧
    after.now = row.now ∧
    after.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
    (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (HasFourTuple after.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
    (after.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
    (after.incarnation.state = .Listen ↔ row.incarnation.state = .Listen) := by
  have h0_s : SendStaticEq row row :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  have h_resent_static : ∀ (c_in c_out : conn.Conn B E) (start text prev_max : U64),
      SendStaticEq row c_in →
      output.Conn.resent iR iM eR eM c_in start text prev_max = ok c_out →
      SendStaticEq row c_out := by
    intro c_in c_out start text prev_max hc_s hres_ok
    cases (TcpEffect.resent_effect iR iM eR eM c_in start text prev_max c_out).mp hres_ok with
    | not_resend => exact hc_s
    | first => exact hc_s
    | other => exact hc_s
  match (TcpEffect.sent_effect iR iM eR eM row b now after).mp hsent with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6) (self7 := self7) resend_run idle_run end_run karn_run ack_run retrans_run
      syn_fin_cold_run tail_run =>
    have h1_s : SendStaticEq row self1 := by
      cases resend_run with
      | no_resend => exact h0_s
      | resent_text _ _ hres => exact h_resent_static _ _ _ _ _ h0_s hres
      | waits => exact h0_s
      | resent_empty _ _ _ hres => exact h_resent_static _ _ _ _ _ h0_s hres
    have h2_s : SendStaticEq row self2 := by
      cases idle_run with
      | on _ hidle =>
        rw [TcpLayerTopTimersEmitSent.idle_sent_spec] at hidle
        obtain rfl := ok_inj hidle
        exact h1_s
      | off => exact h1_s
    have h3_s : SendStaticEq row self3 := by
      cases end_run with
      | plain => exact h2_s
      | syn_only => exact h2_s
      | with_fin _ _ _ hs3f _ _ =>
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs3f
        obtain rfl := ok_inj hs3f
        refine ⟨h2_s.1, h2_s.2.1, h2_s.2.2.1, h2_s.2.2.2.1, h2_s.2.2.2.2.1,
          h2_s.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
        · change HasFourTuple (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) ↔ HasFourTuple row.incarnation.state
          rw [← h2_s.2.2.2.2.2.2.2.2.1]
          cases self2.incarnation.state <;> simp [HasFourTuple]
        · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Closed ↔
                row.incarnation.state = conn.State.Closed
          rw [← h2_s.2.2.2.2.2.2.2.2.2.1]
          cases self2.incarnation.state <;> simp
        · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Listen ↔
                row.incarnation.state = conn.State.Listen
          rw [← h2_s.2.2.2.2.2.2.2.2.2.2]
          cases self2.incarnation.state <;> simp
    have h4_s : SendStaticEq row self4 := by
      cases karn_run with
      | karn _ _ hk =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hk
        repeat' split at hk
        all_goals (obtain rfl := ok_inj hk; exact h3_s)
      | skip => exact h3_s
    have h5_s : SendStaticEq row self5 := by
      cases ack_run with
      | no_ack => exact h4_s
      | ack_syn _ _ hc5 =>
        unfold arrive.Conn.offered_syn at hc5
        simp only [lift, bind_ok] at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
      | ack _ _ hc5 =>
        unfold arrive.Conn.offered at hc5
        simp only [lift, bind_ok] at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
    have arm_static : ∀ {self5' selfMid : conn.Conn B E} {endSeq' rto' : U64} {tm' : Bool},
        SendStaticEq row selfMid →
        SendStaticEq row (TcpEffect.sentArmRow row self5' selfMid b.plan endSeq' now rto' tm') := by
      intro self5' selfMid endSeq' rto' tm' hm
      have hAdvice :
          (TcpEffect.sentArmFields row self5' selfMid b.plan endSeq' now rto' tm').retrans.negative_advice_owed =
            selfMid.incarnation.retrans.negative_advice_owed := by
        unfold TcpEffect.sentArmFields
        dsimp only
        by_cases start : ((endSeq' != b.plan.seq) &&
            (decide (self5'.incarnation.timers.retransmit = seq.FAR) ||
              decide (row.incarnation.send.max = self5'.incarnation.send.una))) = true
        · simp only [start, ↓reduceIte]
        · by_cases again : (((endSeq' != b.plan.seq) && decide (b.plan.seq = self5'.incarnation.send.una)) &&
              decide (b.plan.seq < row.incarnation.send.max)) = true
          · by_cases later : core.num.U64.saturating_add now rto' > selfMid.incarnation.timers.retransmit <;>
              simp only [start, again, later, Bool.false_eq_true, ↓reduceIte]
          · simp only [start, again, Bool.false_eq_true, ↓reduceIte]
      simpa only [SendStaticEq, TcpEffect.sentArmRow, hAdvice] using hm
    have h6_s : SendStaticEq row self6 := by
      match retrans_run with
      | .skip .. => exact h5_s
      | .empty .. => exact arm_static h5_s
      | .text_hot .. => exact arm_static h5_s
      | .text_cold (largest := largest) (cold_ok := hsc) .. =>
        have hLargest : SendStaticEq row (TcpEffect.sentWithLargest self5 largest) := h5_s
        have hCold := sent_cold_static iR iM eR eM row _ _ _ _ _ _ hLargest hsc
        exact arm_static (by
          simpa only [SendStaticEq, TcpEffect.sentTextRow] using hCold)
    have h7_s : SendStaticEq row self7 := by
      cases syn_fin_cold_run with
      | cold _ _ _ hsc => exact sent_cold_static iR iM eR eM row _ _ _ _ _ _ h6_s hsc
      | skip => exact h6_s
    match tail_run with
    | .mk (self9 := self9) (arm_idle_run := harm_idle) (settle_run := hsettle) .. =>
      have h8_fn : ∀ {s7 s8 : conn.Conn B E} {idl : Bool},
          TcpEffect.SentIdleArmRun iR iM eR eM s7 idl s8 → SendStaticEq row s7 →
          SendStaticEq row s8 := by
        intro s7 s8 idl hrun hs7
        cases hrun with
        | on _ harm =>
          rw [TcpEffect.arm_idle_eq] at harm
          obtain rfl := ok_inj harm
          exact hs7
        | off => exact hs7
      have h8_s := h8_fn harm_idle h7_s
      have h9_s : SendStaticEq row self9 := by
        cases hsettle with
        | settle => exact h8_s
        | unchanged => exact h8_s
      unfold TcpEffect.sentFinalRow
      split <;> exact h9_s

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent
