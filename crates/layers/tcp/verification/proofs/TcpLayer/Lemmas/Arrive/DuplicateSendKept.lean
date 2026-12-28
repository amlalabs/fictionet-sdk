import TcpLayer.Effect.Arrive.Duplicate
import TcpLayer.Effect.Arrive.SackRecovery
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec

/-! # A duplicate ACK keeps the sender's record

`duplicate_sack_dups`: `duplicate` keeps the send record (SND.UNA, SND.MAX, SND.WND and the
rest of `send`), leaves the SACK duplicate count kept or zero, and enters no recovery from
none. `cap_successive_loss` and `clear_limited_transmit` keep the same fields. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

theorem cap_successive_loss_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {a b : conn.Conn B E} {u cw ss : U64}
    (hcp : arrive.Conn.cap_successive_loss iR iM eR eM a u cw ss = ok b) :
    b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
  unfold arrive.Conn.cap_successive_loss at hcp
  split at hcp
  · rw [← TcpLayerArrive.ok_inj hcp]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨⟨_, _⟩, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    rw [← TcpLayerArrive.ok_inj hcp]; exact ⟨rfl, rfl, rfl⟩

theorem clear_limited_transmit_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {a b : conn.Conn B E}
    (hc : conn.Conn.clear_limited_transmit iR iM eR eM a = ok b) :
    b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
  rw [conn.Conn.clear_limited_transmit_eq] at hc
  rw [← TcpLayerArrive.ok_inj hc]; exact ⟨rfl, rfl, rfl⟩

theorem duplicate_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {seg : arrive.Seg} {ece newSack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM x seg ece newSack = ok d) :
    (d.send_cold.sack_dups = 0#u8 ∨ d.send_cold.sack_dups = x.send_cold.sack_dups) ∧
      (d.congestion.recovery = .None → x.congestion.recovery = .None) ∧
      d.send = x.send := by
  have hep : ∀ {a b : conn.Conn B E}, TcpEffect.DuplicateEpCheck iR iM eR eM a b →
      b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
    intro a b he
    cases he with
    | not_fast _ => exact ⟨rfl, rfl, rfl⟩
    | fast _ ep_ok =>
      obtain ⟨_, heq⟩ := TcpLayerTopCloseArriveAckSpec.ep_round_check_total iR iM eR eM a false
      rw [heq] at ep_ok
      cases TcpLayerArrive.ok_inj ep_ok
      exact ⟨rfl, rfl, rfl⟩
  have htail : ∀ {rec : congestion.Recovery} {a b : conn.Conn B E},
      TcpEffect.DuplicateSackTail iR iM eR eM rec a b →
      b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
    intro rec a b ht
    cases ht with
    | keep _ => exact ⟨rfl, rfl, rfl⟩
    | sack _ _ sack_ok =>
      have hsr := (TcpEffect.sack_recovery_effect iR iM eR eM a b).mp sack_ok
      have hsw : ∀ {cg cg' : congestion.Congestion} {fl pi : U64},
          congestion.sack_window cg fl pi = ok cg' → cg'.recovery = cg.recovery := by
        intro cg cg' fl pi hw
        unfold congestion.sack_window at hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        rw [← TcpLayerArrive.ok_inj hw]
      cases hsr with
      | keep_first _ _ _ hw _ | budget_exhausted _ _ _ hw _ _ | resend_lost _ _ _ hw _ _ _ _
      | window_full _ _ _ hw _ _ _ | no_hole _ _ _ hw _ _ _ _ =>
        exact ⟨rfl, hsw hw, rfl⟩
  match TcpEffect.duplicate_to_run iR iM eR eM h with
  | .uncounted ep _ tail =>
    obtain ⟨e1, e2, e3⟩ := hep ep
    obtain ⟨t1, t2, t3⟩ := htail tail
    exact ⟨Or.inr (t1.trans e1), fun h0 => by rw [← e2, ← t2]; exact h0, t3.trans e3⟩
  | .duplicate ep _ _ _ cc_step limited resend_step tail =>
    obtain ⟨e1, e2, e3⟩ := hep ep
    obtain ⟨t1, t2, t3⟩ := htail tail
    have hcc : ∀ {self1 : conn.Conn B E} {lf : U64} {c : congestion.Congestion} {cc : conn.Cc}
        {resend : conn.Resend},
        TcpEffect.DuplicateCc self1 lf c cc resend →
        c.recovery = .None → self1.congestion.recovery = .None := by
      intro self1 lf cg cc resend hcs hnone
      cases hcs with
      | reno _ dup_ok =>
        cases hr : self1.congestion.recovery with
        | None => rfl
        | Fast =>
          unfold congestion.duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Fast := hr
          rw [hr'] at dup_ok
          simp only [↓reduceIte, lift, bind_ok] at dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
          simp at hnone
        | Timeout =>
          unfold congestion.duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Timeout := hr
          rw [hr'] at dup_ok
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at dup_ok
          split at dup_ok
          · obtain ⟨b1, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
            split at dup_ok
            · obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              cases hnone
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              simp at hnone
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
            simp at hnone
      | cubic _ dup_ok =>
        cases hr : self1.congestion.recovery with
        | None => rfl
        | Fast =>
          unfold congestion.cubic_duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Fast := hr
          rw [hr'] at dup_ok
          simp only [↓reduceIte, lift, bind_ok] at dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
          simp at hnone
        | Timeout =>
          unfold congestion.cubic_duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Timeout := hr
          rw [hr'] at dup_ok
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at dup_ok
          split at dup_ok
          · obtain ⟨b1, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
            split at dup_ok
            · obtain ⟨⟨_, _⟩, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              cases hnone
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              simp at hnone
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
            simp at hnone
    have hlim : ∀ {self1 self2 : conn.Conn B E} {c2 : congestion.Congestion} {cc : conn.Cc},
        TcpEffect.DuplicateLimited iR iM eR eM self1 ece newSack c2 cc self2 →
        self2.send_cold.sack_dups = self1.send_cold.sack_dups ∧
        self2.congestion.recovery = c2.recovery ∧ self2.send = self1.send := by
      intro self1 self2 c2 cc hl
      cases hl with
      | end_credit _ end_ok =>
        unfold conn.Conn.end_limited_credit at end_ok
        rw [← TcpLayerArrive.ok_inj end_ok]; exact ⟨rfl, rfl, rfl⟩
      | grant _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | no_grant _ _ _ => exact ⟨rfl, rfl, rfl⟩
    obtain ⟨l1, l2, l3⟩ := hlim limited
    have hcapRec : ∀ {self1 : conn.Conn B E} {cg : congestion.Congestion},
        (TcpEffect.duplicateCapCongestion self1 ece cg).recovery = cg.recovery := by
      intro self1 cg; unfold TcpEffect.duplicateCapCongestion; split_ifs <;> rfl
    cases resend_step with
    | keep _ =>
      refine ⟨Or.inr (t1.trans (l1.trans e1)), fun h0 => ?_, t3.trans (l3.trans e3)⟩
      rw [t2, l2, hcapRec] at h0
      rw [← e2]
      exact hcc cc_step h0
    | @first _ _ self7 _ _ clear_ok entry ece_cwnd refresh_ok =>
      obtain ⟨_, cl2, cl3⟩ := clear_limited_transmit_sack_dups clear_ok
      have hentry : ∀ {self1 self4 self6 : conn.Conn B E} {fl : U64},
          TcpEffect.DuplicateRecoveryEntry iR iM eR eM self1 self4 fl self6 →
          self6.send_cold.sack_dups = 0#u8 ∧ self6.congestion.recovery = self4.congestion.recovery ∧
          self6.send = self4.send := by
        intro self1 self4 self6 fl he
        cases he with
        | fast _ => exact ⟨rfl, rfl, rfl⟩
        | enter _ budget_ok cap_ok =>
          obtain ⟨_, hbg⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
            iR iM eR eM _ fl self1.incarnation.send.una self1.incarnation.send.max
          have hb_eq := TcpLayerArrive.ok_inj (budget_ok.symm.trans hbg)
          obtain ⟨hc1, hc2, hc3⟩ := cap_successive_loss_sack_dups cap_ok
          rw [hc1, hc2, hc3, hb_eq]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨he1, he2, he3⟩ := hentry entry
      have hece : ∀ {a b : conn.Conn B E}, TcpEffect.DuplicateEceCwnd a ece b →
          b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
          b.send = a.send := by
        intro a b hew
        cases hew with
        | ece _ _ => exact ⟨rfl, rfl, rfl⟩
        | plain _ => exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hw1, hw2, hw3⟩ := hece ece_cwnd
      obtain ⟨_, hrf⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      have href_eq := TcpLayerArrive.ok_inj (refresh_ok.symm.trans hrf)
      refine ⟨Or.inl (by rw [t1, href_eq]; change self7.send_cold.sack_dups = 0#u8; rw [hw1]; exact he1), fun h0 => ?_,
        by rw [t3, href_eq]; change self7.send = _; rw [hw3, he3, cl3, l3, e3]⟩
      rw [t2, href_eq] at h0
      change self7.congestion.recovery = congestion.Recovery.None at h0
      rw [hw2, he2, cl2, l2, hcapRec] at h0
      rw [← e2]
      exact hcc cc_step h0

end TcpLayerTopOpenGoRowRecords
