import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Arrive.Duplicate

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopAckStageGate

open TcpLayerArrive (ok_inj bind_ok_inv)

section Steps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `duplicate`, a duplicate ACK (RFC 5681 section 3.2, RFC 6675 section 5): SND.NXT kept, the
credit and its bit in step (`LimitedMask`), in fast recovery `DupFast`, and a new fast recovery
`Entered`. -/
structure DuplicateGate (x d : conn.Conn B E) (seg : arrive.Seg) (newSack : Bool) : Prop where
  send_next : d.send.next = x.send.next
  limited : LimitedMask x → LimitedMask d
  fast : x.congestion.recovery = .Fast → DupFast x d
  entered : x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → Entered d
  outside_fast : d.congestion.recovery ≠ .Fast →
    (iwBit d = iwBit x ∧ d.send_cold.iw_sent = x.send_cold.iw_sent) ∧
      DuplicateCredit x d seg newSack

theorem duplicate_gate (x d : conn.Conn B E) (seg : arrive.Seg) (ece newSack : Bool)
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x seg ece newSack = ok d) :
    DuplicateGate x d seg newSack := by
  have epFacts : ∀ {s1 : conn.Conn B E}, TcpEffect.DuplicateEpCheck iR iM eR eM x s1 →
      s1.congestion = x.congestion ∧ s1.send.next = x.send.next ∧
        (LimitedMask x → LimitedMask s1) ∧ DupFast x s1 ∧
        iwBit s1 = iwBit x ∧ s1.send_cold.iw_sent = x.send_cold.iw_sent ∧
        s1.incarnation.has_rx_ack_window = x.incarnation.has_rx_ack_window ∧
        s1.incarnation.last_rx_ack_window = x.incarnation.last_rx_ack_window ∧
        s1.send_cold.limited_credit = x.send_cold.limited_credit ∧
        s1.agreed.sack = x.agreed.sack := by
    intro s1 hep
    have g1 : ∃ cnt : U64, s1 = { x with incarnation.send_cold.ep_seg_sent := cnt } ∧
        (cnt = x.send_cold.ep_seg_sent ∨
          (cnt = 0#u64 ∧ x.congestion.repair = .Sack ∧
            x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)) := by
      cases hep with
      | fast _ epOk =>
        obtain ⟨shape, kept | ⟨zero, ⟨covered, _⟩ | elapsed⟩⟩ := ep_round_check_reason iR iM eR eM epOk
        · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inl kept⟩
        · cases covered
        · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inr ⟨zero, elapsed⟩⟩
      | not_fast _ => exact ⟨x.send_cold.ep_seg_sent, rfl, Or.inl rfl⟩
    obtain ⟨cnt, e1, hcnt⟩ := g1
    have fast1 : DupFast x s1 := by
      rw [e1]
      exact {
        budget := rfl, partial_ack := rfl, credit := CB.refl _, count := hcnt,
        first_owed := Iff.rfl, lost_owed := Or.inr,
        timing := { last := rfl, until_ := rfl }, mode := rfl, partial_owed := fun _ => rfl }
    refine ⟨by rw [e1], by rw [e1], fun hl => by rw [e1]; exact hl, fast1,
      by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1]⟩
  have tailFacts : ∀ {r : congestion.Recovery} {s3 out : conn.Conn B E},
      (r = .Fast ↔ s3.congestion.recovery = .Fast) →
      TcpEffect.DuplicateSackTail iR iM eR eM r s3 out →
      out.send.next = s3.send.next ∧ (LimitedMask s3 → LimitedMask out) ∧
        (∀ y, DupFast y s3 → DupFast y out) ∧ (Entered s3 → Entered out) ∧
        out.congestion.recovery = s3.congestion.recovery ∧ (out.congestion.recovery ≠ .Fast → out = s3) := by
    intro r s3 out rIff htail
    cases htail with
    | sack fast repair sackOk =>
      have sackFacts := sack_recovery_gate iR iM eR eM _ out sackOk
      exact ⟨by rw [sackFacts.send], fun hl => CB.limited (CB.of_keep sackFacts.credit (by unfold limBit; rw [sackFacts.mask])) hl,
        fun _ hy => hy.sack_step iR iM eR eM repair sackOk, fun he => he.sack_step iR iM eR eM sackOk,
        sackFacts.recovery, fun nf => (nf (sackFacts.recovery.trans (rIff.mp fast))).elim⟩
    | keep _ => exact ⟨rfl, id, fun _ hy => hy, id, rfl, fun _ => rfl⟩
  cases (TcpEffect.duplicate_effect iR iM eR eM x seg ece newSack d).mp h with
  | @uncounted s1 _ ep other tail =>
    obtain ⟨s1rec, s1next, s1lim, fast1, s1iw, s1iws, s1has, s1last, s1cred, _⟩ := epFacts ep
    obtain ⟨fn, fl, fd, _, frec, equal⟩ := tailFacts
      (show x.incarnation.congestion.recovery = .Fast ↔ s1.congestion.recovery = .Fast by rw [s1rec]) tail
    refine {
      send_next := fn.trans s1next, limited := fun hl => fl (s1lim hl),
      fast := fun _ => fd x fast1, entered := fun nf df => absurd (s1rec ▸ frec ▸ df) nf,
      outside_fast := fun nf => ?_ }
    rw [equal nf]
    exact ⟨⟨s1iw, s1iws⟩, fun _ => Or.inl ⟨fun counts => other
      { counts with heard := s1has.trans counts.heard, same_window := s1last.trans counts.same_window }, s1cred⟩⟩
  | @duplicate flight lossFlight cg cc resend s1 self2 self3 _ ep counts _ _ ccStep limited resendStep tail =>
    obtain ⟨s1rec, s1next, s1lim, fast1, s1iw, s1iws, s1has_x, s1last_x, _, s1ag⟩ := epFacts ep
    have hmss1 : s1.incarnation.congestion.mss.val ≤ 65535 := by
      have e : s1.incarnation.congestion.mss.val = x.incarnation.congestion.mss.val :=
        congrArg (fun c : congestion.Congestion => c.mss.val) s1rec
      rw [e]; exact hmss
    have hres : (s1.incarnation.congestion.recovery = .Fast → resend ≠ .First) ∧
        (resend = .First → cg.duplicate_acks.val = 3 ∧ cg.recovery = .Fast) ∧
        (resend ≠ .First → cg.recovery = s1.incarnation.congestion.recovery) ∧
        cg.repair = s1.incarnation.congestion.repair := by
      cases ccStep with
      | reno _ dupOk =>
        obtain ⟨cg', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec _ lossFlight s1.incarnation.send.una
            s1.incarnation.send.max hmss1
        rw [hd'] at dupOk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj dupOk)
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩,
          fun e => (hkeep e).2, repair⟩
      | cubic _ dupOk =>
        obtain ⟨cg', cb', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec _ s1.incarnation.cc.cubic
            lossFlight s1.incarnation.send.una s1.incarnation.send.max hmss1
        rw [hd'] at dupOk
        obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj dupOk)
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩,
          fun e => (hkeep e).2, repair⟩
    obtain ⟨resFast, resThree, resKeep, repair⟩ := hres
    set c2 := TcpEffect.duplicateCapCongestion s1 ece cg
    have hc2' : c2.duplicate_acks = cg.duplicate_acks ∧ c2.recovery = cg.recovery ∧ c2.repair = cg.repair := by
      dsimp only [c2, TcpEffect.duplicateCapCongestion]
      cases ece <;> exact ⟨rfl, rfl, rfl⟩
    have h2 : self2.send.next = s1.send.next ∧
        self2.incarnation.resend = s1.incarnation.resend ∧ self2.congestion = c2 ∧
        self2.send_cold.ep_seg_budget = s1.send_cold.ep_seg_budget ∧
        self2.send_cold.ep_seg_sent = s1.send_cold.ep_seg_sent ∧
        self2.send_cold.ep_partial = s1.send_cold.ep_partial ∧
        (LimitedMask s1 → LimitedMask self2) ∧
        (3 ≤ c2.duplicate_acks.val → self2.send_cold.limited_credit = 0#u8) ∧
        (s1.congestion.recovery = .Fast → CB s1 self2) ∧ RoundTiming s1 self2 ∧
        iwBit self2 = iwBit s1 ∧ self2.send_cold.iw_sent = s1.send_cold.iw_sent ∧
        (self2.send_cold.limited_credit ≠ 0#u8 →
          self2.congestion.duplicate_acks.val < 3 ∧ (s1.agreed.sack = .Off ∨ newSack = true)) := by
      cases limited with
      | end_credit _ endOk =>
        rewrite [conn.Conn.end_limited_credit_eq] at endOk
        rw [← ok_inj endOk]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero rfl, fun _ => rfl,
          fun _ => Or.inr rfl, ⟨rfl, rfl⟩, rfl, rfl, fun nonzero => (nonzero rfl).elim⟩
      | grant ltThree _ cond _ =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_,
          fun three => absurd three (Nat.not_le_of_gt ltThree),
          fun fast => absurd fast cond.1, ⟨rfl, rfl⟩, ?_, rfl,
          fun _ => ⟨ltThree, cond.2.2.2.1⟩⟩
        · change ((s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val) ≠ 0
          have h16 : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
          rw [UScalar.val_or, h16]
          intro e
          have := Nat.and_or_distrib_right s1.incarnation.cold_mask.val 16 16
          rw [e] at this; simp at this
        · change (s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val = iwBit s1
          have disjoint : conn.COLD_LIMITED.val &&& conn.COLD_IW.val = 0 := by
            rewrite [conn.COLD_LIMITED_eq, conn.COLD_IW_eq]; decide
          rw [UScalar.val_or, Nat.and_or_distrib_right, disjoint, Nat.or_zero]
      | no_grant ltThree _ _ =>
        have keptIff : ((match s1.incarnation.agreed.sack with | .Off => true | .On => false) || newSack) = true →
            s1.agreed.sack = .Off ∨ newSack = true := by
          cases s1.incarnation.agreed.sack <;> simp
        by_cases hkeep : (match s1.incarnation.agreed.sack with | .Off => true | .On => false) || newSack
        · have hkval : TcpEffect.duplicateKeptCredit s1 newSack = s1.send_cold.limited_credit :=
            ite_eq_left hkeep
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
            fun hl => hl.of_eq (by dsimp [TcpEffect.duplicateKeptRow]; rw [hkval]) rfl,
            fun three => absurd three (Nat.not_le_of_gt ltThree),
            fun _ => CB.of_keep (by dsimp [TcpEffect.duplicateKeptRow]; rw [hkval]) rfl,
            ⟨rfl, rfl⟩, rfl, rfl, fun _ => ⟨ltThree, keptIff hkeep⟩⟩
        · have hkval : TcpEffect.duplicateKeptCredit s1 newSack = 0#u8 :=
            ite_eq_right hkeep
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero hkval,
            fun _ => hkval, fun _ => Or.inr hkval, ⟨rfl, rfl⟩, rfl, rfl,
            fun nonzero => (nonzero hkval).elim⟩
    obtain ⟨n2, r2e, cg2, bud2, sent2, part2, lim2, zero2, cb2, timing2, iw2, iwSent2, credit2⟩ := h2
    have h3 : self3.send.next = s1.send.next ∧ (LimitedMask s1 → LimitedMask self3) ∧
        (resend ≠ .First → self3 = self2) ∧
        (resend = .First → s1.congestion.recovery ≠ .Fast → Entered self3 ∧
          self3.congestion.recovery = c2.recovery) := by
      cases resendStep with
      | @first self4 self6 self7 _ isFirst clearOk entry eceCwnd refreshOk =>
        obtain ⟨c41, c42, c43, c44, c45, c46, cb4, _, _⟩ := clear_limited_gate iR iM eR eM _ self4 clearOk
        obtain ⟨d51, d52, d53, d54, d55, d56, d57, d58, d61, d62, d63, d64, d65, d66⟩ :
            self6.send.next = self4.send.next ∧ True ∧ True ∧
            self6.congestion.recovery = self4.congestion.recovery ∧
            self6.send_cold.limited_credit = 0#u8 ∧ 0 < self6.send_cold.ep_seg_budget.val ∧
            self6.send_cold.ep_seg_sent = 0#u64 ∧ self6.send_cold.ep_partial = .NotYet ∧
            True ∧ True ∧ True ∧ True ∧ True ∧ True := by
          cases entry with
          | fast wasFast => exact absurd isFirst (resFast wasFast)
          | @enter self5 _ not_fast budgetOk capOk =>
            obtain ⟨d51, d52, d53, d54, d55, d56, d57, d58⟩ :=
              init_budget_gate iR iM eR eM _ self5 _ _ _ budgetOk
            obtain ⟨d61, d62, d63, d64, d65, d66⟩ :=
              cap_successive_loss_gate iR iM eR eM _ self6 _ _ _ capOk
            refine ⟨(congrArg conn.Sending.next d61).trans d51, trivial, trivial,
              d65.trans (congrArg congestion.Congestion.recovery d54), ?_, ?_, ?_, ?_,
              trivial, trivial, trivial, trivial, trivial, trivial⟩
            · have credit2 : self2.send_cold.limited_credit = 0#u8 :=
                zero2 (by rw [hc2'.1, (resThree isFirst).1])
              have credit4 : self4.send_cold.limited_credit = 0#u8 := by
                rcases cb4 with ⟨e4, -⟩ | e4
                · rw [e4, credit2]
                · exact e4
              rw [d63, d55]; exact credit4
            · rw [d63]; exact d56
            · rw [d63]; exact d57
            · rw [d63]; exact d58
        have k7 : self7.send.next = self6.send.next ∧ self7.send_cold = self6.send_cold ∧
            self7.congestion.recovery = self6.congestion.recovery := by
          cases eceCwnd with
          | ece _ _ => exact ⟨rfl, rfl, rfl⟩
          | plain _ => exact ⟨rfl, rfl, rfl⟩
        obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ self3 refreshOk
        have sc7 : self7.send_cold = self6.send_cold := k7.2.1
        refine ⟨?_, fun _ => LimitedMask.of_zero ?_, fun nf => absurd isFirst nf, fun _ _ => ⟨{
          first_owed := rfl, sent_zero := ?_, budget_positive := ?_,
          partial_unseen := ?_, credit_zero := ?_ }, ?_⟩⟩
        · show self7.send.next = s1.send.next
          rw [k7.1, d51, c41, n2]
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d55]
        · show self7.send_cold.ep_seg_sent = 0#u64
          rw [sc7, d57]
        · show 0 < self7.send_cold.ep_seg_budget.val
          rw [sc7]; exact d56
        · show self7.send_cold.ep_partial = .NotYet
          rw [sc7, d58]
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d55]
        · show self7.congestion.recovery = c2.recovery
          rw [k7.2.2, d54, c43, cg2]
      | keep _ =>
        exact ⟨n2, lim2, fun _ => rfl, fun rf => absurd rf (by rename_i hnf; exact hnf)⟩
    obtain ⟨n3, lim3, eq3, ent3⟩ := h3
    obtain ⟨fn, fl, fd, fe, frec, equal⟩ := tailFacts Iff.rfl tail
    have s1fast : x.incarnation.congestion.recovery = .Fast →
        s1.incarnation.congestion.recovery = .Fast := fun f =>
      (congrArg congestion.Congestion.recovery s1rec).trans f
    refine {
      send_next := fn.trans (n3.trans s1next), limited := fun hl => fl (lim3 (s1lim hl)),
      fast := fun xf => ?_, entered := fun xnf df => ?_, outside_fast := ?_ }
    · have rnf := resFast (s1fast xf)
      apply fd x
      rw [eq3 rnf]
      exact fast1.step bud2 part2 (cb2 (s1fast xf)) sent2 r2e timing2
        (by rw [cg2, hc2'.2.2]; exact repair)
    · have s1nf : s1.incarnation.congestion.recovery ≠ .Fast := fun f =>
        xnf ((congrArg congestion.Congestion.recovery s1rec).symm.trans f)
      have f3 : self3.incarnation.congestion.recovery = .Fast := frec.symm.trans df
      by_cases rf : resend = .First
      · exact fe (ent3 rf s1nf).1
      · rw [eq3 rf] at f3
        have : self2.incarnation.congestion.recovery = s1.incarnation.congestion.recovery := by
          rw [show self2.incarnation.congestion = c2 from cg2, hc2'.2.1, resKeep rf]
        exact absurd (this.symm.trans f3) s1nf
    · intro nf
      have notFirst : resend ≠ .First := by
        intro rf
        exact nf (frec.trans ((ent3 rf fun f => resFast f rf).2.trans
          (hc2'.2.1.trans (resThree rf).2)))
      rw [equal nf, eq3 notFirst]
      refine ⟨by rw [iw2, iwSent2, s1iw, s1iws]; exact ⟨rfl, rfl⟩, fun credit => Or.inr ⟨?_, ?_⟩⟩
      · exact { counts with
          heard := s1has_x.symm.trans counts.heard
          same_window := s1last_x.symm.trans counts.same_window }
      · have hcr := credit2 credit
        exact ⟨hcr.1, hcr.2.imp (fun h => s1ag ▸ h) id⟩

end Steps
end TcpLayerTopAckStageGate
