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
structure DuplicateGate (x d : conn.Conn B E) (window : U16) (newSack : Bool) : Prop where
  send_next : d.send.next = x.send.next
  limited : LimitedMask x → LimitedMask d
  fast : x.congestion.recovery = .Fast → DupFast x d
  entered : x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → Entered d
  outside_fast : d.congestion.recovery ≠ .Fast →
    (iwBit d = iwBit x ∧ d.send_cold.iw_sent = x.send_cold.iw_sent) ∧
      DuplicateCredit x d window newSack

theorem duplicate_gate (x d : conn.Conn B E) (window : U16) (ece newSack : Bool)
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    DuplicateGate x d window newSack := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨r, fast⟩, hrf, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (fast = true ↔ x.incarnation.congestion.recovery = .Fast) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrf <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrf) <;> simp
  obtain ⟨hr1, hfa⟩ := hr
  subst hr1
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have g1 : ∃ cnt : U64, s1 = { x with incarnation.send_cold.ep_seg_sent := cnt } ∧
      (cnt = x.send_cold.ep_seg_sent ∨
        (cnt = 0#u64 ∧ x.congestion.repair = .Sack ∧
          x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)) := by
    cases fast <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    · exact ⟨x.send_cold.ep_seg_sent, (ok_inj hs1).symm, Or.inl rfl⟩
    · have checked : arrive.Conn.ep_round_check iR iM eR eM x false = ok s1 := hs1
      obtain ⟨shape, kept | ⟨zero, ⟨covered, _⟩ | elapsed⟩⟩ := ep_round_check_reason iR iM eR eM checked
      · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inl kept⟩
      · cases covered
      · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inr ⟨zero, elapsed⟩⟩
  obtain ⟨cnt, e1, hcnt⟩ := g1
  have fast1 : DupFast x s1 := by
    rw [e1]
    exact {
      budget := rfl, partial_ack := rfl, credit := CB.refl _, count := hcnt,
      first_owed := Iff.rfl, lost_owed := Or.inr,
      timing := { last := rfl, until_ := rfl }, mode := rfl, partial_owed := fun _ => rfl }
  have s1rec : s1.congestion = x.congestion := by rw [e1]
  have s1next : s1.send.next = x.send.next := by rw [e1]
  have s1lim : LimitedMask x → LimitedMask s1 := fun hl => by rw [e1]; exact hl
  split at h
  · rename_i changedWindow
    obtain ⟨⟨r1, b⟩, hrb, h⟩ := bind_ok_inv h
    have hrb' : r1 = s1.incarnation.congestion.repair ∧
        (b = true ↔ s1.incarnation.congestion.repair = .Sack) := by
      cases hx : s1.incarnation.congestion.repair <;> rw [hx] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
    obtain ⟨hr2, hb⟩ := hrb'
    subst hr2
    simp only [uncurry_apply_pair] at h
    by_cases both : (fast && b) = true
    · simp only [both, ↓reduceIte] at h
      obtain ⟨ff, bb⟩ := (Bool.and_eq_true _ _).mp both
      have sackFacts := sack_recovery_gate iR iM eR eM _ d h
      refine {
        send_next := by rw [sackFacts.send]; exact s1next,
        limited := fun hl => CB.limited
          (CB.of_keep sackFacts.credit (by unfold limBit; rw [sackFacts.mask])) (s1lim hl),
        fast := fun _ => fast1.sack_step iR iM eR eM (hb.mp bb) h,
        entered := fun nf => absurd (hfa.mp ff) nf, outside_fast := ?_ }
      intro nf
      exact (nf (sackFacts.recovery.trans ((congrArg congestion.Congestion.recovery s1rec).trans
        (hfa.mp ff)))).elim
    · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      refine {
        send_next := s1next, limited := s1lim, fast := fun _ => fast1,
        entered := fun nf df => absurd (s1rec ▸ df) nf, outside_fast := ?_ }
      intro _
      rw [e1]
      refine ⟨⟨rfl, rfl⟩, fun _ => Or.inl ⟨?_, rfl⟩⟩
      intro same
      have seen : s1.incarnation.has_rx_ack_window = true := by rw [e1]; exact same.1
      have last : s1.incarnation.last_rx_ack_window = window := by rw [e1]; exact same.2
      simp [seen, last] at changedWindow
  · rename_i sameWindow
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
    have hr' : r1 = s1.incarnation.congestion.recovery ∧
        (wf = true ↔ s1.incarnation.congestion.recovery = .Fast) := by
      cases hx : s1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
    obtain ⟨hr1', hwf⟩ := hr'
    subst hr1'
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨sc, lf⟩, hsl, h⟩ := bind_ok_inv h
    have hsc : sc = s1.send_cold := by
      split at hsl
      · obtain ⟨_, _, hsl⟩ := bind_ok_inv hsl
        exact (Prod.mk.inj (ok_inj hsl)).1.symm
      · exact (Prod.mk.inj (ok_inj hsl)).1.symm
    subst hsc
    simp only [uncurry_apply_pair] at h
    have hmss1 : s1.incarnation.congestion.mss.val ≤ 65535 := by
      have e : s1.incarnation.congestion.mss.val = x.incarnation.congestion.mss.val :=
        congrArg (fun c : congestion.Congestion => c.mss.val) s1rec
      rw [e]; exact hmss
    obtain ⟨⟨c, c1, resend⟩, hcc, h⟩ := bind_ok_inv h
    have hres : (s1.incarnation.congestion.recovery = .Fast → resend ≠ .First) ∧
        (resend = .First → c.duplicate_acks.val = 3 ∧ c.recovery = .Fast) ∧
        (resend ≠ .First → c.recovery = s1.incarnation.congestion.recovery) ∧
        c.repair = s1.incarnation.congestion.repair := by
      split at hcc
      · obtain ⟨⟨cg, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec _ lf s1.incarnation.send.una
            s1.incarnation.send.max hmss1
        rw [hd'] at hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hd)
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩, fun e => (hkeep e).2, repair⟩
      · obtain ⟨⟨cg, cb, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', cb', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec _ s1.incarnation.cc.cubic lf
            s1.incarnation.send.una s1.incarnation.send.max hmss1
        rw [hd'] at hd
        have t0 := ok_inj hd
        simp only [Prod.mk.injEq] at t0
        obtain ⟨rfl, rfl, rfl⟩ := t0
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩, fun e => (hkeep e).2, repair⟩
    obtain ⟨resFast, resThree, resKeep, repair⟩ := hres
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    have hc2' : c2.duplicate_acks = c.duplicate_acks ∧ c2.recovery = c.recovery ∧ c2.repair = c.repair := by
      split at hc2
      · obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        rw [← ok_inj hc2]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj hc2]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
    have h2 : self2.send.next = s1.send.next ∧
        self2.incarnation.resend = s1.incarnation.resend ∧ self2.congestion = c2 ∧
        self2.send_cold.ep_seg_budget = s1.send_cold.ep_seg_budget ∧
        self2.send_cold.ep_seg_sent = s1.send_cold.ep_seg_sent ∧
        self2.send_cold.ep_partial = s1.send_cold.ep_partial ∧
        (LimitedMask s1 → LimitedMask self2) ∧
        (3 ≤ c2.duplicate_acks.val → self2.send_cold.limited_credit = 0#u8) ∧
        (wf = true → CB s1 self2) ∧ RoundTiming s1 self2 ∧
        iwBit self2 = iwBit s1 ∧ self2.send_cold.iw_sent = s1.send_cold.iw_sent ∧
        (self2.send_cold.limited_credit ≠ 0#u8 →
          self2.congestion.duplicate_acks.val < 3 ∧ (s1.agreed.sack = .Off ∨ newSack = true)) := by
      split at hself2
      · rewrite [conn.Conn.end_limited_credit_eq] at hself2
        rw [← ok_inj hself2]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero rfl, fun _ => rfl,
          fun _ => Or.inr rfl, ⟨rfl, rfl⟩, rfl, rfl, fun nonzero => (nonzero rfl).elim⟩
      · rename_i notThree
        obtain ⟨⟨sk, sb⟩, hsack, hself2⟩ := bind_ok_inv hself2
        have sackFields : sk = s1.agreed.sack ∧ (sb = true ↔ s1.agreed.sack = .Off) := by
          cases eq : s1.incarnation.agreed.sack <;> rw [eq] at hsack <;>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsack) <;> simp
        obtain ⟨rfl, sackOff⟩ := sackFields
        simp only [uncurry_apply_pair] at hself2
        obtain ⟨i, _, hself2⟩ := bind_ok_inv hself2
        obtain ⟨⟨i1, sk1, i2⟩, hii, hself2⟩ := bind_ok_inv hself2
        simp only [uncurry_apply_pair] at hself2
        rw [← ok_inj hself2]
        split at hii
        · rename_i cond
          obtain ⟨i3, hi3, hii⟩ := bind_ok_inv hii
          simp only [lift, bind_ok] at hii
          have e := ok_inj hii
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_, fun three => absurd three notThree,
            (fun wft => ?_), ⟨rfl, rfl⟩, ?_, rfl, fun _ => ⟨Nat.lt_of_not_ge notThree, ?_⟩⟩
          · change ((s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val) ≠ 0
            have h16 : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
            rw [UScalar.val_or, h16]
            intro e
            have := Nat.and_or_distrib_right s1.incarnation.cold_mask.val 16 16
            rw [e] at this
            simp at this
          · rw [wft] at cond
            simp at cond
          · change (s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val
                = iwBit s1
            have disjoint : conn.COLD_LIMITED.val &&& conn.COLD_IW.val = 0 := by
              rewrite [conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
              decide
            rw [UScalar.val_or, Nat.and_or_distrib_right, disjoint, Nat.or_zero]
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at cond
            exact cond.1.1.2.imp sackOff.mp id
        · obtain ⟨b1, hb1, hii⟩ := bind_ok_inv hii
          obtain ⟨i3, hi3, hii⟩ := bind_ok_inv hii
          have e := ok_inj hii
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          split at hi3
          · rename_i keepsCredit
            obtain rfl := ok_inj hi3
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hl => hl.of_eq rfl rfl,
              fun three => absurd three notThree, fun _ => CB.of_keep rfl rfl, ⟨rfl, rfl⟩, rfl, rfl,
              fun _ => ⟨Nat.lt_of_not_ge notThree, by
                simp only [Bool.or_eq_true] at keepsCredit
                refine keepsCredit.imp (fun enabled => ?_) id
                cases setting : s1.incarnation.agreed.sack
                · rfl
                · rw [setting] at hb1
                  have impossible : false = true := (ok_inj hb1).trans enabled
                  cases impossible⟩⟩
          · obtain rfl := ok_inj hi3
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero rfl,
              fun three => absurd three notThree, fun _ => Or.inr rfl, ⟨rfl, rfl⟩, rfl, rfl,
              fun nonzero => (nonzero rfl).elim⟩
    obtain ⟨n2, r2e, cg2, bud2, sent2, part2, lim2, zero2, cb2, timing2, iw2, iwSent2, credit2⟩ := h2
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbv : b = true ↔ resend = .First := by
      cases resend <;> simp at hb <;> subst hb <;> simp
    obtain ⟨self3, hself3, h⟩ := bind_ok_inv h
    have h3 : self3.send.next = s1.send.next ∧ (LimitedMask s1 → LimitedMask self3) ∧
        (resend ≠ .First → self3 = self2) ∧
        (resend = .First → wf = false → Entered self3 ∧
          self3.congestion.recovery = c2.recovery) := by
      split at hself3
      · rename_i bt
        have rf : resend = .First := hbv.mp bt
        have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        subst wff
        obtain ⟨self4, h4, hself3⟩ := bind_ok_inv hself3
        obtain ⟨c41, c42, c43, c44, c45, c46, cb4, _, _⟩ := clear_limited_gate iR iM eR eM _ self4 h4
        obtain ⟨self5, h5, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨d51, d52, d53, d54, d55, d56, d57, d58⟩ := init_budget_gate iR iM eR eM _ self5 _ _ _ h5
        obtain ⟨self6, h6, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨d61, d62, d63, d64, d65, d66⟩ := cap_successive_loss_gate iR iM eR eM _ self6 _ _ _ h6
        obtain ⟨self7, h7, hself3⟩ := bind_ok_inv hself3
        have k7 : self7.send = self6.send ∧ self7.send_cold = self6.send_cold ∧
            self7.congestion.recovery = self6.congestion.recovery := by
          split at h7
          · obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            simp only [lift, bind_ok] at h7
            obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
          · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨⟨e, b1⟩, _, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        obtain ⟨⟨s', es⟩, hses, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        have hs' : s' = self7.send := by
          split at hses <;> exact (Prod.mk.inj (ok_inj hses)).1.symm
        subst hs'
        obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ self3 hself3
        have credit2 : self2.send_cold.limited_credit = 0#u8 :=
          zero2 (by rw [hc2'.1, (resThree rf).1])
        have credit4 : self4.send_cold.limited_credit = 0#u8 := by
          rcases cb4 with ⟨e4, -⟩ | e4
          · rw [e4, credit2]
          · exact e4
        have sc7 : self7.send_cold = self6.send_cold := k7.2.1
        refine ⟨?_, fun _ => LimitedMask.of_zero ?_, fun nf => absurd rf nf, fun _ _ => ⟨{
          first_owed := rfl, sent_zero := ?_, budget_positive := ?_,
          partial_unseen := ?_, credit_zero := ?_ }, ?_⟩⟩
        · show self7.send.next = s1.send.next
          rw [k7.1, d61, d51]
          show self4.send.next = s1.send.next
          rw [c41, n2]
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d63, d55]; exact credit4
        · show self7.send_cold.ep_seg_sent = 0#u64
          rw [sc7, d63]; exact d57
        · show 0 < self7.send_cold.ep_seg_budget.val
          rw [sc7, d63]; exact d56
        · show self7.send_cold.ep_partial = .NotYet
          rw [sc7, d63]; exact d58
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d63, d55]; exact credit4
        · show self7.congestion.recovery = c2.recovery
          rw [k7.2.2, d65, d54]
          show self4.congestion.recovery = c2.recovery
          rw [c43, cg2]
      · rename_i bf
        rw [← ok_inj hself3]
        exact ⟨n2, lim2, fun _ => rfl, fun rf => absurd (hbv.mpr rf) bf⟩
    obtain ⟨n3, lim3, eq3, ent3⟩ := h3
    obtain ⟨⟨r2, b1⟩, hr2, h⟩ := bind_ok_inv h
    have hr2' : r2 = self3.incarnation.congestion.recovery ∧
        (b1 = true ↔ self3.incarnation.congestion.recovery = .Fast) := by
      cases hx : self3.incarnation.congestion.recovery <;> rw [hx] at hr2 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr2) <;> simp
    obtain ⟨hr2e, hFast⟩ := hr2'
    subst hr2e
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r3, b2⟩, hr3, h⟩ := bind_ok_inv h
    have hr3' : r3 = self3.incarnation.congestion.repair ∧
        (b2 = true ↔ self3.incarnation.congestion.repair = .Sack) := by
      cases hx : self3.incarnation.congestion.repair <;> rw [hx] at hr3 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr3) <;> simp
    obtain ⟨repairKind, isSack⟩ := hr3'
    subst repairKind
    simp only [uncurry_apply_pair] at h
    have fin : d.send.next = self3.send.next ∧ (LimitedMask self3 → LimitedMask d) ∧
        (∀ y, DupFast y self3 → DupFast y d) ∧ (Entered self3 → Entered d) ∧
        d.congestion.recovery = self3.congestion.recovery ∧ (d.congestion.recovery ≠ .Fast → d = self3) := by
      by_cases both : (b1 && b2) = true
      · simp only [both, ↓reduceIte] at h
        have sackFacts := sack_recovery_gate iR iM eR eM _ d h
        exact ⟨by rw [sackFacts.send], fun hl => CB.limited (CB.of_keep sackFacts.credit (by unfold limBit; rw [sackFacts.mask])) hl,
          fun _ hy => hy.sack_step iR iM eR eM (isSack.mp ((Bool.and_eq_true _ _).mp both).2) h, fun he => he.sack_step iR iM eR eM h, sackFacts.recovery,
          fun nf => (nf (sackFacts.recovery.trans (hFast.mp (by
            simp only [Bool.and_eq_true] at both
            exact both.1)))).elim⟩
      · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]; exact ⟨rfl, id, fun _ hy => hy, id, rfl, fun _ => rfl⟩
    obtain ⟨fn, fl, fd, fe, frec, equal⟩ := fin
    have s1fast : x.incarnation.congestion.recovery = .Fast →
        s1.incarnation.congestion.recovery = .Fast := fun f =>
      (congrArg congestion.Congestion.recovery s1rec).trans f
    refine {
      send_next := fn.trans (n3.trans s1next), limited := fun hl => fl (lim3 (s1lim hl)),
      fast := fun xf => ?_, entered := fun xnf df => ?_, outside_fast := ?_ }
    · have rnf := resFast (s1fast xf)
      apply fd x
      rw [eq3 rnf]
      exact fast1.step bud2 part2 (cb2 (hwf.mpr (s1fast xf))) sent2 r2e timing2
        (by rw [cg2, hc2'.2.2]; exact repair)
    · have s1nf : s1.incarnation.congestion.recovery ≠ .Fast := fun f =>
        xnf ((congrArg congestion.Congestion.recovery s1rec).symm.trans f)
      have f3 : self3.incarnation.congestion.recovery = .Fast := frec.symm.trans df
      by_cases rf : resend = .First
      · have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd (hwf.mp rfl) s1nf
        exact fe (ent3 rf wff).1
      · rw [eq3 rf] at f3
        have : self2.incarnation.congestion.recovery = s1.incarnation.congestion.recovery := by
          rw [show self2.incarnation.congestion = c2 from cg2, hc2'.2.1, resKeep rf]
        exact absurd (this.symm.trans f3) s1nf
    · intro nf
      have notFirst : resend ≠ .First := by
        intro rf
        have notFast : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        exact nf (frec.trans ((ent3 rf notFast).2.trans
          (hc2'.2.1.trans (resThree rf).2)))
      rw [equal nf, eq3 notFirst]
      refine ⟨by rw [iw2, iwSent2, e1]; exact ⟨rfl, rfl⟩, fun credit => Or.inr ⟨?_, ?_⟩⟩
      · have known : s1.has_rx_ack_window = true ∧ s1.last_rx_ack_window = window := by
          constructor
          · by_contra unseen
            exact sameWindow (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true unseen)))
          · by_contra different
            exact sameWindow (Bool.or_eq_true_iff.mpr (Or.inr (bne_iff_ne.mpr different)))
        rw [e1] at known
        exact known
      · obtain ⟨counted, sack⟩ := credit2 credit
        rw [e1] at sack
        exact ⟨counted, sack⟩

end Steps
end TcpLayerTopAckStageGate
