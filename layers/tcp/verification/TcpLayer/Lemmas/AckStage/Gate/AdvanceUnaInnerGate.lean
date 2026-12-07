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
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Congestion.HyStartOnly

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

/-- `refresh_cold_mask` keeps the `COLD_LIMITED` bit and every other field. -/
theorem refresh_gate (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ limBit d = limBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have sixteen : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  change m.val &&& conn.COLD_LIMITED.val = x.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rw [← sixteen, ← Nat.and_assoc, ← Nat.and_assoc, kv]

theorem refresh_gate_iw (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ iwBit d = iwBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  change m.val &&& conn.COLD_IW.val = x.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- `recovery_ack`, the hot path's ACK of new data in fast recovery. -/
theorem recovery_ack_gate (y d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM y acked ack = ok d) :
    d.send = y.send ∧ CB y d ∧
      (¬ y.congestion.recover.val < ack.val → d.congestion.recovery = .Fast → FastAcked y d ∧ RoundFeedback y d ack) ∧ iwBit d = iwBit y := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have feedback := ep_round_ack_feedback iR iM eR eM y y1 ack hy1
  obtain ⟨cnt, rfl, hcnt⟩ := ep_round_ack_gate iR iM eR eM y y1 ack hy1
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  have ackFacts := recovery_acked_gate iR iM eR eM _ d1 hd1
  have pre : CB y d1 := CB.of_keep ackFacts.credit (by unfold limBit; rw [ackFacts.mask])
  by_cases over : ack > y.incarnation.congestion.recover
  · simp only [over, ↓reduceIte] at h
    obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
    obtain ⟨endEst, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM d1 fin ack hfin
    obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM _ d h
    obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d h
    exact ⟨ackFacts.send, pre.trans (CB.of_keep rfl bit), fun notOver _ => absurd over notOver,
      iw.trans (congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) ackFacts.mask)⟩
  · simp only [over, ↓reduceIte] at h
    obtain rfl := (ok_inj h).symm
    refine ⟨ackFacts.send, pre, fun _ fast => ?_, congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) ackFacts.mask⟩
    have repaired := recovery_acked_timing iR iM eR eM _ _ hd1
    refine ⟨?_, feedback.post ⟨repaired.last, repaired.until_⟩ ackFacts.sent⟩
    refine FastAcked.of_recovery_acked iR iM eR eM ?_ ?_ ?_ ?_ ?_ hd1
    · rfl
    · exact hcnt
    · rfl
    · rfl
    · exact ackFacts.recovery.symm.trans fast

/-- `advance_una_cold`, the cold path of an ACK of new data: SND.NXT kept, the credit cleared
when its cold-mask invariant holds, and a partial ACK in fast recovery as `FastAcked`. -/
theorem advance_una_cold_gate (y d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM y una ack acked stamps ece = ok d) :
    d.send = y.send ∧ CB y d ∧
      (y.congestion.recovery = .Fast → ¬ y.congestion.recover.val < ack.val →
        d.congestion.recovery = .Fast → FastAcked y d ∧ RoundFeedback y d ack) ∧
      (LimitedMask y → d.send_cold.limited_credit = 0#u8) ∧ iwBit d = iwBit y := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  obtain ⟨c1, c2, c3, c4, c5, c6, cb1, clearTiming, clearClock⟩ := clear_limited_gate iR iM eR eM y cleared clearRun
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨o, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have k1 := sample_from_ack_keeps iR iM eR eM _ x1 stamps ack hx1
  have x1send : x1.send = y.send := k1.send.trans c1
  have x1resend : x1.incarnation.resend = y.incarnation.resend := k1.resend.trans c2
  have x1cong : TcpLayerCongestionHyStartOnly.HyStartOnly y.congestion x1.congestion :=
    c3 ▸ k1.cong
  have x1budget : x1.send_cold.ep_seg_budget = y.send_cold.ep_seg_budget := by
    rw [k1.cold]; exact c4
  have x1sent : x1.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent := by rw [k1.cold]; exact c5
  have x1partial : x1.send_cold.ep_partial = y.send_cold.ep_partial := by rw [k1.cold]; exact c6
  have cbx1 : CB cleared x1 :=
    CB.of_keep (by rw [k1.cold]) (by unfold limBit; rw [k1.mask])
  obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
  have hr : r1 = x1.incarnation.congestion.recovery ∧
      (wf = true ↔ x1.incarnation.congestion.recovery = .Fast) := by
    cases hx : x1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
  obtain ⟨hr1, hwf⟩ := hr
  subst hr1
  dsimp only at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have s3 : x3.send = x1.send ∧ x3.incarnation.resend = x1.incarnation.resend ∧
      x3.congestion = x1.congestion ∧ x3.cold_mask = x1.cold_mask ∧
      x3.send_cold.limited_credit = x1.send_cold.limited_credit ∧
      x3.send_cold.ep_seg_budget = x1.send_cold.ep_seg_budget ∧
      x3.send_cold.ep_partial = x1.send_cold.ep_partial ∧
      RoundFeedback x1 x3 ack := by
    split at hx3
    · have feedback := ep_round_ack_feedback iR iM eR eM x1 x3 ack hx3
      obtain ⟨cnt, rfl, _⟩ := ep_round_ack_gate iR iM eR eM _ x3 ack hx3
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, feedback⟩
    · rw [← ok_inj hx3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, Or.inl rfl⟩⟩
  obtain ⟨s3send, s3resend, s3cong, s3mask, s3credit, s3budget, s3partial, feedback⟩ := s3
  have s3sent := feedback.count
  have cbx3 : CB x1 x3 := CB.of_keep s3credit (by unfold limBit; rw [s3mask])
  obtain ⟨x4, hx4, h⟩ := bind_ok_inv h
  have s4 : x4.send = x3.send ∧ CB x3 x4 ∧
      (wf = true → ¬ x1.incarnation.congestion.recover.val < ack.val →
        x4.congestion.recovery = .Fast →
        ∃ y4 : conn.Conn B E, y4.send_cold = x3.send_cold ∧
          y4.incarnation.resend = x3.incarnation.resend ∧
          y4.congestion.recovery = .Fast ∧ arrive.Conn.recovery_acked iR iM eR eM y4 = ok x4) ∧
      x4.cold_mask = x3.cold_mask := by
    cases ece <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
    · obtain ⟨x5', hx5', hx4⟩ := bind_ok_inv hx4
      have k5 : x5'.send = x3.send ∧ x5'.incarnation.resend = x3.incarnation.resend ∧
          x5'.send_cold = x3.send_cold ∧ x5'.cold_mask = x3.cold_mask := by
        split at hx5'
        · obtain ⟨_, _, hx5'⟩ := bind_ok_inv hx5'
          rw [← ok_inj hx5']; exact ⟨rfl, rfl, rfl, rfl⟩
        · exact advance_una_cubic_keeps iR iM eR eM _ _ _ _ _ hx5'
      cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨k5.1, CB.of_keep (by rw [k5.2.2.1]) (by unfold limBit; rw [k5.2.2.2]),
          (fun e => by cases e), k5.2.2.2⟩
      · have ackFacts := recovery_acked_gate iR iM eR eM _ _ hx4
        exact ⟨ackFacts.send.trans k5.1, CB.of_keep (by rw [ackFacts.credit, k5.2.2.1]) (by unfold limBit; rw [ackFacts.mask, k5.2.2.2]),
          fun _ _ fast => ⟨x5', k5.2.2.1, k5.2.1, ackFacts.recovery.symm.trans fast, hx4⟩, ackFacts.mask.trans k5.2.2.2⟩
    · cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨rfl, CB.of_keep rfl rfl, (fun e => by cases e), rfl⟩
      · by_cases over : ack > x1.incarnation.congestion.recover
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          rw [← ok_inj hx4]
          exact ⟨rfl, CB.of_keep rfl rfl, fun _ notOver _ => absurd over notOver, rfl⟩
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          have ackFacts := recovery_acked_gate iR iM eR eM _ _ hx4
          exact ⟨ackFacts.send, CB.of_keep ackFacts.credit (by unfold limBit; rw [ackFacts.mask]),
            fun _ _ fast => by refine ⟨_, ?_, ?_, ackFacts.recovery.symm.trans fast, hx4⟩ <;> rfl, ackFacts.mask⟩
  obtain ⟨s4send, cbx4, s4fast, s4mask⟩ := s4
  obtain ⟨x5, hx5, h⟩ := bind_ok_inv h
  have s5 : x5.send = x4.send ∧ CB x4 x5 ∧ x5.congestion.recovery = x4.congestion.recovery ∧
      (¬ (wf = true ∧ x1.incarnation.congestion.recover.val < ack.val) →
        x5.send_cold.ep_seg_budget = x4.send_cold.ep_seg_budget ∧
        x5.send_cold.ep_seg_sent = x4.send_cold.ep_seg_sent ∧
        x5.send_cold.ep_partial = x4.send_cold.ep_partial ∧
        x5.incarnation.resend = x4.incarnation.resend ∧
        x5.congestion.repair = x4.congestion.repair ∧ RoundTiming x4 x5) ∧ x5.cold_mask = x4.cold_mask := by
    split at hx5 <;> rename_i fin
    · obtain ⟨endEst, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x4 x5 ack hx5
      refine ⟨rfl, CB.of_keep rfl rfl, rfl, fun nf => absurd ?_ nf, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fin
      exact ⟨fin.1, fin.2⟩
    · obtain ⟨_, _, hx5⟩ := bind_ok_inv hx5
      rw [← ok_inj hx5]
      exact ⟨rfl, CB.of_keep rfl rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩, rfl⟩
  obtain ⟨s5send, cbx5, s5rec, s5keep, s5mask⟩ := s5
  obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM x5 d h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM x5 d h
  have remaining : CB cleared { x5 with incarnation.cold_mask := m } :=
    cbx1.trans (cbx3.trans (cbx4.trans (cbx5.trans (CB.of_keep rfl bit))))
  refine ⟨s5send.trans (s4send.trans (s3send.trans x1send)), cb1.trans remaining,
    fun fast notOver dfast => ?_,
    fun mask => remaining.zero (clear_limited_zero iR iM eR eM y cleared mask clearRun),
    iw.trans ?_⟩
  swap
  ·
    change x5.cold_mask.val &&& conn.COLD_IW.val = iwBit y
    rw [s5mask, s4mask, s3mask, k1.mask]
    exact clear_limited_iw iR iM eR eM y cleared clearRun
  have wft : wf = true := hwf.mpr ((congrArg congestion.Congestion.recovery x1cong).trans fast)
  have notOver1 : ¬ x1.incarnation.congestion.recover.val < ack.val := by
    have e := congrArg congestion.Congestion.recover x1cong
    intro o; exact notOver (by rw [← e]; exact o)
  obtain ⟨y4, y4cold, y4resend, y4fast, y4run⟩ :=
    s4fast wft notOver1 (s5rec.symm.trans dfast)
  have y4sent : y4.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent ∨
      y4.send_cold.ep_seg_sent = 0#u64 := by
    rw [y4cold]
    rcases s3sent with e | ⟨e, _⟩
    · rw [e, x1sent]; exact Or.inl rfl
    · exact Or.inr e
  have fa := FastAcked.of_recovery_acked iR iM eR eM (x := y)
    (by rw [y4cold, s3budget, x1budget]) y4sent
    (by rw [y4cold, s3partial, x1partial]) (by rw [y4resend, s3resend, x1resend]) y4fast y4run
  obtain ⟨k1', k2', k3', k4', k5', timing⟩ := s5keep (fun ⟨_, o⟩ => notOver1 o)
  have repairedTiming := recovery_acked_timing iR iM eR eM _ _ y4run
  have repairedCount := (recovery_acked_gate iR iM eR eM _ _ y4run).sent
  have sameTiming : RoundTiming x3 y4 := ⟨by rw [y4cold], by rw [y4cold]⟩
  have sameCount : y4.send_cold.ep_seg_sent = x3.send_cold.ep_seg_sent := by rw [y4cold]
  have sampleTiming : RoundTiming cleared x1 := ⟨k1.roundTiming.last, k1.roundTiming.until_⟩
  have checked := feedback.pre (clearTiming.trans sampleTiming) x1sent (k1.clock.trans clearClock)
  have repaired := checked.post (sameTiming.trans repairedTiming) (repairedCount.trans sameCount)
  exact ⟨fa.post k1' k2' k3' k4' k5', repaired.post ⟨timing.last, timing.until_⟩ k2'⟩

/-- `advance_una_inner`, an ACK of new data: SND.NXT moves up to the ACK, the credit is cleared
when its cold-mask invariant holds, and a partial ACK in fast recovery is `FastAcked`. -/
theorem advance_una_inner_gate (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    d.send.next = (if x.send.next < ack then ack else x.send.next) ∧ CB x d ∧
      (x.congestion.recovery = .Fast → ¬ x.congestion.recover.val < ack.val →
        d.congestion.recovery = .Fast → FastAcked x d ∧ RoundFeedback x d ack) ∧
      (LimitedMask x → d.send_cold.limited_credit = 0#u8) ∧
      (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit d = conn.COLD_IW.val) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨edge, edgeRun, h⟩ := bind_ok_inv h
  have edgeVal := TcpLayerScoreboard.add_ok _ _ _ edgeRun
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v : i2 = (if x.send.next < ack then ack else x.send.next) := by
    split at hi2 <;> rename_i c <;> rw [← ok_inj hi2] <;> simp only [c, ↓reduceIte]
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have sy : y.send.next = i2 ∧ y.incarnation.resend = x.incarnation.resend ∧
      y.send_cold = x.send_cold ∧ y.congestion = x.congestion ∧ y.now = x.now ∧ limBit y = limBit x ∧
      (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit y = conn.COLD_IW.val) := by
    split at hy
    · obtain ⟨a1, a2, a3, a4, a5, a6, iw⟩ := left_handshake_gate iR iM eR eM _ y _ _ hy
      exact ⟨by rw [a1], a2, a3, a4, a5, a6, fun _ initial => iw initial⟩
    · rename_i beyond
      rw [← ok_inj hy]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun advances initial => (beyond ?_).elim⟩
      change x.send.una.val ≤ edge.val
      have value : edge.val = x.send.iss.val + 1 := edgeVal
      omega
  obtain ⟨yn, yr, yc, ycg, yclock, yb, yIw⟩ := sy
  have cby : CB x y := CB.of_keep (by rw [yc]) yb
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have s1 : x1.send = y.send ∧ CB y x1 ∧
      (y.congestion.recovery = .Fast → ¬ y.congestion.recover.val < ack.val →
        x1.congestion.recovery = .Fast → FastAcked y x1 ∧ RoundFeedback y x1 ack) ∧
      (LimitedMask y → x1.send_cold.limited_credit = 0#u8) ∧ iwBit x1 = iwBit y := by
    split at hx1
    · exact advance_una_cold_gate iR iM eR eM y x1 _ ack _ stamps ece hx1
    · rename_i hot
      have maskZero : y.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
        by_contra nonzero
        exact hot (Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr nonzero)))
      have intersection : (conn.COLD_RX ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val =
          conn.COLD_LIMITED.val := by
        rewrite [conn.COLD_RX_eq, conn.COLD_LIMITED_eq]
        decide
      have nativeZero := congrArg UScalar.val maskZero
      rw [UScalar.val_and] at nativeZero
      have bitZero : limBit y = 0 := by
        unfold limBit conn.Conn.cold_mask
        rw [← intersection, ← Nat.and_assoc, nativeZero]
        exact Nat.zero_and _
      have creditZero (limited : LimitedMask y) : y.send_cold.limited_credit = 0#u8 := by
        by_contra owes
        exact limited owes bitZero
      obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have k2 := sample_from_ack_keeps iR iM eR eM y x2 stamps ack hx2
      obtain ⟨⟨r1, b⟩, hrb, hx1⟩ := bind_ok_inv hx1
      have hr : r1 = x2.incarnation.congestion.recovery ∧
          (b = true ↔ x2.incarnation.congestion.recovery = .Fast) := by
        cases hx : x2.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
      obtain ⟨hr1, hb⟩ := hr
      subst hr1
      simp only [uncurry_apply_pair] at hx1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]
        refine ⟨k2.send, k2.cb.trans (CB.of_keep rfl rfl), fun fast _ _ => ?_, k2.cb.zero ∘ creditZero, congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) k2.mask⟩
        exact absurd (hb.mpr ((congrArg congestion.Congestion.recovery k2.cong).trans fast)) (by simp)
      · obtain ⟨a1, a2, a3, aIw⟩ := recovery_ack_gate iR iM eR eM _ x1 _ ack hx1
        refine ⟨a1.trans k2.send, k2.cb.trans a2, fun _ notOver fast => ?_, (k2.cb.trans a2).zero ∘ creditZero,
          aIw.trans (congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) k2.mask)⟩
        have e := congrArg congestion.Congestion.recover k2.cong
        obtain ⟨ackedFast, feedback⟩ := a3 (fun o => notOver (by rw [← e]; exact o)) fast
        exact ⟨ackedFast.pre (by rw [k2.cold]) (by rw [k2.cold]) (by rw [k2.cold]) k2.resend,
          feedback.pre k2.roundTiming (by rw [k2.cold]) k2.clock⟩
  obtain ⟨s1send, cb1, s1fast, s1zero, s1Iw⟩ := s1
  have tail : GateFields x1 d := by
    split at h
    · split at h
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        refine GateFields.trans ?_
          (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
          exact {
            send := rfl, resend := rfl, mask := rfl, congestion := rfl,
            credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
            timing := { last := rfl, until_ := rfl } }
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            refine GateFields.trans ?_
              (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
              exact {
                send := rfl, resend := rfl, mask := rfl, congestion := rfl,
                credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
                timing := { last := rfl, until_ := rfl } }
          · rw [← ok_inj h]; exact {
            send := rfl, resend := rfl, mask := rfl, congestion := rfl,
            credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
            timing := { last := rfl, until_ := rfl } }
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          refine GateFields.trans ?_
            (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
            exact {
              send := rfl, resend := rfl, mask := rfl, congestion := rfl,
              credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
              timing := { last := rfl, until_ := rfl } }
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have k2 : GateFields x1 x2 := by
        split at hx2 <;> (try split at hx2) <;> (try split at hx2) <;> (try split at hx2) <;>
          first
          | (rw [← ok_inj hx2]; exact {
            send := rfl, resend := rfl, mask := rfl, congestion := rfl,
            credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
            timing := { last := rfl, until_ := rfl } })
          | (refine GateFields.trans ?_ (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields
             exact {
               send := rfl, resend := rfl, mask := rfl, congestion := rfl,
               credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
               timing := { last := rfl, until_ := rfl } })
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact GateFields.trans k2 {
        send := rfl, resend := rfl, mask := rfl, congestion := rfl,
        credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
        timing := { last := rfl, until_ := rfl } })
  refine ⟨?_, cby.trans (cb1.trans (CB.of_keep tail.credit (by unfold limBit; rw [tail.mask]))),
    fun fast notOver dfast => ?_, fun limited => tail.credit.trans (s1zero (cby.limited limited)),
    fun advances initial => ?_⟩
  · rw [tail.send, s1send, yn, hi2v]
  · have yfast : y.congestion.recovery = .Fast := (congrArg congestion.Congestion.recovery ycg).trans fast
    have ynot : ¬ y.congestion.recover.val < ack.val := by
      have e := congrArg congestion.Congestion.recover ycg
      intro o; exact notOver (by rw [← e]; exact o)
    have x1fast : x1.congestion.recovery = .Fast := by rw [← tail.congestion]; exact dfast
    obtain ⟨ackedFast, feedback⟩ := s1fast yfast ynot x1fast
    exact ⟨(ackedFast.post tail.budget tail.sent tail.partial_ack tail.resend (by rw [tail.congestion])).pre (by rw [yc]) (by rw [yc]) (by rw [yc]) yr,
      (feedback.post tail.timing tail.sent).pre ⟨by rw [yc], by rw [yc]⟩ (by rw [yc]) yclock⟩
  · change d.cold_mask.val &&& conn.COLD_IW.val = conn.COLD_IW.val
    rw [tail.mask]
    exact s1Iw.trans (yIw advances initial)

/-- `enter_sack_recovery` (RFC 6675 section 5): SND.NXT kept, the credit in step with its bit,
and a new fast recovery `Entered` (the credit cleared by `clear_limited_transmit`). -/
theorem enter_sack_gate (x d : conn.Conn B E) (ece adv : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv = ok d) :
    d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → LimitedMask x →
        Entered d) := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (b = true ↔ x.incarnation.congestion.recovery = .None) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
  obtain ⟨hr1, hb⟩ := hr
  subst hr1
  have same : d = x → d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → LimitedMask x →
        Entered d) := fun e => by
    subst e; exact ⟨rfl, id, fun nf f => absurd f nf⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact same (ok_inj h).symm
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · exact same (ok_inj h).symm
  split at h
  · exact same (ok_inj h).symm
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  split at h
  · exact same (ok_inj h).symm
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  obtain ⟨flight, _, h⟩ := bind_ok_inv h
  obtain ⟨df, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨c, c1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c2, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  obtain ⟨d11, d12, d13, d14, -, -⟩ := cap_successive_loss_gate iR iM eR eM _ self1 _ _ _ h1
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.send = self1.send ∧ self2.send_cold = self1.send_cold ∧
      self2.cold_mask = self1.cold_mask := by
    split at h2
    · obtain ⟨_, _, h2⟩ := bind_ok_inv h2
      rw [← ok_inj h2]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj h2]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨self3, h3, h⟩ := bind_ok_inv h
  obtain ⟨c31, -, -, -, -, -, -, _, _⟩ := clear_limited_gate iR iM eR eM _ self3 h3
  obtain ⟨i2, _, h⟩ := bind_ok_inv h
  obtain ⟨self4, h4, h⟩ := bind_ok_inv h
  obtain ⟨d41, d42, d43, d44, d45, d46, d47, d48⟩ := init_budget_gate iR iM eR eM _ self4 _ _ _ h4
  obtain ⟨⟨e, b1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨es, _, h⟩ := bind_ok_inv h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d h
  have lim2 : LimitedMask x → LimitedMask self2 := fun hl => by
    refine hl.of_eq ?_ ?_
    · rw [k2.2.1, d13]
    · unfold limBit; rw [k2.2.2, d14]
  have zero3 : LimitedMask x → self3.send_cold.limited_credit = 0#u8 := fun hl =>
    clear_limited_zero iR iM eR eM _ self3 (lim2 hl) h3
  refine ⟨?_, fun hl => LimitedMask.of_zero ?_, fun _ _ hl => {
    first_owed := rfl, sent_zero := ?_, budget_positive := ?_,
    partial_unseen := ?_, credit_zero := ?_ }⟩
  · show self4.send.next = x.send.next
    rw [d41]
    show self3.send.next = x.send.next
    rw [c31, k2.1, d11]
  · show self4.send_cold.limited_credit = 0#u8
    rw [d45]; exact zero3 hl
  · exact d47
  · exact d46
  · exact d48
  · show self4.send_cold.limited_credit = 0#u8
    rw [d45]; exact zero3 hl

theorem SideKeep.of_refresh {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : SideKeep x d := by
  obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM x d h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM x d h
  exact {
    send_next := rfl, resend := rfl,
    send_cold := rfl, limited_bit := bit,
    congestion := rfl, initial_window_bit := iw }

theorem zwp_acked_gate (x d : conn.Conn B E)
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : SideKeep x d := by
  match (TcpEffect.zwp_acked_effect iR iM eR eM x d).mp h with
  | .beforeSyn (refresh := refresh) .. =>
    refine SideKeep.trans ?_ (SideKeep.of_refresh iR iM eR eM refresh)
    exact {
      send_next := rfl, resend := rfl,
      send_cold := rfl, limited_bit := rfl,
      congestion := rfl, initial_window_bit := rfl }
  | .afterSyn (refresh := refresh) .. =>
    refine SideKeep.trans ?_ (SideKeep.of_refresh iR iM eR eM refresh)
    exact {
      send_next := rfl, resend := rfl,
      send_cold := rfl, limited_bit := rfl,
      congestion := rfl, initial_window_bit := rfl }

theorem take_window_gate (x d : conn.Conn B E) (position una ack window : U64)
    (h : arrive.Conn.take_window iR iM eR eM x position una ack window = ok d) :
    SideKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have k := update_window_scaled_gate iR iM eR eM x y _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · refine k.trans (SideKeep.trans ?_ (zwp_acked_gate iR iM eR eM _ d h))
      exact {
        send_next := rfl, resend := rfl,
        send_cold := rfl, limited_bit := rfl,
        congestion := rfl, initial_window_bit := rfl }
    · rw [← ok_inj h]
      exact k.trans {
        send_next := rfl, resend := rfl,
        send_cold := rfl, limited_bit := rfl,
        congestion := rfl, initial_window_bit := rfl }
  · rw [← ok_inj h]; exact k

theorem handle_ece_gate (x d : conn.Conn B E)
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
      d.send_cold = x.send_cold ∧ limBit d = limBit x ∧ iwBit d = iwBit x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have k1 : x1.send.next = x.send.next ∧ x1.incarnation.resend = x.incarnation.resend ∧
          x1.send_cold = x.send_cold ∧ limBit x1 = limBit x ∧ iwBit x1 = iwBit x := by
        split at hx1
        · have kk := set_retransmit_keeps iR iM eR eM _ _ _ hx1
          exact ⟨by rw [kk.send], by rw [kk.resend], by rw [kk.cold],
            by unfold limBit; rw [kk.mask],
            congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) kk.mask⟩
        · rw [← ok_inj hx1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      have k := SideKeep.of_refresh iR iM eR eM h
      exact ⟨k.send_next.trans k1.1, k.resend.trans k1.2.1, k.send_cold.trans k1.2.2.1,
        k.limited_bit.trans k1.2.2.2.1, k.initial_window_bit.trans k1.2.2.2.2⟩
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      have k := SideKeep.of_refresh iR iM eR eM h
      exact ⟨k.send_next, k.resend, k.send_cold, k.limited_bit, k.initial_window_bit⟩

theorem ingest_gate (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (insp l : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len insp = ok (l, d)) :
    d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
      d.send_cold = { x.send_cold with ep_seg_sent := d.send_cold.ep_seg_sent } ∧
      (d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64) ∧
      limBit d = limBit x ∧ d.congestion = x.congestion ∧ iwBit d = iwBit x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, r, cov, lr⟩, hloop, h⟩ := bind_ok_inv h
  have hs : s = x.incarnation.send :=
    ingest_loop_send eR eM x.incarnation.send sack insp limit _ _ 0#usize x.sacked false false _
      rfl hloop
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r1, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r1 = x.incarnation.congestion.recovery := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> rfl
  subst hr
  simp only [uncurry_apply_pair] at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  obtain rfl := (Prod.mk.inj (ok_inj h)).2
  have k := SideKeep.of_refresh iR iM eR eM hy2
  have gy : y.send.next = x.send.next ∧ y.incarnation.resend = x.incarnation.resend ∧
      y.send_cold = { x.send_cold with ep_seg_sent := y.send_cold.ep_seg_sent } ∧
      (y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ y.send_cold.ep_seg_sent = 0#u64) ∧
      limBit y = limBit x ∧ y.congestion = x.congestion ∧ iwBit y = iwBit x := by
    split at hy
    · obtain ⟨cnt, rfl, hc⟩ := ep_round_check_gate iR iM eR eM _ y _ hy
      exact ⟨rfl, rfl, rfl, hc, rfl, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gy
  refine ⟨k.send_next.trans g1, k.resend.trans g2, ?_, by rw [k.send_cold]; exact g4, k.limited_bit.trans g5,
    k.congestion.trans g6, k.initial_window_bit.trans g7⟩
  rw [k.send_cold]; exact g3

/-- A `Go` outcome of `after_ack` changes only the state (FIN-WAIT-2, TIME-WAIT), the timers and
the flags around them. -/
structure AfterAckGo (r c2 : conn.Conn B E) : Prop where
  send : c2.send = r.send
  resend : c2.incarnation.resend = r.incarnation.resend
  send_cold : c2.send_cold = r.send_cold
  mask : c2.cold_mask = r.cold_mask
  congestion : c2.congestion = r.congestion
  agreed : c2.agreed = r.agreed
  state : c2.state = r.state ∨ c2.state = .FinWait2 ∨ c2.state = .TimeWait

theorem after_ack_go_gate (r c2 : conn.Conn B E)
    (h : arrive.Conn.after_ack iR iM eR eM r = ok (.Go, c2)) :
    AfterAckGo r c2 := by
  obtain ⟨step, c', run, normal, finished⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM r
  rw [h] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  by_cases fin : (match r.incarnation.send.fin with
      | .Sent at' => r.incarnation.send.una.val > at'.val | _ => false)
  · obtain ⟨w1, cl, la, other⟩ := finished fin
    by_cases s1 : r.incarnation.state = .FinWait1
    · obtain ⟨-, off, on⟩ := w1 s1
      cases hi : r.incarnation.idle
      · rw [off hi]
        exact {
          send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
          congestion := rfl, agreed := rfl, state := Or.inr (Or.inl rfl) }
      · obtain ⟨idl, w, e, -⟩ := on hi
        rw [e]
        exact {
          send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
          congestion := rfl, agreed := rfl, state := Or.inr (Or.inl rfl) }
    by_cases s2 : r.incarnation.state = .Closing
    · obtain ⟨-, tm, e, -⟩ := cl s2
      rw [e]
      exact {
        send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
        congestion := rfl, agreed := rfl, state := Or.inr (Or.inr rfl) }
    by_cases s3 : r.incarnation.state = .LastAck
    · exact absurd (la s3).1 (by intro e; cases e)
    · rw [(other s1 s2 s3).2]
      exact {
        send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
        congestion := rfl, agreed := rfl, state := Or.inl rfl }
  · rw [(normal fin).2]
    exact {
      send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
      congestion := rfl, agreed := rfl, state := Or.inl rfl }

end Steps
end TcpLayerTopAckStageGate
