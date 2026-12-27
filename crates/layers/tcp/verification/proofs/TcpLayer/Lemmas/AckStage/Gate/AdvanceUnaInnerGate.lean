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
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Lemmas.AckStage.Gate.Limited
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Effect.Arrive.EnterSackRecovery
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
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Congestion.HyStartOnly
import TcpLayer.Effect.Arrive.HoldEnd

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
      (x.congestion.recovery = .Fast → x.congestion.recover.val + 1 ≤ x.send.max.val →
        ¬ x.congestion.recover.val < ack.val →
        d.congestion.recovery = .Fast → FastAcked x d ∧ RoundFeedback x d ack) ∧
      (LimitedMask x → d.send_cold.limited_credit = 0#u8) ∧
      (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit d = conn.COLD_IW.val) := by
  have finish {issNext acked : U64} {sendBuf : ring.Ring B}
      {flight : Bool × flight.Flight E} {y x1 : conn.Conn B E}
      (edgeRun : x.incarnation.send.iss + 1#u64 = ok issNext)
      (edge : TcpEffect.AdvanceUnaHandshake iR iM eR eM
        (TcpEffect.advanceUnaFlight x flight) issNext ack sendBuf y)
      (congStep : TcpEffect.AdvanceUnaCongestion iR iM eR eM x y ack acked stamps ece x1)
      (tail : GateFields x1 d ack) :
      d.send.next = (if x.send.next < ack then ack else x.send.next) ∧ CB x d ∧
        (x.congestion.recovery = .Fast → x.congestion.recover.val + 1 ≤ x.send.max.val →
          ¬ x.congestion.recover.val < ack.val →
          d.congestion.recovery = .Fast → FastAcked x d ∧ RoundFeedback x d ack) ∧
        (LimitedMask x → d.send_cold.limited_credit = 0#u8) ∧
        (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit d = conn.COLD_IW.val) := by
    have sy : y.send.next = (if x.send.next < ack then ack else x.send.next) ∧
        y.send.max = x.send.max ∧ y.incarnation.resend = x.incarnation.resend ∧ y.send_cold = x.send_cold ∧
        y.congestion = x.congestion ∧ y.now = x.now ∧ limBit y = limBit x ∧
        (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit y = conn.COLD_IW.val) := by
      match edge with
      | .left_edge (edge_ok := run) .. =>
        obtain ⟨send, resend, cold, congestion, clock, bit, iw⟩ :=
          left_handshake_gate iR iM eR eM _ y _ _ run
        exact ⟨by rw [send]; rfl, by rw [send]; rfl, resend, cold, congestion, clock, bit, fun _ initial => iw initial⟩
      | .past_edge (gt_iss_next := beyond) .. =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun advances initial => ?_⟩
        have value : issNext.val = x.send.iss.val + 1 :=
          TcpLayerScoreboard.add_ok _ _ _ edgeRun
        change issNext.val < x.send.una.val at beyond
        omega
    obtain ⟨yn, ym, yr, yc, ycg, yclock, yb, yIw⟩ := sy
    have cby : CB x y := CB.of_keep (by rw [yc]) yb
    have creditZero (maskZero : y.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
        (limited : LimitedMask y) : y.send_cold.limited_credit = 0#u8 := by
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
      by_contra owes
      exact limited owes bitZero
    have congestionFields {next : conn.Conn B E}
        (step : TcpEffect.AdvanceUnaCongestion iR iM eR eM x y ack acked stamps ece next) :
        next.send = y.send ∧ CB y next ∧
        (y.congestion.recovery = .Fast → ¬ y.congestion.recover.val < ack.val →
          next.congestion.recovery = .Fast → FastAcked y next ∧ RoundFeedback y next ack) ∧
        (LimitedMask y → next.send_cold.limited_credit = 0#u8) ∧ iwBit next = iwBit y := by
      cases step with
      | cold _ run =>
        exact advance_una_cold_gate iR iM eR eM y _ _ ack _ stamps ece run
      | open_ack maskZero _ sample notFast openRun =>
        have kept := sample_from_ack_keeps iR iM eR eM y _ stamps ack sample
        refine ⟨kept.send, kept.cb.trans (CB.of_keep rfl rfl), fun fast _ _ => ?_,
          kept.cb.zero ∘ creditZero maskZero, congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) kept.mask⟩
        exact (notFast ((congrArg congestion.Congestion.recovery kept.cong).trans fast)).elim
      | fast maskZero _ sample _ run =>
        have kept := sample_from_ack_keeps iR iM eR eM y _ stamps ack sample
        obtain ⟨send, credit, keptFast, iw⟩ := recovery_ack_gate iR iM eR eM _ _ _ ack run
        refine ⟨send.trans kept.send, kept.cb.trans credit, fun _ notOver fast => ?_,
          (kept.cb.trans credit).zero ∘ creditZero maskZero,
          iw.trans (congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) kept.mask)⟩
        have recover := congrArg congestion.Congestion.recover kept.cong
        obtain ⟨ackedFast, feedback⟩ := keptFast (fun passed => notOver (by rw [← recover]; exact passed)) fast
        exact ⟨ackedFast.pre (by rw [kept.cold]) (by rw [kept.cold]) (by rw [kept.cold]) kept.resend,
          feedback.pre kept.roundTiming (by rw [kept.cold]) kept.clock⟩
    obtain ⟨s1send, cb1, s1fast, s1zero, s1Iw⟩ := congestionFields congStep
    refine ⟨?_, cby.trans (cb1.trans (CB.of_keep tail.credit (by unfold limBit; rw [tail.mask]))),
      fun fast recoverMax notOver dfast => ?_, fun limited => tail.credit.trans (s1zero (cby.limited limited)),
      fun advances initial => ?_⟩
    · rw [tail.send, s1send, yn]
    · have yfast : y.congestion.recovery = .Fast := (congrArg congestion.Congestion.recovery ycg).trans fast
      have ynot : ¬ y.congestion.recover.val < ack.val := by
        have e := congrArg congestion.Congestion.recover ycg
        intro o; exact notOver (by rw [← e]; exact o)
      have x1fast : x1.congestion.recovery = .Fast := by rw [← tail.congestion]; exact dfast
      obtain ⟨ackedFast, feedback⟩ := s1fast yfast ynot x1fast
      -- An ACK of everything sent ends fast recovery, as the recovery point is below SND.MAX.
      have kept : d.incarnation.resend = x1.incarnation.resend := by
        have below : ¬ x1.send.max.val ≤ ack.val := by
          intro reached
          rw [s1send, ym] at reached
          exact absurd (by omega) notOver
        simp only [tail.resend, below, ↓reduceIte]
      exact ⟨(ackedFast.post tail.budget tail.sent tail.partial_ack kept (by rw [tail.congestion])).pre (by rw [yc]) (by rw [yc]) (by rw [yc]) yr,
        (feedback.post tail.timing tail.sent).pre ⟨by rw [yc], by rw [yc]⟩ (by rw [yc]) yclock⟩
    · change d.cold_mask.val &&& conn.COLD_IW.val = conn.COLD_IW.val
      rw [tail.mask]
      exact s1Iw.trans (yIw advances initial)
  match TcpEffect.advance_una_inner_to_run iR iM eR eM h with
  | .all_acked (self2 := row) (iss_next_ok := edgeRun)
      (edge_step := edge) (cong_step := cong) (reached_max := reached) (timer_step := timer) .. =>
    refine finish edgeRun edge cong ?_
    have before : GateFields row (TcpEffect.advanceUnaAllAcked row) ack :=
      ⟨rfl, by simp only [show row.send.max.val ≤ ack.val from reached, ↓reduceIte]; rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
    match timer with
    | .set (self3 := timed) (set_ok := run) .. =>
      have flipChanged : Keeps timed { timed with changed := true } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact before.keeps ((set_retransmit_keeps iR iM eR eM _ _ _ run).trans flipChanged)
  | .in_flight (self2 := row) (iss_next_ok := edgeRun)
      (edge_step := edge) (cong_step := cong) (below_max := below) (timer_step := timer) .. =>
    refine finish edgeRun edge cong ?_
    have before : Keeps row (TcpEffect.advanceUnaInFlight row) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    match timer with
    | .set (self3 := timed) (set_ok := run) .. =>
      have flipChanged : Keeps timed { timed with changed := true } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact (before.trans ((set_retransmit_keeps iR iM eR eM _ _ _ run).trans flipChanged)).fields below

/-- The counting step of `enter_sack_recovery` keeps the credit in step with its bit. -/
theorem enter_sack_dup_gate {x r : conn.Conn B E} {ece newSack : Bool}
    (step : TcpEffect.EnterSackDupStep iR iM eR eM x ece newSack r) :
    r.send = x.send ∧ r.congestion = x.congestion ∧ (LimitedMask x → LimitedMask r) ∧
      iwBit r = iwBit x := by
  cases step with
  | counted _ _ _ _ refreshed =>
    obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM _ _ refreshed
    obtain ⟨_, rfl, bit⟩ := refresh_gate iR iM eR eM _ _ refreshed
    obtain ⟨_, _, row⟩ := TcpEffect.enterSackDupRow_writes x ece
    exact ⟨by rw [row], by rw [row], fun h => (h.counted ece).of_eq rfl bit,
      iw.trans (TcpEffect.enterSackDupRow_mask x ece limited_iw_apart)⟩
  | unseen => exact ⟨rfl, rfl, fun _ => .of_zero rfl, rfl⟩
  | keep _ => exact ⟨rfl, rfl, id, rfl⟩

/-- `enter_sack_recovery` (RFC 6675 section 5): SND.NXT kept, the credit in step with its bit,
and a new fast recovery `Entered` (the credit cleared by `clear_limited_transmit`). -/
theorem enter_sack_gate (x d : conn.Conn B E) (ece adv newSack : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv newSack = ok d) :
    d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → LimitedMask x →
        Entered d) := by
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM h with
  | inRecovery _ dupStep | beforeRecover _ dupStep _ _ =>
    obtain ⟨hs, hc, lim, -⟩ := enter_sack_dup_gate iR iM eR eM dupStep
    exact ⟨congrArg conn.Sending.next hs, lim, fun nf f => absurd (by rw [hc] at f; exact f) nf⟩
  | noFlight _ _ _ _ => exact ⟨rfl, id, fun nf f => absurd f nf⟩
  | noLostEdge _ dupStep _ _ _ _ _ _ =>
    obtain ⟨hs, hc, lim, -⟩ := enter_sack_dup_gate iR iM eR eM dupStep
    exact ⟨congrArg conn.Sending.next hs, lim, fun nf f => absurd (by rw [hc] at f; exact f) nf⟩
  | @entered _ _ _ _ _ _ _ self1 self2 self4 self5 _ _ dupStep _ _ _ _ _ _ _ _ capRun clearRun _ budgetRun refreshRun =>
    obtain ⟨hs, _, lim, -⟩ := enter_sack_dup_gate iR iM eR eM dupStep
    obtain ⟨d11, d12, d13, d14, -, -⟩ := cap_successive_loss_gate iR iM eR eM _ self2 _ _ _ capRun
    obtain ⟨c31, -, -, -, -, -, -, _, _⟩ := clear_limited_gate iR iM eR eM _ self4 clearRun
    obtain ⟨d41, d42, d43, d44, d45, d46, d47, d48⟩ := init_budget_gate iR iM eR eM _ self5 _ _ _ budgetRun
    obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d refreshRun
    have k2 : (TcpEffect.enterSackCapCwnd self1 self2 ece).send = self2.send ∧
        (TcpEffect.enterSackCapCwnd self1 self2 ece).send_cold = self2.send_cold ∧
        (TcpEffect.enterSackCapCwnd self1 self2 ece).cold_mask = self2.cold_mask := by
      cases ece <;> exact ⟨rfl, rfl, rfl⟩
    have lim2 : LimitedMask x → LimitedMask (TcpEffect.enterSackCapCwnd self1 self2 ece) := fun hl =>
      (lim hl).of_eq (by rw [k2.2.1, d13]; rfl) (by unfold limBit; rw [k2.2.2, d14]; rfl)
    have zero3 : LimitedMask x → self4.send_cold.limited_credit = 0#u8 := fun hl =>
      clear_limited_zero iR iM eR eM _ self4 (lim2 hl) clearRun
    refine ⟨?_, fun hl => LimitedMask.of_zero ?_, fun _ _ hl => {
      first_owed := rfl, sent_zero := ?_, budget_positive := ?_,
      partial_unseen := ?_, credit_zero := ?_ }⟩
    · show self5.send.next = x.send.next
      rw [d41]
      show self4.send.next = x.send.next
      rw [c31, k2.1, d11]
      exact congrArg conn.Sending.next hs
    · show self5.send_cold.limited_credit = 0#u8
      rw [d45]; exact zero3 hl
    · exact d47
    · exact d46
    · exact d48
    · show self5.send_cold.limited_credit = 0#u8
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
  obtain @⟨taken, window, rfl⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp h
  have last : SideKeep taken (TcpEffect.waitedRow (TcpEffect.closedSince x taken)) := {
      send_next := rfl, resend := rfl,
      send_cold := rfl, limited_bit := rfl,
      congestion := rfl, initial_window_bit := rfl }
  refine SideKeep.trans ?_ last
  cases window with
  | matched update => exact record_window_gate iR iM eR eM x _ _ _ _ update
  | shrunk_zero update _ _ _ zwp =>
    refine (record_window_gate iR iM eR eM x _ _ _ _ update).trans
      (SideKeep.trans ?_ (zwp_acked_gate iR iM eR eM _ _ zwp))
    exact {
        send_next := rfl, resend := rfl,
        send_cold := rfl, limited_bit := rfl,
        congestion := rfl, initial_window_bit := rfl }
  | shrunk_nonzero update =>
    exact (record_window_gate iR iM eR eM x _ _ _ _ update).trans {
        send_next := rfl, resend := rfl,
        send_cold := rfl, limited_bit := rfl,
        congestion := rfl, initial_window_bit := rfl }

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
    · simp only [TcpEffect.hold_for_rto_eq, bind_ok, uncurry_apply_pair] at h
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
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (insp : Bool) (newUna : U64) (l : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len insp newUna = ok (l, d)) :
    d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
      d.send_cold = { x.send_cold with ep_seg_sent := d.send_cold.ep_seg_sent } ∧
      (d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64) ∧
      limBit d = limBit x ∧ d.congestion = x.congestion ∧ iwBit d = iwBit x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, r, cov, lr⟩, hloop, h⟩ := bind_ok_inv h
  have hs : s = x.incarnation.send :=
    ingest_loop_send eR eM x.incarnation.send sack insp newUna limit _ _ 0#usize x.sacked false false _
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
  board : c2.sacked = r.sacked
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
      cases hi : r.incarnation.idle <;>
        first
        | rw [off hi]
        | obtain ⟨_, _, result, -⟩ := on hi
          rw [result]
      all_goals
        unfold TcpEffect.armedFinWait2
        split <;> exact {
          send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
          congestion := rfl, agreed := rfl, board := rfl, state := Or.inr (Or.inl rfl) }
    by_cases s2 : r.incarnation.state = .Closing
    · obtain ⟨-, tm, e, -⟩ := cl s2
      rw [e]
      exact {
        send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
        congestion := rfl, agreed := rfl, board := rfl, state := Or.inr (Or.inr rfl) }
    by_cases s3 : r.incarnation.state = .LastAck
    · exact absurd (la s3).1 (by intro e; cases e)
    · rw [(other s1 s2 s3).2]
      exact {
        send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
        congestion := rfl, agreed := rfl, board := rfl, state := Or.inl rfl }
  · rw [(normal fin).2]
    exact {
      send := rfl, resend := rfl, send_cold := rfl, mask := rfl,
      congestion := rfl, agreed := rfl, board := rfl, state := Or.inl rfl }

end Steps
end TcpLayerTopAckStageGate
