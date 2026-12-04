import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickBodyBurstLe
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

/-! ## 1. `retransmission_allowed` preserves `rowBurstLe` unconditionally -/

theorem retransmission_allowed_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (row row' : conn.Conn B E) (flags : U8) (b : Bool)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (b, row')) :
    rowBurstLe clk row row' := by
  obtain ⟨allow, row1, hspec, hfalse, htrue⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM row flags now
  rw [hspec] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases allow with
  | false =>
    obtain ⟨_, hr1⟩ := hfalse rfl
    rw [hr1]
    refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
    unfold rowSendProgress resendRank
    have hs : synUnsentBit { row with incarnation.resend := conn.Resend.No } = synUnsentBit row := rfl
    rw [hs]
    cases hr : row.incarnation.resend <;> simp only [hr] <;> omega
  | true =>
    rw [(htrue rfl).1]
    exact rowBurstLe_refl clk row

theorem plan_row_burst_and_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    rowBurstLe clk row row' ∧ rowMssBudget row' = rowMssBudget row := by
  unfold plan_row at h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : rowBurstLe clk row row1 ∧ rowMssBudget row1 = rowMssBudget row := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact ⟨rowBurstLe_refl clk row, rfl⟩
    | true =>
      simp only [↓reduceIte] at hrow1
      have hsyn1 : synUnsentBit row = 1 := by
        unfold user.Conn.syn_unsent at hbsyn
        unfold synUnsentBit
        cases hi : row.incarnation.isn with
        | Seated => simp [hi] at hbsyn
        | Due =>
          simp only [hi, bind_ok, ↓reduceIte] at hbsyn
          cases hst : row.incarnation.state <;> simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte] at hbsyn ⊢
          · exact absurd (ok_inj hbsyn) (by decide)
          · exact absurd (ok_inj hbsyn) (by decide)
          · have hm : row.incarnation.send.max = row.incarnation.send.iss := by simpa using ok_inj hbsyn
            simp [hm]
          · have hm : row.incarnation.send.max = row.incarnation.send.iss := by simpa using ok_inj hbsyn
            simp [hm]
          all_goals exact absurd (ok_inj hbsyn) (by decide)
      unfold seat_syn_iss at hrow1
      obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨iss1, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨_, hrow1, stamp⟩ := bind_ok_inv hrow1
      unfold user.Conn.seat_iss at hrow1
      simp only [lift, bind_ok] at hrow1
      obtain ⟨start, _, hrow1⟩ := bind_ok_inv hrow1
      have hseat_f : row1.incarnation.state = row.incarnation.state ∧ row1.reopen = row.reopen ∧
          row1.incarnation.tw_at_far = row.incarnation.tw_at_far ∧
          row1.incarnation.probe_answered = row.incarnation.probe_answered ∧ row1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          row1.incarnation.timers = row.incarnation.timers ∧ row1.reset = row.reset ∧
          row1.incarnation.isn = conn.Isn.Seated ∧ rowMssBudget row1 = rowMssBudget row := by
        rw [← ok_inj stamp]
        split at hrow1
        · obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
          obtain rfl := ok_inj hrow1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain rfl := ok_inj hrow1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨state, reopen, far, probe, cold, timers, reset, seated, mss⟩ := hseat_f
      have hpa_eq : probeAnsBit row1 = probeAnsBit row := by
        unfold probeAnsBit
        rw [reopen, probe]
      have htc_eq : tickingCount clk row1 = tickingCount clk row := by
        unfold tickingCount
        rw [cold, state, far, timers]
      have hrst_eq : resetBit row1 = resetBit row := by
        unfold resetBit
        rw [reset]
      have hsyn2 : synUnsentBit row1 = 0 := by
        unfold synUnsentBit
        simp [seated]
      exact ⟨Or.inr ⟨hpa_eq, Or.inr ⟨htc_eq, Or.inr ⟨hrst_eq,
        Nat.le_of_lt (rowSendProgress_lt_of_syn_drop row _ (by rw [hsyn1, hsyn2]; exact Nat.zero_lt_one))⟩⟩⟩, mss⟩
  obtain ⟨h1_le, h1_mss⟩ := h1
  obtain ⟨pl, _, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := row1
      have planned_eq : planned = row1 := rfl
      rw [← planned_eq] at h
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := row1
        have planned_eq : planned = row1 := rfl
        rw [← planned_eq] at h
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have restartFrame : rowBurstLe clk row1 planned ∧ rowMssBudget planned = rowMssBudget row1 := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, -, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, -, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, -, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact ⟨rowBurstLe_refl clk row1, rfl⟩
        have h1_le := rowBurstLe_trans h1_le restartFrame.1
        have h1_mss := restartFrame.2.trans h1_mss
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at h
        case' pos =>
          rw [ite_eq_left retry] at h
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨h1_le, h1_mss⟩
    all_goals
      by_cases hret : p.seq < planned.incarnation.send.max
      · simp only [hret, ↓reduceIte, lift, bind_ok] at h
        by_cases htxt : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨⟨allow, row2⟩, hchk, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          have h2_le : rowBurstLe clk row row2 :=
            rowBurstLe_trans h1_le
              (retransmission_allowed_burst_le iR iM eR eM clk now planned row2 p.flags allow hchk)
          have h2_mss : rowMssBudget row2 = rowMssBudget row := by
            obtain ⟨_, _, result, denied, allowed⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned p.flags now
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hchk.symm.trans result))
            cases allow
            · rw [(denied rfl).2]
              exact h1_mss
            · rw [(allowed rfl).1]
              exact h1_mss
          cases allow with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨i2, _, h⟩ := bind_ok_inv h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2_le, h2_mss⟩
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2_le, h2_mss⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            have timerFields := denied_persist_timers row2.incarnation.timers timers reached settled
            have tailLe (owes : Bool) (at_ : U64) : rowBurstLe clk row2
                { row2 with owes := owes, now := at_, incarnation.timers := timers } := by
              rcases timerFields with rfl | ⟨_, rfl⟩ <;> exact rowBurstLe_refl clk row2
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨rowBurstLe_trans h2_le (tailLe false row2.now), h2_mss⟩
            | some plan =>
              obtain ⟨at_, _, h⟩ := bind_ok_inv h
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact ⟨rowBurstLe_trans h2_le (tailLe row2.owes at_), h2_mss⟩
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨i2, _, h⟩ := bind_ok_inv h
          obtain ⟨o, _, h⟩ := bind_ok_inv h
          cases o with
          | none =>
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1_le, h1_mss⟩
          | some b1 =>
            simp only [lift, bind_ok] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1_le, h1_mss⟩
      · simp only [hret, ↓reduceIte] at h
        obtain ⟨i, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1_le, h1_mss⟩
        | some b1 =>
          simp only [lift, bind_ok] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1_le, h1_mss⟩
  | Held =>
    obtain ⟨row2, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    obtain ⟨e4, e3, e2, e1, mss⟩ := hold_burst_eq iR iM eR eM clk now { row1 with owes := false } row2 hhold
    exact ⟨rowBurstLe_trans h1_le (Or.inr ⟨e4, Or.inr ⟨e3, Or.inr ⟨e2, le_of_eq e1⟩⟩⟩),
      mss.trans h1_mss⟩
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact ⟨h1_le, h1_mss⟩

theorem plan_row_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    rowBurstLe clk row row' :=
  (plan_row_burst_and_mss iR iM eR eM clk now key row row' built built' res h).1

theorem arm_idle_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    ArmIdleFields row row' := by
  obtain ⟨state, cold, reopen, probe, reset, isn, send, resend, sendCold, keepAlive, ack,
    tw, retry, ackDeadline, keepAliveDeadline, userDeadline, idleDeadline, rtt, config⟩ :=
    arm_idle_spec_with_far iR iM eR eM row row' h
  exact ⟨state, cold, reopen.1, probe, reset, isn, send, resend, sendCold, keepAlive, ack,
    tw, retry, ackDeadline, keepAliveDeadline, userDeadline, idleDeadline, rtt, config⟩

/-- `close_row` never raises a row's burst: the closed row ticks nothing, keeps its reset,
and owes neither a SYN, a keep-alive nor an ACK. -/
theorem close_row_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk : U64) (row row' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM row = ok row') :
    rowBurstLe clk row row' := by
  obtain ⟨hpa, htc, hrb, _, hst, _⟩ := close_row_ticking_zero iR iM eR eM clk row row' h
  have hsp : rowSendProgress row' ≤ rowSendProgress row := by
    obtain ⟨rs, row1, _, hcl, hrow1, _⟩ := TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM row
    rw [hcl] at h; obtain rfl := ok_inj h
    have h1 : synUnsentBit row1 = 0 := by unfold synUnsentBit; rw [hst]; cases row1.incarnation.isn <;> rfl
    have h2 : row1.incarnation.send.next = row.incarnation.send.next := by rw [hrow1]
    have h3 : resendRank row1 = resendRank row := by unfold resendRank; rw [hrow1]
    have h4 : row1.incarnation.keep_alive_owed = conn.KeepAlive.No := by rw [hrow1]
    have h5 : row1.incarnation.ack_owed = false := by rw [hrow1]
    have hgen : ∀ a b c d e f : Nat, 0 * a + b + c + 0 + 0 ≤ d + b + c + e + f := by intros; omega
    unfold rowSendProgress
    rw [h1, h2, h3, h4, h5]
    exact hgen _ _ _ _ _ _
  unfold rowBurstLe
  rcases Nat.lt_or_eq_of_le hpa with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [htc]
    rcases Nat.eq_zero_or_pos (tickingCount clk row) with h0 | hpos
    · exact Or.inr ⟨h0.symm, Or.inr ⟨hrb, hsp⟩⟩
    · exact Or.inl hpos

theorem tick_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    rowBurstLe now row row' := by
  unfold output.Conn.tick at h
  obtain ⟨i_now, _, h⟩ := bind_ok_inv h
  obtain ⟨tw_due, htw, h⟩ := bind_ok_inv h
  have htw_iff : tw_due = true ↔ row.incarnation.state = .TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    unfold conn.Conn.time_wait_due at htw
    cases hst : row.incarnation.state <;> simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte] at htw
    all_goals try (obtain rfl := ok_inj htw; simp [hst])
    obtain ⟨b1, hb1, htw⟩ := bind_ok_inv htw
    have hb1_iff := reached_iff row.incarnation.timers.time_wait now b1 hb1
    cases b1 with
    | true =>
      simp only [↓reduceIte] at htw; obtain rfl := ok_inj htw
      simp [hb1_iff.1 rfl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htw; obtain rfl := ok_inj htw
      have hnb : ¬ (row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) :=
        fun h1 => by have := hb1_iff.2 h1; cases this
      simp [hnb]
  obtain ⟨bw, _, h⟩ := bind_ok_inv h
  cases bw with
  | true =>
    simp only [↓reduceIte] at h
    exact tick_body_burst_le iR iM eR eM now i_now row row' tw_due hnodef hka_le hidle hcfg hbnd hmin hcap htw_iff h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases tw_due with
    | true =>
      simp only [↓reduceIte] at h
      exact tick_body_burst_le iR iM eR eM now i_now row row' true hnodef hka_le hidle hcfg hbnd hmin hcap htw_iff h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := ok_inj h
      exact rowBurstLe_refl now row

local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- `tick_if_not_deferred` on a deferred row leaves it and reports nothing. -/
theorem tick_if_not_deferred_deferred {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool × Bool)
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    res = (false, false, false) ∧ row' = row := by
  have hval : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  have hne_u8 : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED != 0#u8) = true := by
    rw [bne_iff_ne]; intro h0; apply hdef; rw [← hval, h0]; rfl
  unfold tick_if_not_deferred at h
  simp only [lift, bind_ok, hne_u8, ↓reduceIte] at h
  obtain ⟨hres, hrow⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨hres.symm, hrow.symm⟩

/-- `tick_if_not_deferred` on a row that is not deferred is `output.Conn.tick` on that row;
its third flag says the row went from SYN-RECEIVED to LISTEN. -/
theorem tick_if_not_deferred_ticked {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool × Bool)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    output.Conn.tick iR iM eR eM row now = ok row' ∧
      res = (row'.reports.pending, row'.incarnation.retrans.negative_advice_owed,
        decide (row.incarnation.state = .SynReceived) && decide (row'.incarnation.state = .Listen)) := by
  have hval : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  have hzero_u8 : row.incarnation.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
    UScalar.eq_of_val_eq (by simpa [hval] using hnodef)
  have hself : ∀ (r : conn.Conn B E) (x : conn.State), r.incarnation.state = x →
      ({ r with incarnation.state := x } : conn.Conn B E) = r := fun r x hx => by rw [← hx]
  unfold tick_if_not_deferred at h
  simp only [lift, bind_ok, hzero_u8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨st, w⟩, hst, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hst_eq : st = row.incarnation.state ∧ w = decide (row.incarnation.state = .SynReceived) := by
    cases hs : row.incarnation.state <;> simp only [hs] at hst <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst) <;> simp
  obtain ⟨rfl, rfl⟩ := hst_eq
  rw [hself row _ rfl] at h
  obtain ⟨row1, htick, h⟩ := bind_ok_inv h
  obtain ⟨⟨st1, b⟩, hst1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hst1_eq : st1 = row1.incarnation.state ∧ b = decide (row1.incarnation.state = .Listen) := by
    cases hs : row1.incarnation.state <;> simp only [hs] at hst1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst1) <;> simp
  obtain ⟨rfl, rfl⟩ := hst1_eq
  rw [hself row1 _ rfl] at h
  obtain ⟨hres, hrow⟩ := Prod.mk.inj (ok_inj h)
  subst hrow
  exact ⟨htick, hres.symm⟩

theorem tick_if_not_deferred_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool × Bool)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    rowBurstLe now row row' := by
  by_cases hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · exact tick_burst_le iR iM eR eM now row row' hnodef hka_le hidle hcfg hbnd hmin hcap
      (tick_if_not_deferred_ticked iR iM eR eM now row row' res hnodef h).1
  · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred iR iM eR eM now row row' res hnodef h
    exact rowBurstLe_refl now _

#print axioms retransmission_allowed_burst_le
#print axioms plan_row_burst_le
#print axioms tick_burst_le
#print axioms tick_if_not_deferred_burst_le

end TcpLayerTopTimersBurstRows
