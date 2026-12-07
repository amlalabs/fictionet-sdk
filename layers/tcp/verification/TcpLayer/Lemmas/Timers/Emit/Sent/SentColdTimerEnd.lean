import RfcFormTcpReading
import TcpLayer.Effect.Seq.Sub0
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Output.SentCold

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitSent

/-- `Conn::sent_cold` past the initial window's count: the body it had
before that count. -/
def sentColdTail
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (plan : output.Plan)
  (prev_max : Std.U64) («end» : Std.U64) (now : Std.U64) :
  Result (conn.Conn B E)
  := do
  let self1 ←
    if self.incarnation.send.window = 0#u64
    then
      output.Conn.sent_zwp coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self plan prev_max «end» now
    else ok self
  let (e, b) ←
    match self1.incarnation.agreed.ecn with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let i1 ← lift (plan.flags &&& arrive.SYN)
  let i2 ← lift (core.num.U64.saturating_add plan.seq plan.text)
  let self2 ←
    if ((((self1.incarnation.ecn.cwr_owed && b) && (i1 = 0#u8)) && (plan.text > 0#u64))
      && (i2 > prev_max)) && (self1.incarnation.send.window > 0#u64)
    then
      conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst
        {
          self1
            with
            incarnation.agreed := { self1.incarnation.agreed with ecn := e },
            incarnation.ecn := { self1.incarnation.ecn with cwr_owed := false }
        }
    else ok { self1 with incarnation.agreed := { self1.incarnation.agreed with ecn := e } }
  let (r, b1) ←
    match self2.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)
  let i3 ← lift (plan.flags &&& arrive.SYN)
  let sc ←
    if ((b1 && (plan.seq < prev_max)) && («end» > plan.seq)) &&
      (((self2.incarnation.send.window > 0#u64) || (i3 != 0#u8)) ||
      (self2.incarnation.send.una = self2.incarnation.send.iss))
    then
      do
      let i4 ← seq.max64 self2.incarnation.send.una self2.incarnation.send_cold.timer_resent_end
      let i5 ←
        if plan.seq <= i4
        then
          do
          let i6 ← seq.min64 «end» prev_max
          seq.max64 self2.incarnation.send_cold.timer_resent_end i6
        else ok self2.incarnation.send_cold.timer_resent_end
      ok { self2.incarnation.send_cold with timer_resent_end := i5 }
    else ok self2.incarnation.send_cold
  let b2 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let sc1 ←
    if b2 && («end» > plan.seq)
    then
      output.round_sent sc self2.incarnation.rtt self2.incarnation.min_rtt_sample plan.seq now
    else ok sc
  let b3 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let i4 ←
    if (((sc1.prev_loss_end != 0#u64) && (¬ b3)) && (self2.incarnation.send.una =
      sc1.prev_loss_start)) && (self2.incarnation.send.max > sc1.prev_loss_end)
    then ok self2.incarnation.send.max
    else ok sc1.prev_loss_end
  let (s, b4) ←
    match self2.incarnation.agreed.stamps with
    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
    | conn.Stamps.On => ok (conn.Stamps.On, true)
  if b4 && (plan.text > 0#u64)
  then
    let delta ← lift (UScalar.cast .U32 plan.text)
    if now > sc1.ts_bytes_at
    then
      ok
        {
          self2
            with
            incarnation.agreed := { self2.incarnation.agreed with stamps := s },
            incarnation.congestion := { self2.incarnation.congestion with recovery := r },
            incarnation.send_cold :=
              {
                sc1
                  with
                  prev_loss_end := i4, ts_bytes_at := now, ts_bytes := delta
              }
        }
    else
      let i5 ← lift (core.num.U32.saturating_add sc1.ts_bytes delta)
      ok
        {
          self2
            with
            incarnation.agreed := { self2.incarnation.agreed with stamps := s },
            incarnation.congestion := { self2.incarnation.congestion with recovery := r },
            incarnation.send_cold := { sc1 with prev_loss_end := i4, ts_bytes := i5 }
        }
  else
    ok
      {
        self2
          with
          incarnation.agreed := { self2.incarnation.agreed with stamps := s },
          incarnation.congestion := { self2.incarnation.congestion with recovery := r },
          incarnation.send_cold := { sc1 with prev_loss_end := i4 }
      }

private theorem sentColdTail_to_txRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row0 : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    ∃ out, sentColdTail bR bM eR eM row0 plan prev_max endSeq now = ok out ∧
      TcpEffect.SentColdTxRun bR bM eR eM row0 plan prev_max endSeq now out := by
  have hzwpEx : ∃ row1,
      (if row0.incarnation.send.window = 0#u64
       then output.Conn.sent_zwp bR bM eR eM row0 plan prev_max endSeq now
       else ok row0) = ok row1 ∧
      TcpEffect.SentColdZwpRun bR bM eR eM row0 plan prev_max endSeq now row1 := by
    by_cases hw : row0.incarnation.send.window = 0#u64
    · have hz := sent_zwp_spec bR bM eR eM row0 plan prev_max endSeq now
      refine ⟨_, ?_, TcpEffect.SentColdZwpRun.probe hw hz⟩
      simp only [hw, ↓reduceIte, hz]
    · refine ⟨row0, ?_, TcpEffect.SentColdZwpRun.open_win hw⟩
      simp only [hw, ↓reduceIte]
  obtain ⟨row1, hrow1_step, hzwp_run⟩ := hzwpEx
  set ecn1On : Bool := match row1.incarnation.agreed.ecn with | .On => true | .Off => false
  have hecn_pair :
      (match row1.incarnation.agreed.ecn with
       | conn.Ecn.Off => ok (conn.Ecn.Off, false)
       | conn.Ecn.On => ok (conn.Ecn.On, true)) =
        ok (row1.incarnation.agreed.ecn, ecn1On) := by
    dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> rfl
  have hecn1_eq : TcpEffect.sentColdEcnOn row1.incarnation.agreed.ecn = ecn1On := by
    dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> rfl
  have hag1 : { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } =
      row1.incarnation.agreed := rfl
  have hecnEx : ∃ row2,
      (if ((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
          ((plan.flags &&& arrive.SYN) = 0#u8)) && (plan.text > 0#u64)) &&
          ((core.num.U64.saturating_add plan.seq plan.text) > prev_max)) &&
          (row1.incarnation.send.window > 0#u64)
       then conn.Conn.refresh_cold_mask bR bM eR eM
         { row1 with
           incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn },
           incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
       else ok { row1 with
         incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } }) =
        ok row2 ∧
      TcpEffect.SentColdEcnRun bR bM eR eM row1 plan prev_max row2 := by
    cases hcwr : TcpEffect.sentColdCwrGuard row1 plan prev_max with
    | true =>
      have hcwr' := hcwr
      unfold TcpEffect.sentColdCwrGuard at hcwr'
      rw [hecn1_eq] at hcwr'
      simp only [hcwr', ↓reduceIte, hag1]
      obtain ⟨mask, hmask, _⟩ := refresh_cold_mask_spec bR bM eR eM
        { row1 with incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
      exact ⟨_, hmask, TcpEffect.SentColdEcnRun.clear_cwr hcwr hmask⟩
    | false =>
      have hcwr' := hcwr
      unfold TcpEffect.sentColdCwrGuard at hcwr'
      rw [hecn1_eq] at hcwr'
      simp only [hcwr', Bool.false_eq_true, ↓reduceIte, hag1]
      exact ⟨row1, rfl, TcpEffect.SentColdEcnRun.keep hcwr⟩
  obtain ⟨row2, hrow2_step, hecn_run⟩ := hecnEx
  set rec2Timeout : Bool := match row2.incarnation.congestion.recovery with | .Timeout => true | _ => false
  have hrec_pair :
      (match row2.incarnation.congestion.recovery with
       | congestion.Recovery.None => ok (congestion.Recovery.None, false)
       | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
       | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)) =
        ok (row2.incarnation.congestion.recovery, rec2Timeout) := by
    dsimp only [rec2Timeout]; cases row2.incarnation.congestion.recovery <;> rfl
  have htimeout_eq : TcpEffect.sentColdIsTimeout row2.incarnation.congestion.recovery = rec2Timeout := by
    dsimp only [rec2Timeout]; cases row2.incarnation.congestion.recovery <;> rfl
  have htimeoutEx : ∃ sc,
      (if ((rec2Timeout && (plan.seq < prev_max)) && (endSeq > plan.seq)) &&
          (((row2.incarnation.send.window > 0#u64) || ((plan.flags &&& arrive.SYN) != 0#u8)) ||
          (row2.incarnation.send.una = row2.incarnation.send.iss))
       then do
         let i4 ← seq.max64 row2.incarnation.send.una row2.incarnation.send_cold.timer_resent_end
         let i5 ←
           if plan.seq <= i4 then do
             let i6 ← seq.min64 endSeq prev_max
             seq.max64 row2.incarnation.send_cold.timer_resent_end i6
           else ok row2.incarnation.send_cold.timer_resent_end
         ok { row2.incarnation.send_cold with timer_resent_end := i5 }
       else ok row2.incarnation.send_cold) = ok sc ∧
      TcpEffect.SentColdTimeoutRun row2 plan prev_max endSeq sc := by
    cases hto : TcpEffect.sentColdTimeoutGuard row2 plan prev_max endSeq with
    | false =>
      have hto' := hto
      unfold TcpEffect.sentColdTimeoutGuard at hto'
      rw [htimeout_eq] at hto'
      simp only [hto', Bool.false_eq_true, ↓reduceIte]
      exact ⟨row2.incarnation.send_cold, rfl, TcpEffect.SentColdTimeoutRun.inactive hto⟩
    | true =>
      have hto' := hto
      unfold TcpEffect.sentColdTimeoutGuard at hto'
      rw [htimeout_eq] at hto'
      simp only [hto', ↓reduceIte]
      obtain ⟨trackLimit, hlim, _⟩ :=
        TcpEffect.max64_exists row2.incarnation.send.una row2.incarnation.send_cold.timer_resent_end
      rw [hlim, bind_ok]
      by_cases hin : plan.seq ≤ trackLimit
      · simp only [hin, ↓reduceIte]
        obtain ⟨segEnd, hseg, _⟩ := TcpEffect.min64_exists endSeq prev_max
        obtain ⟨newEnd, hnew, _⟩ :=
          TcpEffect.max64_exists row2.incarnation.send_cold.timer_resent_end segEnd
        rw [hseg, bind_ok, hnew, bind_ok]
        exact ⟨_, rfl, TcpEffect.SentColdTimeoutRun.advance hto hlim hin hseg hnew⟩
      · simp only [hin, ↓reduceIte, bind_ok]
        exact ⟨_, rfl, TcpEffect.SentColdTimeoutRun.past_limit hto hlim hin⟩
  obtain ⟨sc, hsc_step, hto_run⟩ := htimeoutEx
  set rec2Fast : Bool := match row2.incarnation.congestion.recovery with | .Fast => true | _ => false
  have hfast_pair :
      (match row2.incarnation.congestion.recovery with
       | congestion.Recovery.None => ok false
       | congestion.Recovery.Fast => ok true
       | congestion.Recovery.Timeout => ok false) = ok rec2Fast := by
    dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl
  have hfast_eq : TcpEffect.sentColdIsFast row2.incarnation.congestion.recovery = rec2Fast := by
    dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl
  have hroundEx : ∃ sc1,
      (if rec2Fast && (endSeq > plan.seq)
       then output.round_sent sc row2.incarnation.rtt row2.incarnation.min_rtt_sample plan.seq now
       else ok sc) = ok sc1 ∧
      TcpEffect.SentColdRoundRun row2 sc plan endSeq now sc1 := by
    cases hrnd : TcpEffect.sentColdIsFast row2.incarnation.congestion.recovery &&
        decide (endSeq > plan.seq) with
    | false =>
      have hrnd' := hrnd
      rw [hfast_eq] at hrnd'
      simp only [hrnd', Bool.false_eq_true, ↓reduceIte]
      exact ⟨sc, rfl, TcpEffect.SentColdRoundRun.skip hrnd⟩
    | true =>
      have hrnd' := hrnd
      rw [hfast_eq] at hrnd'
      simp only [hrnd', ↓reduceIte]
      have hrec : row2.incarnation.congestion.recovery = .Fast := by
        cases h : row2.incarnation.congestion.recovery <;>
          simp [TcpEffect.sentColdIsFast, h] at hrnd
        rfl
      have hgt : endSeq > plan.seq := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrnd
        exact hrnd.2
      obtain ⟨rr, hround⟩ := round_sent_spec sc row2.incarnation.rtt row2.incarnation.min_rtt_sample
        plan.seq now
      exact ⟨_, hround, TcpEffect.SentColdRoundRun.fast hrec hgt hround⟩
  obtain ⟨sc1, hsc1_step, hrnd_run⟩ := hroundEx
  refine ⟨TcpEffect.sentColdFinalRow row2 sc1 plan now, ?_,
    .mk hzwp_run hecn_run hto_run hrnd_run⟩
  unfold sentColdTail
  rw [hrow1_step, bind_ok, hecn_pair, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  rw [hrow2_step, bind_ok, hrec_pair, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  rw [hsc_step, bind_ok, hfast_pair, bind_ok, hsc1_step, bind_ok]
  unfold TcpEffect.sentColdFinalRow TcpEffect.sentColdFinalCold TcpEffect.sentColdPrevLossEnd
  rw [hfast_eq]
  have hst_pair :
      (match row2.incarnation.agreed.stamps with
       | conn.Stamps.Off => ok (conn.Stamps.Off, false)
       | conn.Stamps.On => ok (conn.Stamps.On, true)) =
        ok (row2.incarnation.agreed.stamps, TcpEffect.sentColdStampsOn row2.incarnation.agreed.stamps) := by
    cases row2.incarnation.agreed.stamps <;> rfl
  rw [hst_pair, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  have hr2_rec : { row2.incarnation.congestion with recovery := row2.incarnation.congestion.recovery } =
      row2.incarnation.congestion := rfl
  have hr2_st : { row2.incarnation.agreed with stamps := row2.incarnation.agreed.stamps } =
      row2.incarnation.agreed := rfl
  rw [hr2_rec, hr2_st]
  by_cases hple :
      ((((sc1.prev_loss_end != 0#u64) && (¬ rec2Fast)) &&
        (row2.incarnation.send.una = sc1.prev_loss_start)) &&
        (row2.incarnation.send.max > sc1.prev_loss_end)) = true
  · rw [ite_eq_left hple, bind_ok]
    have hple' :
        ((((sc1.prev_loss_end != 0#u64) && decide (¬ rec2Fast = true)) &&
          decide (row2.incarnation.send.una = sc1.prev_loss_start)) &&
          decide (row2.incarnation.send.max > sc1.prev_loss_end)) = true := hple
    rw [ite_eq_left hple']
    by_cases hst : (TcpEffect.sentColdStampsOn row2.incarnation.agreed.stamps && decide (plan.text > 0#u64)) = true
    · rw [ite_eq_left hst, ite_eq_left hst]
      by_cases hnow : now > sc1.ts_bytes_at
      · simp only [lift, bind_ok, hnow, ↓reduceIte]
      · simp only [lift, bind_ok, hnow, ↓reduceIte]
    · rw [ite_eq_right hst, ite_eq_right hst]
  · rw [ite_eq_right hple, bind_ok]
    have hple' :
        ¬ (((((sc1.prev_loss_end != 0#u64) && decide (¬ rec2Fast = true)) &&
          decide (row2.incarnation.send.una = sc1.prev_loss_start)) &&
          decide (row2.incarnation.send.max > sc1.prev_loss_end)) = true) := hple
    rw [ite_eq_right hple']
    by_cases hst : (TcpEffect.sentColdStampsOn row2.incarnation.agreed.stamps && decide (plan.text > 0#u64)) = true
    · rw [ite_eq_left hst, ite_eq_left hst]
      by_cases hnow : now > sc1.ts_bytes_at
      · simp only [lift, bind_ok, hnow, ↓reduceIte]
      · simp only [lift, bind_ok, hnow, ↓reduceIte]
    · rw [ite_eq_right hst, ite_eq_right hst]

set_option linter.auxLemma false in
/-- Cold transmission spends authorized Limited Transmit credit before the
initial-window count and the remaining transmit bookkeeping. -/
theorem sent_cold_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    let sc := scLimited row plan prev_max
    let counted := { sc with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
    output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now =
      if (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8 then
        if (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 then
          ok { row with incarnation.send_cold := counted }
        else sentColdTail bR bM eR eM { row with incarnation.send_cold := counted }
          plan prev_max endSeq now
      else sentColdTail bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now := by
  dsimp only
  let sc := scLimited row plan prev_max
  let counted := { sc with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
  let flight := core.num.U64.saturating_sub prev_max row.incarnation.send.una
  have hflight : seq.sub0 prev_max row.incarnation.send.una = ok flight := rfl
  have hlim_run : TcpEffect.SentColdLimitedRun row plan prev_max (sc.limited_sent, sc.limited_credit) := by
    cases hg : TcpEffect.sentColdLimitedGuard row plan prev_max flight with
    | true =>
      have hg' := hg
      unfold TcpEffect.sentColdLimitedGuard at hg'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
      have hcredit : 1#u8 ≤ row.incarnation.send_cold.limited_credit := by
        have hpos := hg'.1.1.1
        scalar_tac
      obtain ⟨credit, run, value⟩ := ok_of_spec (UScalar.sub_spec hcredit)
      have same : credit = core.num.U8.saturating_sub row.incarnation.send_cold.limited_credit 1#u8 := by
        apply UScalar.eq_of_val_eq
        rw [value.left]
        have bound := row.incarnation.send_cold.limited_credit.hBounds
        simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, Nat.zero_le, Nat.max_eq_right,
          UScalar.val, BitVec.toNat_ofNat] at *
        simp only [UScalarTy.numBits] at *
        omega
      have hspend : ((((row.incarnation.send_cold.limited_credit > 0#u8) && (plan.text > 0#u64)) &&
          (plan.seq = prev_max)) && (flight ≥ row.incarnation.congestion.cwnd)) = true := by
        unfold TcpEffect.sentColdLimitedGuard at hg
        exact hg
      have hls : sc.limited_sent =
          core.num.U64.saturating_add row.incarnation.send_cold.limited_sent plan.text := by
        dsimp only [sc, scLimited]
        exact ite_eq_left hspend
      have hlc : sc.limited_credit = credit := by
        dsimp only [sc, scLimited]
        rw [ite_eq_left hspend, ← same]
      rw [hls, hlc]
      exact .taken hflight hg run
    | false =>
      have hspend : ((((row.incarnation.send_cold.limited_credit > 0#u8) && (plan.text > 0#u64)) &&
          (plan.seq = prev_max)) && (flight ≥ row.incarnation.congestion.cwnd)) = false := by
        unfold TcpEffect.sentColdLimitedGuard at hg
        exact hg
      have hls : sc.limited_sent = row.incarnation.send_cold.limited_sent := by
        dsimp only [sc, scLimited]
        rw [hspend]; rfl
      have hlc : sc.limited_credit = row.incarnation.send_cold.limited_credit := by
        dsimp only [sc, scLimited]
        rw [hspend]; rfl
      rw [hls, hlc]
      exact .kept hflight hg
  have hiw_eq : TcpEffect.sentColdIwSent row plan prev_max endSeq =
      (scIW row plan prev_max endSeq).iw_sent := by
    unfold TcpEffect.sentColdIwSent scIW
    split <;> rfl
  have hbase_sc : TcpEffect.sentColdBaseRow row sc.limited_sent sc.limited_credit
      row.incarnation.send_cold.iw_sent = { row with incarnation.send_cold := sc } := rfl
  have hbase_counted : TcpEffect.sentColdBaseRow row sc.limited_sent sc.limited_credit
      (TcpEffect.sentColdIwSent row plan prev_max endSeq) =
      { row with incarnation.send_cold := counted } := by
    rw [hiw_eq]
    rfl
  by_cases hiw : (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
  · rw [ite_eq_left hiw]
    have hiw_ne : (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 := bne_iff_ne.mp hiw
    by_cases htx : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
    · rw [ite_eq_left htx]
      have hres := (TcpEffect.sent_cold_effect bR bM eR eM row plan prev_max endSeq now
        (TcpEffect.sentColdBaseRow row sc.limited_sent sc.limited_credit
          (TcpEffect.sentColdIwSent row plan prev_max endSeq))).mpr (.iw_only hlim_run hiw_ne htx)
      rwa [hbase_counted] at hres
    · rw [ite_eq_right htx]
      obtain ⟨out, htail, htx_run⟩ :=
        sentColdTail_to_txRun bR bM eR eM { row with incarnation.send_cold := counted }
          plan prev_max endSeq now
      rw [htail]
      rw [← hbase_counted] at htx_run
      exact (TcpEffect.sent_cold_effect bR bM eR eM row plan prev_max endSeq now out).mpr
        (.iw_and_tx hlim_run hiw_ne htx htx_run)
  · rw [ite_eq_right hiw]
    have hiw_eq0 : (row.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8 :=
      bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hiw)
    obtain ⟨out, htail, htx_run⟩ :=
      sentColdTail_to_txRun bR bM eR eM { row with incarnation.send_cold := sc }
        plan prev_max endSeq now
    rw [htail]
    rw [← hbase_sc] at htx_run
    exact (TcpEffect.sent_cold_effect bR bM eR eM row plan prev_max endSeq now out).mpr
      (.no_iw hlim_run hiw_eq0 htx_run)

open Classical in
structure SentColdTailFacts {B E : Type} (row row' : conn.Conn B E)
    (plan : output.Plan) (prev_max endSeq now : U64) : Prop where
  kept : SentColdTailKept row row' plan prev_max
  timestamp_text : (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
    (row.incarnation.send_cold.ts_bytes_at.val < now.val →
      row'.incarnation.send_cold.ts_bytes_at = now ∧
      row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
    (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
      row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      row'.incarnation.send_cold.ts_bytes =
        core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text)))
  timestamp_unchanged : (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
    row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at)
  timer_resent_end : row'.incarnation.send_cold.timer_resent_end.val =
    timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
      (plan.flags &&& arrive.SYN)
      (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false)
  probe_seen : row'.incarnation.retrans.probe_seen =
    (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
      then true else row.incarnation.retrans.probe_seen)
  probe_answered : row'.incarnation.probe_answered =
    (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val then conn.Answered.No
     else row.incarnation.probe_answered)
  probe_at : row'.incarnation.retrans.probe_at =
    (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
      then probeAtAfter row.incarnation plan prev_max else row.incarnation.retrans.probe_at)
  probe_since : (row'.incarnation.retrans.probe_since = seq.FAR →
    row.incarnation.retrans.probe_since = seq.FAR)
  probe_since_eq : row'.incarnation.retrans.probe_since =
    (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
        plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
        row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
      then now else row.incarnation.retrans.probe_since)

open Classical in
theorem sent_cold_tail_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    ∃ row',
      sentColdTail bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      SentColdTailFacts row row' plan prev_max endSeq now := by
  unfold sentColdTail
  set row1 : conn.Conn B E :=
    if row.incarnation.send.window = 0#u64 then
      if (plan.flags &&& arrive.SYN) ≠ 0#u8 then row
      else
        let ps' : U64 :=
          if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
             row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since
        let pat' : U64 := probeAtAfter row.incarnation plan prev_max
        if 0 < plan.text.val then
          { row with
            incarnation.probe_answered := conn.Answered.No,
            incarnation.retrans := { row.incarnation.retrans with
              probe_since := ps', probe_seen := true, probe_at := pat' } }
        else
          { row with incarnation.retrans := { row.incarnation.retrans with
              probe_since := ps', probe_at := pat' } }
    else row
  have hstep1 :
      (if row.incarnation.send.window = 0#u64
       then output.Conn.sent_zwp bR bM eR eM row plan prev_max endSeq now
       else ok row) = ok row1 := by
    by_cases hw : row.incarnation.send.window = 0#u64
    · simp only [hw, ↓reduceIte, sent_zwp_spec, row1]
    · simp [hw, row1]
  rw [hstep1, bind_ok]
  have hr1_eqs : SentProbeKept row row1 := by
    dsimp only [row1]
    split
    · split
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;>
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  set ecn1On : Bool := match row1.incarnation.agreed.ecn with | .On => true | .Off => false
  have hecn1_iff : ecn1On = true ↔ row1.incarnation.agreed.ecn = conn.Ecn.On := by
    dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> simp
  apply bind_exists_of_ok (row1.incarnation.agreed.ecn, ecn1On)
    (by dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  set clearCwr : Prop :=
    row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
  have hclear_iff :
      (((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
         decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
        decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
       decide (row1.incarnation.send.window > 0#u64)) = true ↔ clearCwr := by
    simp only [Bool.and_eq_true, hecn1_iff, decide_eq_true_eq, uscalar_gt_iff, u64_sat_add_val,
      hr1_eqs.send, hr1_eqs.agreed, hr1_eqs.ecn,
      clearCwr]
    tauto
  have hstep2 : ∃ row2,
      (if (((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.incarnation.send.window > 0#u64)) = true
       then conn.Conn.refresh_cold_mask bR bM eR eM
         { row1 with incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn },
                     incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
       else ok { row1 with incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } }) = ok row2 ∧
      ∃ mask : U8,
        (mask.val &&& conn.COLD_DEFERRED.val) = (row1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row2 = { row1 with
          incarnation.cold_mask := mask,
          incarnation.ecn := { row1.incarnation.ecn with cwr_owed := if clearCwr then false else row1.incarnation.ecn.cwr_owed } } := by
    have hag : { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } = row1.incarnation.agreed := rfl
    by_cases hc : clearCwr
    · have hct := hclear_iff.mpr hc
      simp only [hct, ↓reduceIte, hag, hc]
      obtain ⟨mask, hmask, hcm⟩ := refresh_cold_mask_spec bR bM eR eM
        { row1 with incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
      exact ⟨_, hmask, mask, hcm, rfl⟩
    · have hcf : ¬ ((((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.incarnation.send.window > 0#u64)) = true) := fun ht => hc (hclear_iff.mp ht)
      simp only [hcf, ↓reduceIte, hag, hc]
      exact ⟨row1, rfl, row1.incarnation.cold_mask, rfl, rfl⟩
  obtain ⟨row2, hrow2_eq, mask, hcm2, hrow2_def⟩ := hstep2
  rw [hrow2_eq, bind_ok]
  set rec2Timeout : Bool := match row2.incarnation.congestion.recovery with | .Timeout => true | _ => false
  apply bind_exists_of_ok (row2.incarnation.congestion.recovery, rec2Timeout)
    (by dsimp only [rec2Timeout]; cases row2.incarnation.congestion.recovery <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  obtain ⟨timed, timedRun, timedFrame, timedEnd⟩ := timer_resent_end_spec row2.incarnation.send_cold
    row2.incarnation.send.una row2.incarnation.send.iss plan.seq prev_max endSeq row2.incarnation.send.window (plan.flags &&& arrive.SYN) rec2Timeout
  rw [timedRun, bind_ok]
  set rec2Fast : Bool := match row2.incarnation.congestion.recovery with | .Fast => true | _ => false
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl)
  obtain ⟨rr, hround⟩ := round_sent_spec timed row2.incarnation.rtt row2.incarnation.min_rtt_sample
    plan.seq now
  set sc : conn.SendCold :=
    if (rec2Fast && decide (endSeq > plan.seq)) = true
    then roundSentCold timed row2.incarnation.min_rtt_sample rr plan.seq now
    else timed
  apply bind_exists_of_ok sc (by
    by_cases hc : (rec2Fast && decide (endSeq > plan.seq)) = true
    · rw [ite_eq_left hc]; dsimp only [sc]; rw [ite_eq_left hc]; exact hround
    · rw [ite_eq_right hc]; dsimp only [sc]; rw [ite_eq_right hc])
  have hr2_sc : row2.incarnation.send_cold = row.incarnation.send_cold := by
    rw [hrow2_def]
    exact hr1_eqs.send_cold
  have hsc_end : sc.timer_resent_end.val =
      timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
        (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    have hsc : sc.timer_resent_end = timed.timer_resent_end := by
      dsimp only [sc]
      split <;> rfl
    have hs : row2.incarnation.send = row.incarnation.send := by
      rw [hrow2_def]
      exact hr1_eqs.send
    have hc : row2.incarnation.congestion = row.incarnation.congestion := by
      rw [hrow2_def]
      exact hr1_eqs.congestion
    rw [hsc, timedEnd, hr2_sc, hs]
    simp only [rec2Timeout, hc]
  have hsc_ts : sc.ts_bytes = row.incarnation.send_cold.ts_bytes ∧ sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
    dsimp only [sc]; split <;> rw [timedFrame] <;> simp [hr2_sc, roundSentCold]
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl)
  set pcond : Bool :=
    (((sc.prev_loss_end != 0#u64) && decide (¬ rec2Fast = true)) &&
        decide (row2.incarnation.send.una = sc.prev_loss_start)) && decide (row2.incarnation.send.max > sc.prev_loss_end)
  set ple' : U64 := if pcond = true then row2.incarnation.send.max else sc.prev_loss_end
  apply bind_exists_of_ok ple' (by
    by_cases hp : pcond = true
    · rw [ite_eq_left hp]; dsimp only [ple']; rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; dsimp only [ple']; rw [ite_eq_right hp])
  set st2On : Bool := match row2.incarnation.agreed.stamps with | .On => true | .Off => false
  have hst2_iff : st2On = true ↔ row2.incarnation.agreed.stamps = conn.Stamps.On := by
    dsimp only [st2On]; cases row2.incarnation.agreed.stamps <;> simp
  apply bind_exists_of_ok (row2.incarnation.agreed.stamps, st2On)
    (by dsimp only [st2On]; cases row2.incarnation.agreed.stamps <;> rfl)
  simp only [uncurry_apply_pair]
  have hr2_st : row2.incarnation.agreed.stamps = row.incarnation.agreed.stamps := by
    rw [hrow2_def]; exact congrArg conn.Agreed.stamps hr1_eqs.agreed
  have hr2_cong : { row2.incarnation.congestion with recovery := row2.incarnation.congestion.recovery } = row2.incarnation.congestion := rfl
  have hr2_ag : { row2.incarnation.agreed with stamps := row2.incarnation.agreed.stamps } = row2.incarnation.agreed := rfl
  have hbase : ∀ (scFinal : conn.SendCold),
      SentColdTailKept row { row2 with incarnation.send_cold := scFinal } plan prev_max := by
    intro scFinal
    dsimp only
    rw [hrow2_def]
    dsimp only
    exact ⟨hcm2.trans (congrArg (·.val &&& conn.COLD_DEFERRED.val) hr1_eqs.cold_mask),
      hr1_eqs.state, hr1_eqs.owes, hr1_eqs.ack_owed, hr1_eqs.timers,
      hr1_eqs.send, hr1_eqs.recv, hr1_eqs.congestion, hr1_eqs.rtt,
      hr1_eqs.agreed, hr1_eqs.karn, hr1_eqs.reports, hr1_eqs.reopen,
      hr1_eqs.sacked, hr1_eqs.cc, hr1_eqs.now, hr1_eqs.last_send,
      hr1_eqs.keep_alive_ms, hr1_eqs.user_timeout_ms, hr1_eqs.keep_alive_at, hr1_eqs.user_timeout_at,
      hr1_eqs.outstanding_since, hr1_eqs.retrans_clocks, hr1_eqs.r1_advised, hr1_eqs.retransmissions,
      hr1_eqs.r2_ms, hr1_eqs.r2_syn_ms,
      (congrArg conn.EcnState.timer_hold hr1_eqs.ecn :),
      (congrArg conn.EcnState.ece_owed hr1_eqs.ecn :),
      (congrArg conn.EcnState.reduced_until hr1_eqs.ecn :),
      (congrArg conn.EcnState.enabled hr1_eqs.ecn :),
      by rw [hr1_eqs.ecn]⟩
  have hseen : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_seen =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
          then true else row.incarnation.retrans.probe_seen) := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp [hw, hs, ht]
        · simp [hw, hs, ht]
      · simp [hw, hs]
    · simp [hw]
  have hpat : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_at =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
          then probeAtAfter row.incarnation plan prev_max else row.incarnation.retrans.probe_at) := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp [hw, hs, ht]
        · simp [hw, hs, ht]
      · simp [hw, hs]
    · simp [hw]
  have hps : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_since =
        seq.FAR → row.incarnation.retrans.probe_since = seq.FAR := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp only [hw, hs, ht, ↓reduceIte, ne_eq, not_true_eq_false]
          split_ifs with hc
          · exact fun _ => hc.2.2.2
          · exact id
        · simp only [hw, hs, ht, ↓reduceIte, ne_eq, not_true_eq_false]
          split_ifs with hc
          · exact fun _ => hc.2.2.2
          · exact id
      · simp [hw, hs]
    · simp [hw]
  have hpsEq : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_since =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
            plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
            row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since) := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val <;> simp only [hw, hs, ht, ↓reduceIte, ne_eq,
          not_true_eq_false, true_and]
      · simp [hw, hs]
    · simp [hw]
  -- `sent_zwp` is the one write of `probe_answered` (RFC 9293 section 3.8.6.1).
  have hpa2 : row2.incarnation.probe_answered =
      (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val then conn.Answered.No
       else row.incarnation.probe_answered) := by
    rw [hrow2_def]
    show row1.incarnation.probe_answered = _
    simp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64 <;>
      by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8 <;>
      by_cases ht : 0 < plan.text.val <;> simp [hw, hs, ht]
  by_cases hts : row.incarnation.agreed.stamps = conn.Stamps.On ∧ 0 < plan.text.val
  · have hts_b : (st2On && decide (plan.text > 0#u64)) = true := by
      simp [hst2_iff, hr2_st, hts.1, uscalar_gt_iff, hts.2]
    simp only [hts_b, ↓reduceIte, lift, bind_ok, hr2_cong, hr2_ag]
    by_cases hnow : row.incarnation.send_cold.ts_bytes_at.val < now.val
    · have hnow_b : now > sc.ts_bytes_at := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      have hb := hbase { sc with prev_loss_end := ple', ts_bytes_at := now, ts_bytes := UScalar.cast .U32 plan.text }
      refine ⟨_, rfl, ⟨hb,
        fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩,
        fun h => by
          rcases h with h | h
          · rw [hts.1] at h; cases h
          · rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2),
        hsc_end, hseen _, hpa2, hpat _, hps _, hpsEq _⟩⟩
    · have hnow_b : ¬ (now > sc.ts_bytes_at) := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      have hb := hbase
        { sc with
          prev_loss_end := ple',
          ts_bytes := core.num.U32.saturating_add sc.ts_bytes (UScalar.cast .U32 plan.text) }
      refine ⟨_, rfl, ⟨hb,
        fun _ _ => ⟨fun h => absurd h hnow, fun _ => ⟨hsc_ts.2, by rw [hsc_ts.1]⟩⟩,
        fun h => by
          rcases h with h | h
          · rw [hts.1] at h; cases h
          · rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2),
        hsc_end, hseen _, hpa2, hpat _, hps _, hpsEq _⟩⟩
  · have hts_b : ¬ ((st2On && decide (plan.text > 0#u64)) = true) := by
      simp only [Bool.and_eq_true, hst2_iff, decide_eq_true_eq, hr2_st, uscalar_gt_iff]; exact hts
    simp only [hts_b, ↓reduceIte, hr2_cong, hr2_ag]
    have hb := hbase { sc with prev_loss_end := ple' }
    refine ⟨_, rfl, ⟨hb,
      fun h1 h2 => absurd ⟨h1, h2⟩ hts,
      fun _ => hsc_ts, hsc_end, hseen _, hpa2, hpat _, hps _, hpsEq _⟩⟩

open Classical in
theorem sent_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (hsound : ColdMaskSound row) :
    ∃ row',
      output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row'.incarnation.state = row.incarnation.state ∧
      row'.owes = row.owes ∧
      row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
      row'.incarnation.timers = row.incarnation.timers ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.recv = row.incarnation.recv ∧
      row'.incarnation.congestion = row.incarnation.congestion ∧
      row'.incarnation.rtt = row.incarnation.rtt ∧
      row'.incarnation.agreed = row.incarnation.agreed ∧
      row'.incarnation.karn = row.incarnation.karn ∧
      row'.reports = row.reports ∧
      row'.reopen = row.reopen ∧
      row'.sacked = row.sacked ∧
      row'.incarnation.cc = row.incarnation.cc ∧
      row'.now = row.now ∧
      row'.incarnation.last_send = row.incarnation.last_send ∧
      row'.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
      row'.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
      row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      row'.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      row'.incarnation.retrans.una_since = row.incarnation.retrans.una_since ∧
      row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
      row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧
      row'.settings.r2_ms = row.settings.r2_ms ∧
      row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
      row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧
      row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
      row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧
      row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
      (let clearCwr : Prop :=
        row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
        (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
        prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
        0 < row.incarnation.send.window.val
       row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
        (row.incarnation.send_cold.ts_bytes_at.val < now.val →
          row'.incarnation.send_cold.ts_bytes_at = now ∧
          row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
        (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
          row'.incarnation.send_cold.ts_bytes =
            core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
        row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at) ∧
      row'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) ∧
      (¬ (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val) →
        row'.incarnation.probe_answered = row.incarnation.probe_answered) ∧
      (row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 → 0 < plan.text.val →
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
        row'.incarnation.probe_answered = conn.Answered.No) := by
  -- The initial window's count (`COLD_IW`) changes only `send_cold.iw_sent`; with
  -- `COLD_TX` clear the rest is skipped, and `ColdMaskSound` says nothing of it applies.
  have hsc : ∀ sc : conn.SendCold, sc.ts_bytes = row.incarnation.send_cold.ts_bytes →
      sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at →
      sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end →
      (∃ row', sentColdTail bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now = ok row' ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row'.incarnation.state = row.incarnation.state ∧ row'.owes = row.owes ∧ row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
        row'.incarnation.timers = row.incarnation.timers ∧ row'.incarnation.send = row.incarnation.send ∧ row'.incarnation.recv = row.incarnation.recv ∧
        row'.incarnation.congestion = row.incarnation.congestion ∧ row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.agreed = row.incarnation.agreed ∧
        row'.incarnation.karn = row.incarnation.karn ∧ row'.reports = row.reports ∧ row'.reopen = row.reopen ∧
        row'.sacked = row.sacked ∧ row'.incarnation.cc = row.incarnation.cc ∧ row'.now = row.now ∧
        row'.incarnation.last_send = row.incarnation.last_send ∧ row'.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
        row'.settings.user_timeout_ms = row.settings.user_timeout_ms ∧ row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
        row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
        row'.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
        row'.incarnation.retrans.una_since = row.incarnation.retrans.una_since ∧
        row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
        row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧ row'.settings.r2_ms = row.settings.r2_ms ∧
        row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
        row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧ row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
        row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧ row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
        (let clearCwr : Prop :=
          row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
          (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
          prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
          0 < row.incarnation.send.window.val
         row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed) ∧
        (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
          (row.incarnation.send_cold.ts_bytes_at.val < now.val →
            row'.incarnation.send_cold.ts_bytes_at = now ∧
            row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
          (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
            row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
            row'.incarnation.send_cold.ts_bytes =
              core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
        (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
          row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at) ∧
        row'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) ∧
        (¬ (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val) →
        row'.incarnation.probe_answered = row.incarnation.probe_answered) ∧
      (row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 → 0 < plan.text.val →
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
        row'.incarnation.probe_answered = conn.Answered.No)) := by
    intro sc hb hba hend
    obtain ⟨row', h, facts⟩ :=
      sent_cold_tail_spec bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := facts.kept
    have h33 := facts.timestamp_text
    have h34 := facts.timestamp_unchanged
    have h35 := facts.timer_resent_end
    have h36 := facts.probe_answered
    dsimp only at h33 h34
    rw [hb, hba] at h33 h34
    dsimp only at h35 h36
    rw [timerResentEndAfter_congr (congrArg UScalar.val hend)] at h35
    refine ⟨row', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, (congrArg Prod.fst h23), h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
      fun hn => ?_, fun hw hs ht _ => ?_⟩
    · rw [h36]; simp only [hn, ↓reduceIte]
    · rw [h36]; simp only [hw, hs, ht, and_self, ↓reduceIte]
  rw [sent_cold_eq]
  have limits := scLimited_frame row plan prev_max
  split
  · let sc := { scLimited row plan prev_max with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
    have hb : sc.ts_bytes = row.incarnation.send_cold.ts_bytes := limits.1
    have hba : sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := limits.2.1
    have hend : sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end := limits.2.2
    split
    · rename_i htx
      have hctx : coldTx row = false := by
        cases hc : coldTx row with
        | false => rfl
        | true =>
          exfalso
          apply hsound.1 hc
          have := congrArg UScalar.val htx
          simpa [UScalar.val_and] using this
      unfold coldTx at hctx
      simp only [Bool.or_eq_false_iff] at hctx
      have hecn : row.incarnation.agreed.ecn = conn.Ecn.Off := by
        cases he : row.incarnation.agreed.ecn with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      have hstamps : row.incarnation.agreed.stamps = conn.Stamps.Off := by
        cases he : row.incarnation.agreed.stamps with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
        fun _ => rfl, fun _ _ _ hne => absurd (by
          have := congrArg UScalar.val htx
          simpa [UScalar.val_and] using this) hne⟩
      · dsimp only
        rw [ite_eq_right (fun h => by rw [hecn] at h; exact absurd h.2.1 (by simp))]
      · intro h; rw [hstamps] at h; cases h
      · intro _
        exact ⟨hb, hba⟩
      · have hrec : row.incarnation.congestion.recovery = .None := by
          cases hr : row.incarnation.congestion.recovery <;> simp_all
        rw [hend]
        simp [timerResentEndAfter, hrec]
    · exact hsc sc hb hba hend
  · exact hsc _ limits.1 limits.2.1 limits.2.2

/-- The native cold send updates the timer retransmission frontier unless
initial-window-only work returns before the cold tail. -/
theorem sent_cold_timer_end_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row') :
    row'.incarnation.send_cold.timer_resent_end.val =
      if row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
          row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 then
        row.incarnation.send_cold.timer_resent_end.val
      else timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq
        prev_max endSeq row.incarnation.send.window (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  have tailEnd : ∀ (c c' : conn.Conn B E),
      sentColdTail bR bM eR eM c plan prev_max endSeq now = ok c' →
      c'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una c.incarnation.send.iss plan.seq prev_max endSeq c.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    intro c c' h
    obtain ⟨next, hrun, hrest⟩ := sent_cold_tail_spec bR bM eR eM c plan prev_max endSeq now
    obtain rfl := ok_inj (hrun.symm.trans h)
    exact hrest.timer_resent_end
  rw [sent_cold_eq] at run
  have hlt := (scLimited_frame row plan prev_max).2.2
  by_cases iw : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8
  · rw [ite_eq_left (bne_iff_ne.mpr iw)] at run
    by_cases tx : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
    · rw [ite_eq_left tx] at run
      obtain rfl := ok_inj run
      rw [ite_eq_left ⟨iw, tx⟩]
      exact congrArg UScalar.val hlt
    · rw [ite_eq_right tx] at run
      rw [ite_eq_right (fun quiet => tx quiet.2)]
      have hend := tailEnd _ _ run
      dsimp only at hend
      have frame : ({ scLimited row plan prev_max with
        iw_sent := (scIW row plan prev_max endSeq).iw_sent } : conn.SendCold).timer_resent_end =
          row.incarnation.send_cold.timer_resent_end := hlt
      rw [timerResentEndAfter_congr (congrArg UScalar.val frame)] at hend
      exact hend
  · rw [ite_eq_right (fun bit => iw (bne_iff_ne.mp bit))] at run
    rw [ite_eq_right (fun quiet => iw quiet.1)]
    have hend := tailEnd _ _ run
    dsimp only at hend
    rw [timerResentEndAfter_congr (congrArg UScalar.val hlt)] at hend
    exact hend

/-- With cold transmission work enabled, the native post-send tail records
exactly the contiguous timer retransmission end. -/
theorem sent_cold_timer_end {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (tx : row.incarnation.cold_mask &&& conn.COLD_TX ≠ 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row') :
    row'.incarnation.send_cold.timer_resent_end.val =
      timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
        (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  simpa only [tx, and_false, ↓reduceIte] using
    sent_cold_timer_end_readback bR bM eR eM row row' plan prev_max endSeq now run

#print axioms sent_cold_timer_end_readback
#print axioms sent_cold_timer_end

#print axioms sent_cold_spec
end TcpLayerTopTimersEmitSent
