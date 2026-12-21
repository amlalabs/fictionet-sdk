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
import TcpLayer.Effect.Output.InitialSegmentsSent
import TcpLayer.Effect.Congestion.InitialWindowSegments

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

/-- Any successful run of `sent_cold` has evaluated `sentColdCounted`. -/
theorem sent_cold_counted {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row out : conn.Conn B E} {plan : output.Plan} {prev_max endSeq now : U64}
    (h : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok out) :
    ∃ counted, TcpEffect.sentColdCounted bR bM eR eM row = ok counted := by
  cases (TcpEffect.sent_cold_effect bR bM eR eM row plan prev_max endSeq now out).mp h with
  | iw_only hlim _ _ | iw_and_tx hlim _ _ _ | no_iw hlim _ _ =>
    cases hlim with
    | taken hcnt _ _ _ => exact ⟨_, hcnt⟩
    | kept hcnt _ _ => exact ⟨_, hcnt⟩

/-- `sentColdCounted` is total whenever `send.iss < U64.max`. -/
theorem sent_cold_counted_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hiss : row.incarnation.send.iss.val < U64.max) :
    ∃ counted, TcpEffect.sentColdCounted bR bM eR eM row = ok counted := by
  unfold TcpEffect.sentColdCounted
  by_cases hcred : row.incarnation.send_cold.limited_credit > 0#u8
  · simp only [hcred, ↓reduceIte]
    rw [TcpEffect.initial_segments_sent_eq]
    have hseg : ∃ s, (if TcpEffect.sendableSingleIwSeg row then ok 1#u64
        else congestion.initial_window_segments row.incarnation.congestion.mss) = ok s := by
      cases hs : TcpEffect.sendableSingleIwSeg row with
      | true => exact ⟨1#u64, rfl⟩
      | false => exact ⟨_, TcpEffect.Congestion.initial_window_segments_eq _⟩
    obtain ⟨s, hs⟩ := hseg
    have hbound : row.incarnation.send.iss.val + (1#u64 : U64).val ≤ UScalar.max .U64 := by
      scalar_tac
    obtain ⟨iss1, hiss1, _⟩ := ok_of_spec (UScalar.add_spec hbound)
    exact ⟨TcpEffect.sendableIwCapGuard row iss1 s, by rw [hs, bind_ok, hiss1, bind_ok]⟩
  · simp only [hcred, ↓reduceIte]
    exact ⟨false, rfl⟩

set_option linter.auxLemma false in
/-- Cold transmission spends authorized Limited Transmit credit before the
initial-window count and the remaining transmit bookkeeping. -/
theorem sent_cold_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    {counted : Bool} (counted_ok : TcpEffect.sentColdCounted bR bM eR eM row = ok counted) :
    let sc := scLimited row plan prev_max counted
    let iwCounted := { sc with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
    output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now =
      if (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8 then
        if (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 then
          ok { row with incarnation.send_cold := iwCounted }
        else sentColdTail bR bM eR eM { row with incarnation.send_cold := iwCounted }
          plan prev_max endSeq now
      else sentColdTail bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now := by
  dsimp only
  let sc := scLimited row plan prev_max counted
  let iwCounted := { sc with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
  let outOctets := core.num.U64.saturating_sub prev_max row.incarnation.send.una
  have hflight : seq.sub0 prev_max row.incarnation.send.una = ok outOctets := rfl
  have hlim_run : TcpEffect.SentColdLimitedRun bR bM eR eM row plan prev_max
      (sc.limited_sent, sc.limited_credit) := by
    cases hg : TcpEffect.sentColdLimitedGuard row plan prev_max outOctets counted with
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
          (plan.seq = prev_max)) && ((outOctets ≥ row.incarnation.congestion.cwnd) || counted)) = true := by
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
      exact .taken counted_ok hflight hg run
    | false =>
      have hspend : ((((row.incarnation.send_cold.limited_credit > 0#u8) && (plan.text > 0#u64)) &&
          (plan.seq = prev_max)) && ((outOctets ≥ row.incarnation.congestion.cwnd) || counted)) = false := by
        unfold TcpEffect.sentColdLimitedGuard at hg
        exact hg
      have hls : sc.limited_sent = row.incarnation.send_cold.limited_sent := by
        dsimp only [sc, scLimited]
        rw [hspend]; rfl
      have hlc : sc.limited_credit = row.incarnation.send_cold.limited_credit := by
        dsimp only [sc, scLimited]
        rw [hspend]; rfl
      rw [hls, hlc]
      exact .kept counted_ok hflight hg
  have hiw_eq : TcpEffect.sentColdIwSent row plan prev_max endSeq =
      (scIW row plan prev_max endSeq).iw_sent := by
    unfold TcpEffect.sentColdIwSent scIW
    split <;> rfl
  have hbase_sc : TcpEffect.sentColdBaseRow row sc.limited_sent sc.limited_credit
      row.incarnation.send_cold.iw_sent = { row with incarnation.send_cold := sc } := rfl
  have hbase_counted : TcpEffect.sentColdBaseRow row sc.limited_sent sc.limited_credit
      (TcpEffect.sentColdIwSent row plan prev_max endSeq) =
      { row with incarnation.send_cold := iwCounted } := by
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
        sentColdTail_to_txRun bR bM eR eM { row with incarnation.send_cold := iwCounted }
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


end TcpLayerTopTimersEmitSent
