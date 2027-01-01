import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Arrive.EnterSackRecovery

/-! # TcpLayerTopDataGeneralGoReactCong: the SACK entry into fast recovery (RFC 6675 section 5) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

/-! ## The SACK entry into fast recovery (RFC 6675 section 5) -/

section SackEntry

open TcpLayerArrive (bind_ok_inv ok_inj)

open TcpLayerTopCloseArriveUnaSpec (PrevLossCap isCubic)

open TcpLayerAcceptable (ok_of_spec)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion values a native SACK entry leaves, against the row `row`
it ran on: the row was outside recovery with `recover` covered and data in
flight, the scoreboard's lost edge lies above SND.UNA (RFC 6675 section 4
`IsLost(SND.UNA + 1)` on the bounded scoreboard), and the new values enter
fast recovery at SND.MAX with ssthresh at most the loss threshold of the
flight less the Limited Transmit octets (RFC 5681 equation (4), RFC 3042).
cwnd is at most ssthresh, or at most the old cwnd when ECN-Echo clamps it,
and the successive-loss cap of RFC 5681 section 4.3 holds when SND.UNA lies
in the previous loss window. -/
def SackEntryCong (row : conn.Conn B E) (sacked : assemble.Runs E) (next : congestion.Congestion) :
    Prop :=
  row.congestion.recovery = .None ∧ row.congestion.recover.val ≤ row.send.una.val - 1 ∧
  row.send.una.val < row.send.max.val ∧
  (3 ≤ row.send_cold.sack_dups.val ∨
    ∃ edge, assemble.Runs.lost_edge eR eM sacked row.congestion.mss = ok edge ∧
      row.send.una.val < edge.val) ∧
  next.recovery = .Fast ∧ next.mss = row.congestion.mss ∧
  next.recover.val = row.send.max.val - 1 ∧
  next.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
    (row.send.max.val - row.send.una.val - row.send_cold.limited_sent.val)
    row.congestion.mss.val ∧
  next.cwnd.val ≤ next.ssthresh.val ∧
  (PrevLossCap row = true →
    next.ssthresh.val ≤ max (row.congestion.ssthresh.val - 1) (2 * row.congestion.mss.val) ∧
    next.cwnd.val ≤ (match row.settings.algorithm with
      | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
      | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
        then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val))

/-- `enter_sack_recovery` keeps the row, or enters fast recovery with the
values `SackEntryCong` names. It keeps the scoreboard, the send sequence
variables and the settings either way. Read from the translated code. -/
private theorem enter_sack_recovery_cong_and_floor {row next : conn.Conn B E}
    {ece ended newSack : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next) :
    (∃ row1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
      next.state = row.state ∧
      (next = row1 ∨ (SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked next.congestion ∧
        (next.cc.cubic.epoch_active = false ∨
          (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic))))) ∧
    (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
      next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
      (row.congestion.mss.val ≤ row.congestion.cwnd.val →
        next.congestion.mss.val ≤ next.congestion.cwnd.val)) := by
  have keptStep {row1 : conn.Conn B E}
      (hdup : TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1) (h : next = row1) :
      (∃ r1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack r1 ∧
        next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
        next.state = row.state ∧
        (next = r1 ∨ (SackEntryCong (eR := eR) (eM := eM) r1 r1.sacked next.congestion ∧
          (next.cc.cubic.epoch_active = false ∨
            (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic))))) ∧
      (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
        next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
        (row.congestion.mss.val ≤ row.congestion.cwnd.val →
          next.congestion.mss.val ≤ next.congestion.cwnd.val)) := by
    subst h
    obtain ⟨dups0, mask0, hr1⟩ := hdup.exists_shape
    subst hr1
    exact ⟨⟨_, hdup, rfl, rfl, rfl, rfl, Or.inl rfl⟩, fun ss => ⟨ss, id⟩⟩
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM run with
  | inRecovery notNone => exact keptStep (.keep (Or.inl notNone)) rfl
  | beforeRecover _ dupStep _ _ => exact keptStep dupStep rfl
  | noFlight _ _ _ emptyFlight => exact keptStep (.keep (Or.inr (Or.inr (Or.inl emptyFlight)))) rfl
  | noLostEdge _ dupStep _ _ _ _ _ _ => exact keptStep dupStep rfl
  | @entered unaPrev edge flight dataFlight maxPrev cg cc row1 self1 self3 self4 _
      hr dupStep unaPrevOk pastRecover inFlight edgeOk triggered flightRun dataRun
      ccStep capRun clearRun recRun budgetRun refreshRun =>
  obtain ⟨dups0, mask0, hrow1⟩ := dupStep.exists_shape
  subst hrow1
  have prevVal : unaPrev.val = row.send.una.val - 1 := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
    rw [ok_inj (unaPrevOk.symm.trans fRun)]; exact fVal
  have flightVal : flight.val = row.send.max.val - row.send.una.val := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max row.incarnation.send.una
    have same : congestion.flight row.incarnation.send.una row.incarnation.send.max = ok f := fRun
    rw [same] at flightRun
    rw [← ok_inj flightRun]; exact fVal
  have dataVal : dataFlight.val = flight.val - row.send_cold.limited_sent.val := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec flight row.incarnation.send_cold.limited_sent
    rw [fRun] at dataRun
    rw [← ok_inj dataRun]; exact fVal
  have recVal : maxPrev.val = row.send.max.val - 1 := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max 1#u64
    rw [fRun] at recRun
    rw [← ok_inj recRun]; exact fVal
  have start : cg.mss = row.congestion.mss ∧ cg.ssthresh.val =
      lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val row.congestion.mss.val := by
    cases ccStep with
    | @reno threshold hAlg hTh =>
      obtain ⟨th', thRun, thVal⟩ :=
        TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec dataFlight
          row.incarnation.congestion.mss hmss
      rw [thRun] at hTh
      obtain rfl := ok_inj hTh
      refine ⟨rfl, ?_⟩
      show th'.val = _
      rw [thVal, hAlg]; simp [isCubic, lossThresholdFor, lossThreshold]
    | @cubic _ cb hAlg hLoss =>
      obtain ⟨cg', cb', lossRun, lossMss, -, -, -, -, -, lossTh, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_on_loss_total_spec
          { row.incarnation.congestion with recovery := congestion.Recovery.None }
          row.incarnation.cc.cubic dataFlight hmss
      have hrecEq : { row.incarnation.congestion with recovery := congestion.Recovery.None } =
          row.incarnation.congestion := by
        cases hc : row.incarnation.congestion
        rw [hc] at hr; cases hr; rfl
      rw [hrecEq] at lossRun
      change congestion.cubic_on_loss row.incarnation.congestion row.incarnation.cc.cubic dataFlight = ok (cg, cb) at hLoss
      rw [lossRun] at hLoss
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hLoss)
      refine ⟨lossMss, ?_⟩
      rw [lossTh, hAlg]; simp [isCubic, lossThresholdFor, Nat.mul_comm 7]
  have epochStep : cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ cc.cubic = row.cc.cubic) := by
    cases ccStep with
    | @reno _ hAlg _ => exact Or.inr ⟨hAlg, rfl⟩
    | @cubic _ cb _ hLoss =>
      change congestion.cubic_on_loss row.incarnation.congestion row.incarnation.cc.cubic dataFlight = ok (cg, cb) at hLoss
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ :=
        TcpLayerCubic.cubic_on_loss_rfc _ cg row.cc.cubic cb dataFlight hLoss
      exact Or.inl stopped
  let row1' : conn.Conn B E := { row with
    incarnation := { row.incarnation with
      cold_mask := mask0,
      send_cold := { row.incarnation.send_cold with sack_dups := dups0 } } }
  let capped := TcpEffect.enterSackCapSsthresh row1' ece cg
  have thresholdFacts : capped.mss = row.congestion.mss ∧ capped.ssthresh.val ≤ cg.ssthresh.val := by
    dsimp only [capped, TcpEffect.enterSackCapSsthresh]
    cases ece
    · exact ⟨start.1, le_rfl⟩
    · refine ⟨start.1, ?_⟩
      change (TcpEffect.lesser cg.ssthresh row1'.incarnation.congestion.ssthresh).val ≤ cg.ssthresh.val
      rw [TcpEffect.lesser_val]
      exact Nat.min_le_left _ _
  have cappedFloor (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val) :
      row.congestion.mss.val ≤ capped.ssthresh.val := by
    have startFloor : row.congestion.mss.val ≤ cg.ssthresh.val := by
      rw [start.2]
      cases isCubic row.settings.algorithm <;> simp [lossThresholdFor, lossThreshold] <;> omega
    dsimp only [capped, TcpEffect.enterSackCapSsthresh]
    cases ece
    · exact startFloor
    · change row.congestion.mss.val ≤ (TcpEffect.lesser cg.ssthresh row1'.incarnation.congestion.ssthresh).val
      rw [TcpEffect.lesser_val]
      exact le_min startFloor ss
  let entered := TcpEffect.enterSackPreCap row1' ece ended cg cc
  have capFacts : self1.sacked = row.sacked ∧ self1.send = row.send ∧
      self1.settings = row.settings ∧ self1.state = row.state ∧
      self1.congestion =
        { capped with cwnd := self1.congestion.cwnd, ssthresh := self1.congestion.ssthresh } ∧
      self1.congestion.ssthresh.val ≤ capped.ssthresh.val ∧
      self1.congestion.cwnd.val ≤ self1.congestion.ssthresh.val ∧
      (PrevLossCap row = true →
        self1.congestion.ssthresh.val ≤
          max (row.congestion.ssthresh.val - 1) (2 * row.congestion.mss.val) ∧
        self1.congestion.cwnd.val ≤ (match row.settings.algorithm with
          | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
          | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
            then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val)) ∧
      self1.cc = cc ∧
      (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
        row.congestion.mss.val ≤ self1.congestion.ssthresh.val ∧
        (row.congestion.mss.val ≤ row.congestion.cwnd.val →
          row.congestion.mss.val ≤ self1.congestion.cwnd.val)) := by
    change arrive.Conn.cap_successive_loss iR iM eR eM entered row.incarnation.send.una
      row.incarnation.congestion.cwnd row.incarnation.congestion.ssthresh = ok self1 at capRun
    unfold arrive.Conn.cap_successive_loss at capRun
    by_cases outside : (((entered.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (row.incarnation.send.una < entered.incarnation.send_cold.prev_loss_start)) ||
        (row.incarnation.send.una >= entered.incarnation.send_cold.prev_loss_end)) = true
    · simp only [outside, ↓reduceIte] at capRun
      obtain rfl := (ok_inj capRun).symm
      have off : PrevLossCap row = false := by
        simp only [entered, TcpEffect.enterSackPreCap, row1', Bool.or_eq_true, decide_eq_true_eq] at outside
        unfold PrevLossCap
        rcases outside with (z | lo) | hi
        · simp [z]
        · simp [not_le.mpr lo]
        · simp [not_lt.mpr hi]
      exact ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, (fun h => by rw [off] at h; cases h),
        rfl, fun ss => ⟨cappedFloor ss, fun _ => cappedFloor ss⟩⟩
    · simp only [outside, Bool.false_eq_true, ↓reduceIte] at capRun
      have on : PrevLossCap row = true := by
        simp only [entered, TcpEffect.enterSackPreCap, row1', Bool.or_eq_true, decide_eq_true_eq,
          not_or, not_lt, not_le] at outside
        unfold PrevLossCap
        simp [outside.1.1, outside.1.2, outside.2]
      obtain ⟨i, iRun, iVal⟩ :=
        TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.congestion.ssthresh 1#u64
      rw [iRun, bind_ok] at capRun
      obtain ⟨i1, i1Run, capRun⟩ := bind_ok_inv capRun
      have i1Val : i1.val = 2 * row.congestion.mss.val := by
        have mssEq : entered.incarnation.congestion.mss = row.congestion.mss := thresholdFacts.1
        rw [mssEq] at i1Run
        obtain ⟨v, vRun, vVal⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64)
          (y := row.incarnation.congestion.mss) (by
            have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
              rw [UScalar.max_def]; simp [UScalarTy.numBits]
            have hm' : row.incarnation.congestion.mss.val ≤ 65535 := hmss
            rw [hmax]; change 2 * row.incarnation.congestion.mss.val ≤ _; omega))
        rw [vRun] at i1Run
        rw [← ok_inj i1Run, vVal]; rfl
      obtain ⟨th, thRun, capRun⟩ := bind_ok_inv capRun
      have thVal := TcpEffect.max64_val thRun
      obtain ⟨⟨alg, w⟩, wRun, capRun⟩ := bind_ok_inv capRun
      have wFacts : alg = row.settings.algorithm ∧ w.val = (match row.settings.algorithm with
          | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
          | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
            then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val) := by
        change (match row.settings.algorithm with
          | .Reno => _
          | .Cubic => _) = ok (alg, w) at wRun
        have mssEq : entered.incarnation.congestion.mss = row.congestion.mss := thresholdFacts.1
        cases algorithm : row.settings.algorithm <;> rw [algorithm] at wRun
        · obtain ⟨q, qRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨m, mRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
          refine ⟨rfl, ?_⟩
          have mVal := TcpEffect.max64_val mRun
          obtain ⟨q', qRun', qVal'⟩ := UScalar.div_spec (x := row.incarnation.congestion.cwnd)
            (y := 2#u64) (by decide)
          rw [qRun'] at qRun
          obtain rfl := ok_inj qRun
          rw [mVal, qVal', mssEq]; rfl
        · obtain ⟨d, dRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
          refine ⟨rfl, ?_⟩
          rw [mssEq] at dRun
          by_cases big : row.incarnation.congestion.cwnd > row.incarnation.congestion.mss
          · simp only [big, ↓reduceIte] at dRun
            have bigv : row.congestion.cwnd.val > row.congestion.mss.val := big
            have bigi : row.incarnation.congestion.cwnd.val > row.incarnation.congestion.mss.val := big
            obtain ⟨d', dRun', dVal'⟩ := ok_of_spec (UScalar.sub_spec
              (x := row.incarnation.congestion.cwnd) (y := 1#u64) (by
                change 1 ≤ row.incarnation.congestion.cwnd.val; omega))
            rw [dRun'] at dRun
            rw [← ok_inj dRun, dVal'.1]
            simp only [bigv, ↓reduceIte]; rfl
          · simp only [big, ↓reduceIte] at dRun
            have smallv : ¬ row.congestion.cwnd.val > row.congestion.mss.val := big
            rw [← ok_inj dRun]
            simp only [smallv, ↓reduceIte]
      obtain ⟨s2, s2Run, capRun⟩ := bind_ok_inv capRun
      obtain ⟨s3, s3Run, capRun⟩ := bind_ok_inv capRun
      have s2Val := TcpEffect.min64_val s2Run
      have s3Val := TcpEffect.min64_val s3Run
      obtain rfl := (ok_inj capRun).symm
      have algEq : ({ entered.settings with algorithm := alg } : conn.Settings) = row.settings := by
        dsimp only [entered, TcpEffect.enterSackPreCap, row1']
        rw [wFacts.1]
      refine ⟨rfl, rfl, algEq, rfl, rfl, ?_, ?_, (fun _ => ⟨?_, ?_⟩), rfl, ?_⟩
      · change s2.val ≤ capped.ssthresh.val
        rw [s2Val]; exact Nat.min_le_left _ _
      · change s3.val ≤ s2.val
        rw [s3Val]; exact Nat.min_le_left _ _
      · change s2.val ≤ _
        rw [s2Val, thVal, iVal, i1Val]
        exact (Nat.min_le_right _ _).trans (le_of_eq rfl)
      · change s3.val ≤ _
        rw [s3Val, ← wFacts.2]; exact Nat.min_le_right _ _
      · intro ss
        change row.congestion.mss.val ≤ s2.val ∧ (_ → row.congestion.mss.val ≤ s3.val)
        have ssFloor : row.congestion.mss.val ≤ s2.val := by
          rw [s2Val, thVal, i1Val]
          refine le_min (cappedFloor ss) ?_
          exact (by omega : row.congestion.mss.val ≤ 2 * row.congestion.mss.val).trans (Nat.le_max_right _ _)
        refine ⟨ssFloor, fun cw => ?_⟩
        rw [s3Val, wFacts.2]
        refine le_min ssFloor ?_
        cases row.settings.algorithm
        · exact Nat.le_max_right _ _
        · dsimp only
          split_ifs <;> omega
  obtain ⟨c1sacked, c1send, c1settings, c1state, c1shape, c1ss, c1cw, c1cap, c1cc, c1floor⟩ := capFacts
  let self2 := TcpEffect.enterSackCapCwnd row1' self1 ece
  have eceFacts : self2.sacked = row.sacked ∧ self2.send = row.send ∧
      self2.settings = row.settings ∧ self2.state = row.state ∧
      self2.congestion =
        { capped with cwnd := self2.congestion.cwnd, ssthresh := self2.congestion.ssthresh } ∧
      self2.congestion.ssthresh.val ≤ self1.congestion.ssthresh.val ∧
      self2.congestion.cwnd.val ≤ self1.congestion.cwnd.val ∧
      self2.congestion.cwnd.val ≤ self2.congestion.ssthresh.val ∧ self2.cc = cc ∧
      (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
        row.congestion.mss.val ≤ self2.congestion.ssthresh.val ∧
        (row.congestion.mss.val ≤ row.congestion.cwnd.val →
          row.congestion.mss.val ≤ self2.congestion.cwnd.val)) := by
    dsimp only [self2, TcpEffect.enterSackCapCwnd]
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨c1sacked, c1send, c1settings, c1state, c1shape, le_rfl, le_rfl, c1cw, c1cc, c1floor⟩
    · simp only [↓reduceIte]
      refine ⟨c1sacked, c1send, c1settings, c1state, ?_, le_rfl, ?_, ?_, c1cc, ?_⟩
      · have h1 := congrArg (fun c : congestion.Congestion => { c with cwnd := TcpEffect.lesser self1.incarnation.congestion.cwnd row1'.incarnation.congestion.cwnd }) c1shape
        exact h1
      · rw [TcpEffect.lesser_val]; exact Nat.min_le_left _ _
      · rw [TcpEffect.lesser_val]; exact (Nat.min_le_left _ _).trans c1cw
      · intro ss
        refine ⟨(c1floor ss).1, fun cw => ?_⟩
        rw [TcpEffect.lesser_val]
        exact le_min ((c1floor ss).2 cw) cw
  obtain ⟨c2sacked, c2send, c2settings, c2state, c2shape, c2ss, c2cw, c2win, c2cc, c2floor⟩ := eceFacts
  have clearFacts : self3.sacked = self2.sacked ∧ self3.send = self2.send ∧
      self3.settings = self2.settings ∧ self3.state = self2.state ∧
      self3.congestion = self2.congestion ∧ self3.cc = cc := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    rw [← ok_inj clearRun]; exact ⟨rfl, rfl, rfl, rfl, rfl, c2cc⟩
  obtain ⟨budget, budgetShape⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM (TcpEffect.enterSackPreBudget self3 flight maxPrev)
    flight row.incarnation.send.una row.incarnation.send.max
  rw [budgetShape] at budgetRun
  have e4 := ok_inj budgetRun
  obtain ⟨mask, maskRun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    (TcpEffect.enterSackPreRefresh row self4)
  rw [maskRun] at refreshRun
  obtain rfl := (ok_inj refreshRun).symm
  subst e4
  have cong3 := clearFacts.2.2.2.2.1
  refine ⟨⟨row1', dupStep, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩, fun ss => ?_⟩
  · exact clearFacts.1.trans c2sacked
  · exact clearFacts.2.1.trans c2send
  · exact clearFacts.2.2.1.trans c2settings
  · exact clearFacts.2.2.2.1.trans c2state
  · have notReached : row.congestion.recover.val ≤ row.send.una.val - 1 := by
      have : row.congestion.recover.val ≤ unaPrev.val := pastRecover; omega
    have trig : 3 ≤ dups0.val ∨
        ∃ e, assemble.Runs.lost_edge eR eM row.sacked row.congestion.mss = ok e ∧
          row.send.una.val < e.val := by
      rcases triggered with h3 | hlt
      · exact Or.inl h3
      · exact Or.inr ⟨edge, edgeOk, hlt⟩
    refine ⟨hr, notReached, inFlight, trig, rfl, ?_, ?_, ?_, ?_, fun cap => ?_⟩
    · change self3.congestion.mss = _
      rw [cong3, c2shape]; exact thresholdFacts.1
    · change maxPrev.val = _; exact recVal
    · change self3.congestion.ssthresh.val ≤ _
      rw [cong3]
      refine c2ss.trans (c1ss.trans (thresholdFacts.2.trans ?_))
      rw [start.2, dataVal, flightVal]
    · change self3.congestion.cwnd.val ≤ self3.congestion.ssthresh.val
      rw [cong3]; exact c2win
    · obtain ⟨capSs, capCw⟩ := c1cap cap
      change self3.congestion.ssthresh.val ≤ _ ∧ self3.congestion.cwnd.val ≤ _
      rw [cong3]
      exact ⟨c2ss.trans capSs, c2cw.trans capCw⟩
  · change self3.cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ self3.cc.cubic = row.cc.cubic)
    rw [clearFacts.2.2.2.2.2]
    exact epochStep
  · change self3.congestion.mss.val ≤ self3.congestion.ssthresh.val ∧
      (_ → self3.congestion.mss.val ≤ self3.congestion.cwnd.val)
    have mss : self2.congestion.mss = row.congestion.mss := by rw [c2shape]; exact thresholdFacts.1
    rw [cong3, mss]
    exact c2floor ss

theorem enter_sack_recovery_cong_with_epoch {row next : conn.Conn B E} {ece ended newSack : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next) :
    ∃ row1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
      next.state = row.state ∧
      (next = row1 ∨ (SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked next.congestion ∧
        (next.cc.cubic.epoch_active = false ∨
          (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic)))) :=
  (enter_sack_recovery_cong_and_floor hmss run).1

/-- SACK recovery entry keeps the slow-start threshold and congestion-window floors. -/
theorem enter_sack_recovery_floor {row next : conn.Conn B E} {ece ended newSack : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next)
    (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val) :
    next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
    (row.congestion.mss.val ≤ row.congestion.cwnd.val →
      next.congestion.mss.val ≤ next.congestion.cwnd.val) :=
  (enter_sack_recovery_cong_and_floor hmss run).2 ss

theorem enter_sack_recovery_cong {row next : conn.Conn B E} {ece ended newSack : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next) :
    ∃ row1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
      next.state = row.state ∧
      (next = row1 ∨ SackEntryCong (eR := eR) (eM := eM) row1 row1.sacked next.congestion) := by
  obtain ⟨row1, dup, sacked, send, settings, state, step⟩ := enter_sack_recovery_cong_with_epoch hmss run
  exact ⟨row1, dup, sacked, send, settings, state, step.imp_right And.left⟩

#print axioms enter_sack_recovery_cong

/-- With no duplicate SACK counted before it, the check for SACK recovery keeps the row but its count and
cold mask, or enters recovery on the lost edge of the row's own scoreboard. -/
theorem enter_sack_recovery_fresh {row next : conn.Conn B E} {ece ended newSack : Bool}
    (hmss : row.congestion.mss.val ≤ 65535) (zero : row.send_cold.sack_dups = 0#u8)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next) :
    next.state = row.state ∧ next.send = row.send ∧ next.sacked = row.sacked ∧
      ((∃ dups mask, next = { row with
          incarnation := { row.incarnation with
            cold_mask := mask,
            send_cold := { row.send_cold with sack_dups := dups } } }) ∨
        (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
          (next.cc.cubic.epoch_active = false ∨
            (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic)))) := by
  obtain ⟨row1, dupStep, sacked, send, _, state, outcome⟩ := enter_sack_recovery_cong_with_epoch hmss run
  refine ⟨state, send, sacked, ?_⟩
  obtain ⟨dups1, mask1, hrow1⟩ := dupStep.exists_shape
  have few : row1.send_cold.sack_dups.val ≤ 1 := by
    cases dupStep with
    | keep _ => rw [zero]; decide
    | @bump_inc nextDups _ _ _ _ _ _ hadd hrefresh =>
      obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (TcpEffect.enterSackDupRow row nextDups)
      have shape := Library.ok_inj (hrefresh.symm.trans hm0)
      have sum := UScalar.add_equiv row.send_cold.sack_dups 1#u8
      rw [hadd] at sum
      simp only [Result.match.ok] at sum
      have value : nextDups.val = row.send_cold.sack_dups.val + (1#u8 : U8).val := sum.2.1
      rw [zero] at value
      rw [shape]
      exact Nat.le_of_eq value
    | @bump_cap _ _ _ _ _ _ hrefresh =>
      obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
        (TcpEffect.enterSackDupRow row row.incarnation.send_cold.sack_dups)
      rw [Library.ok_inj (hrefresh.symm.trans hm0)]
      change row.send_cold.sack_dups.val ≤ 1
      rw [zero]
      decide
  rcases outcome with same | ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, epoch⟩
  · rw [same, hrow1]
    exact Or.inl ⟨dups1, mask1, rfl⟩
  · have edge := s4.resolve_left (by omega)
    rw [hrow1] at s1 s2 s3 edge s6 s7 s8 s10
    exact Or.inr ⟨⟨s1, s2, s3, Or.inr edge, s5, s6, s7, s8, s9, s10⟩, epoch⟩

end SackEntry

end TcpLayerTopDataGeneralGoReactCong
