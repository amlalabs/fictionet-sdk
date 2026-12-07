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
  (∃ edge, assemble.Runs.lost_edge eR eM sacked row.congestion.mss = ok edge ∧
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
private theorem enter_sack_recovery_cong_and_floor {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    (next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
    next.state = row.state ∧
    (next = row ∨ (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
      (next.cc.cubic.epoch_active = false ∨
        (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic))))) ∧
    (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
      next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
      (row.congestion.mss.val ≤ row.congestion.cwnd.val →
        next.congestion.mss.val ≤ next.congestion.cwnd.val)) := by
  unfold arrive.Conn.enter_sack_recovery at run
  have kept (h : next = row) :
      (next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
      next.state = row.state ∧
      (next = row ∨ (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
      (next.cc.cubic.epoch_active = false ∨
        (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic))))) ∧
      (row.congestion.mss.val ≤ row.congestion.ssthresh.val →
        next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
        (row.congestion.mss.val ≤ row.congestion.cwnd.val →
          next.congestion.mss.val ≤ next.congestion.cwnd.val)) := by
    subst h; exact ⟨⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩, fun ss => ⟨ss, id⟩⟩
  cases hr : row.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | None =>
  simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
  obtain ⟨prev, prevRun, prevVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
  rw [prevRun, bind_ok] at run
  by_cases reached : prev < row.incarnation.congestion.recover
  · simp only [reached, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [reached, ↓reduceIte] at run
  by_cases empty : row.incarnation.send.una >= row.incarnation.send.max
  · simp only [empty, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [empty, ↓reduceIte] at run
  obtain ⟨edge, edgeRun, run⟩ := bind_ok_inv run
  by_cases atEdge : edge ≤ row.incarnation.send.una
  · simp only [atEdge, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [atEdge, ↓reduceIte] at run
  obtain ⟨exitRec, -, run⟩ := bind_ok_inv run
  obtain ⟨flight, flightRun, run⟩ := bind_ok_inv run
  obtain ⟨dataFlight, dataRun, run⟩ := bind_ok_inv run
  obtain ⟨⟨cg, cc⟩, startRun, run⟩ := bind_ok_inv run
  obtain ⟨capped, thresholdRun, run⟩ := bind_ok_inv run
  obtain ⟨self1, capRun, run⟩ := bind_ok_inv run
  obtain ⟨self2, eceRun, run⟩ := bind_ok_inv run
  obtain ⟨self3, clearRun, run⟩ := bind_ok_inv run
  obtain ⟨rec, recRun, run⟩ := bind_ok_inv run
  obtain ⟨self4, budgetRun, run⟩ := bind_ok_inv run
  -- the values the steps compute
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
  have recVal : rec.val = row.send.max.val - 1 := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max 1#u64
    rw [fRun] at recRun
    rw [← ok_inj recRun]; exact fVal
  have start : cg.mss = row.congestion.mss ∧ cg.ssthresh.val =
      lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val row.congestion.mss.val := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨threshold, thRun, thVal⟩ :=
        TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec dataFlight
          row.incarnation.congestion.mss hmss
      rw [thRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      refine ⟨rfl, ?_⟩
      show threshold.val = _
      rw [thVal]; simp [isCubic, lossThresholdFor, lossThreshold]
    · obtain ⟨cg', cb', lossRun, lossMss, -, -, -, -, -, lossTh, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_on_loss_total_spec
          { row.incarnation.congestion with recovery := congestion.Recovery.None }
          row.incarnation.cc.cubic dataFlight hmss
      rw [lossRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      refine ⟨lossMss, ?_⟩
      rw [lossTh]; simp [isCubic, lossThresholdFor, Nat.mul_comm 7]
  have epochStep : cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ cc.cubic = row.cc.cubic) := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨_, _, startRun⟩ := bind_ok_inv startRun
      have eq := (Prod.mk.inj (ok_inj startRun)).2
      exact Or.inr ⟨rfl, congrArg conn.Cc.cubic eq.symm⟩
    · obtain ⟨⟨cgLoss, cb⟩, loss, startRun⟩ := bind_ok_inv startRun
      have ccEq := (Prod.mk.inj (ok_inj startRun)).2
      rw [← ccEq]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ :=
        TcpLayerCubic.cubic_on_loss_rfc _ cgLoss row.cc.cubic cb dataFlight loss
      exact Or.inl stopped
  have thresholdFacts : capped.mss = row.congestion.mss ∧ capped.ssthresh.val ≤ cg.ssthresh.val := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      exact ⟨start.1, le_rfl⟩
    · simp only [↓reduceIte] at thresholdRun
      obtain ⟨threshold, minRun, thresholdRun⟩ := bind_ok_inv thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      refine ⟨start.1, ?_⟩
      change threshold.val ≤ cg.ssthresh.val
      rw [TcpEffect.min64_val minRun]
      exact Nat.min_le_left _ _
  have cappedFloor (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val) :
      row.congestion.mss.val ≤ capped.ssthresh.val := by
    have startFloor : row.congestion.mss.val ≤ cg.ssthresh.val := by
      rw [start.2]
      cases isCubic row.settings.algorithm <;> simp [lossThresholdFor, lossThreshold] <;> omega
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at thresholdRun
      rw [← ok_inj thresholdRun]
      exact startFloor
    · simp only [↓reduceIte] at thresholdRun
      obtain ⟨threshold, minRun, thresholdRun⟩ := bind_ok_inv thresholdRun
      rw [← ok_inj thresholdRun]
      change row.congestion.mss.val ≤ threshold.val
      rw [TcpEffect.min64_val minRun]
      exact le_min startFloor ss
  -- the successive-loss cap
  let entered : conn.Conn B E := { row with
    incarnation.congestion := { capped with cwnd := capped.ssthresh }, incarnation.cc := cc,
    recovery_exit := exitRec }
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
        simp only [entered, Bool.or_eq_true, decide_eq_true_eq] at outside
        unfold PrevLossCap
        rcases outside with (z | lo) | hi
        · simp [z]
        · simp [not_le.mpr lo]
        · simp [not_lt.mpr hi]
      exact ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, (fun h => by rw [off] at h; cases h),
        rfl, fun ss => ⟨cappedFloor ss, fun _ => cappedFloor ss⟩⟩
    · simp only [outside, Bool.false_eq_true, ↓reduceIte] at capRun
      have on : PrevLossCap row = true := by
        simp only [entered, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at outside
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
      have algEq : ({ row.settings with algorithm := alg } : conn.Settings) = row.settings := by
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
  -- the ECN-Echo clamp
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
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at eceRun
      obtain rfl := (ok_inj eceRun).symm
      exact ⟨c1sacked, c1send, c1settings, c1state, c1shape, le_rfl, le_rfl, c1cw, c1cc, c1floor⟩
    · simp only [↓reduceIte] at eceRun
      obtain ⟨cwnd, minRun, eceRun⟩ := bind_ok_inv eceRun
      obtain rfl := (ok_inj eceRun).symm
      have cwndVal := TcpEffect.min64_val minRun
      -- the clamp lowers cwnd only: cwnd <= self1's cwnd <= self1's ssthresh, kept
      refine ⟨c1sacked, c1send, c1settings, c1state, ?_, le_rfl, ?_, ?_, c1cc, ?_⟩
      · have c1shape' : self1.incarnation.congestion = _ := c1shape
        change { self1.incarnation.congestion with cwnd := cwnd } = _
        rw [c1shape']
      · change cwnd.val ≤ _
        rw [cwndVal]
        exact Nat.min_le_left _ _
      · change cwnd.val ≤ self1.incarnation.congestion.ssthresh.val
        rw [cwndVal]
        exact (Nat.min_le_left _ _).trans c1cw
      · intro ss
        refine ⟨(c1floor ss).1, fun cw => ?_⟩
        change row.congestion.mss.val ≤ cwnd.val
        rw [cwndVal]
        exact le_min ((c1floor ss).2 cw) cw
  obtain ⟨c2sacked, c2send, c2settings, c2state, c2shape, c2ss, c2cw, c2win, c2cc, c2floor⟩ := eceFacts
  -- clearing Limited Transmit keeps the congestion state
  have clearFacts : self3.sacked = self2.sacked ∧ self3.send = self2.send ∧
      self3.settings = self2.settings ∧ self3.state = self2.state ∧
      self3.congestion = self2.congestion ∧ self3.cc = cc := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, c2cc⟩
  obtain ⟨budget, budgetShape⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM
    { self3 with
      incarnation.congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast, recover := rec },
      incarnation.send_cold := { self3.incarnation.send_cold with
        loss_flight := flight, sack_resent := 0#u64 } }
    flight row.incarnation.send.una row.incarnation.send.max
  rw [budgetShape] at budgetRun
  have e4 := ok_inj budgetRun
  replace run := (TcpLayerArrive.sack_entry_refresh iR iM eR eM self4 row.incarnation.send.max row.incarnation.send.una).symm.trans run
  obtain ⟨mask, maskRun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { self4 with
      incarnation.resend := conn.Resend.First,
      incarnation.ecn := TcpLayerArrive.sackEntryEcn self4.incarnation.agreed.ecn
        self4.incarnation.ecn row.incarnation.send.max,
      incarnation.send_cold := { self4.incarnation.send_cold with rxt := row.incarnation.send.una } }
  rw [maskRun] at run
  obtain rfl := (ok_inj run).symm
  subst e4
  have cong3 := clearFacts.2.2.2.2.1
  refine ⟨?_, fun ss => ?_⟩
  swap
  · change self3.congestion.mss.val ≤ self3.congestion.ssthresh.val ∧
      (_ → self3.congestion.mss.val ≤ self3.congestion.cwnd.val)
    have mss : self2.congestion.mss = row.congestion.mss := by rw [c2shape]; exact thresholdFacts.1
    rw [cong3, mss]
    exact c2floor ss
  refine ⟨clearFacts.1.trans c2sacked, clearFacts.2.1.trans c2send,
    clearFacts.2.2.1.trans c2settings, clearFacts.2.2.2.1.trans c2state, Or.inr ⟨?_, ?_⟩⟩
  swap
  · change self3.cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ self3.cc.cubic = row.cc.cubic)
    rw [clearFacts.2.2.2.2.2]
    exact epochStep
  have notReached : row.congestion.recover.val ≤ row.send.una.val - 1 := by
    have : ¬ prev.val < row.congestion.recover.val := reached
    rw [prevVal] at this; exact Nat.le_of_not_lt this
  have flying : row.send.una.val < row.send.max.val := by
    have : ¬ row.send.max.val ≤ row.send.una.val := empty
    omega
  have lost : row.send.una.val < edge.val := by
    have : ¬ edge.val ≤ row.send.una.val := atEdge
    omega
  refine ⟨hr, notReached, flying, ⟨edge, edgeRun, lost⟩, rfl, ?_, ?_, ?_, ?_, fun cap => ?_⟩
  · change self3.congestion.mss = _
    rw [cong3, c2shape]; exact thresholdFacts.1
  · change rec.val = _; exact recVal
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

theorem enter_sack_recovery_cong_with_epoch {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
    next.state = row.state ∧
    (next = row ∨ (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
      (next.cc.cubic.epoch_active = false ∨
        (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic)))) :=
  (enter_sack_recovery_cong_and_floor hmss run).1

/-- SACK recovery entry keeps the slow-start threshold and congestion-window floors. -/
theorem enter_sack_recovery_floor {row next : conn.Conn B E} {ece ended : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val) :
    next.congestion.mss.val ≤ next.congestion.ssthresh.val ∧
    (row.congestion.mss.val ≤ row.congestion.cwnd.val →
      next.congestion.mss.val ≤ next.congestion.cwnd.val) :=
  (enter_sack_recovery_cong_and_floor hmss run).2 ss

theorem enter_sack_recovery_cong {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
    next.state = row.state ∧ (next = row ∨ SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion) := by
  obtain ⟨sacked, send, settings, state, step⟩ := enter_sack_recovery_cong_with_epoch hmss run
  exact ⟨sacked, send, settings, state, step.imp_right And.left⟩

#print axioms enter_sack_recovery_cong

end SackEntry

end TcpLayerTopDataGeneralGoReactCong
