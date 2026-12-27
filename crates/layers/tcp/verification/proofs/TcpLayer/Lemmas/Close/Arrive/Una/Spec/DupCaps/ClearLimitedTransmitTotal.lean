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
import TcpLayer.Effect.Arrive.DuplicateRun
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ClearLimitedTransmit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopCloseArriveUnaSpec: duplicate's parts: successive-loss cap, entering SACK recovery, limited transmit -/

/-! ## 4. `duplicate_total_spec` -/

/-- `true` exactly for CUBIC: the flag `lossThresholdFor` takes. -/
def isCubic : congestion.Algorithm → Bool
  | .Reno => false
  | .Cubic => true

/-- cwnd on entering fast recovery: ssthresh plus three segments, saturating
(`duplicate_ack`), and for CUBIC also capped at `LARGEST_WINDOW`
(`cubic_duplicate_ack`). -/
def dupCwnd : congestion.Algorithm → Nat → Nat → Nat
  | .Reno, ss, mss => min (2 ^ 64 - 1) (ss + 3 * mss)
  | .Cubic, ss, mss => min (min (2 ^ 64 - 1) (ss + 3 * mss)) 1073725440

theorem dupCwnd_le (a : congestion.Algorithm) (ss mss : Nat) : dupCwnd a ss mss ≤ ss + 3 * mss := by
  cases a <;> simp only [dupCwnd] <;> omega

/-- The exact guard under which `duplicate` enters fast retransmit
(`Resend::First`): the ACK carries the same window as the last one
(`has_rx_ack_window` and `last_rx_ack_window == window`), and the congestion
state passes `DupFirstGuard` at SND.UNA (not in fast recovery, the third
duplicate, SND.UNA covers more than `recover`). -/
def DuplicateFirstGuard (c : conn.Conn B E) (window : U16) : Prop :=
  c.incarnation.has_rx_ack_window = true ∧ c.incarnation.last_rx_ack_window = window ∧
    DupFirstGuard c.incarnation.congestion c.incarnation.send.una

/-- `duplicate` sends the first segment again: the ACK counts, and it is the
third duplicate outside fast recovery (`DupFirstGuard`). -/
def DuplicateRetransmits (c : conn.Conn B E) (seg : arrive.Seg) : Prop :=
  TcpEffect.CountsDuplicate c seg ∧ DupFirstGuard c.incarnation.congestion c.incarnation.send.una

theorem DuplicateRetransmits.guard {c : conn.Conn B E} {seg : arrive.Seg}
    (first : DuplicateRetransmits c seg) : DuplicateFirstGuard c seg.window :=
  ⟨first.1.heard, first.1.same_window, first.2⟩

theorem DuplicateFirstGuard.retransmits {c : conn.Conn B E} {seg : arrive.Seg}
    (guard : DuplicateFirstGuard c seg.window) (text : seg.text = 0#usize)
    (fin : seg.flags &&& arrive.FIN = 0#u8) : DuplicateRetransmits c seg :=
  ⟨⟨text, fin, guard.1, guard.2.1⟩, guard.2.2⟩

/-- The repeated-loss cap guard in `duplicate` (with `was_fast` false): SND.UNA
inside the previous loss episode `[prev_loss_start, prev_loss_end)`. -/
def PrevLossCap (c : conn.Conn B E) : Bool :=
  ((c.incarnation.send_cold.prev_loss_end != 0#u64) && (c.incarnation.send.una >= c.incarnation.send_cold.prev_loss_start)) &&
    (c.incarnation.send.una < c.incarnation.send_cold.prev_loss_end)

/-- The repeated-loss cap decreases the previous congestion values, apart
from their segment floors, and retains the algorithm's cap. -/
def PreviousLossCapOutcome (c : conn.Conn B E) (cg : congestion.Congestion) : Prop :=
  cg.cwnd.val ≤ max (c.incarnation.congestion.cwnd.val - 1) cg.mss.val ∧
  cg.ssthresh.val ≤ max (c.incarnation.congestion.ssthresh.val - 1) (2 * cg.mss.val) ∧
  cg.cwnd.val ≤ (if isCubic c.settings.algorithm then cg.ssthresh.val
    else max (c.incarnation.congestion.cwnd.val / 2) cg.mss.val)

private theorem cap_successive_loss_total (row : conn.Conn B E) (previous : congestion.Congestion)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (window threshold : U64),
      arrive.Conn.cap_successive_loss iR iM eR eM row row.incarnation.send.una
        previous.cwnd previous.ssthresh = ok { row with
          incarnation.congestion.cwnd := window, incarnation.congestion.ssthresh := threshold } ∧
      (PrevLossCap row = false →
        window = row.incarnation.congestion.cwnd ∧ threshold = row.incarnation.congestion.ssthresh) ∧
      threshold.val ≤ row.incarnation.congestion.ssthresh.val ∧
      (PrevLossCap row = true →
        threshold.val = min row.incarnation.congestion.ssthresh.val
          (max (previous.ssthresh.val - 1) (2 * row.incarnation.congestion.mss.val)) ∧
        window.val = min threshold.val (match row.settings.algorithm with
          | .Reno => max (previous.cwnd.val / 2) row.incarnation.congestion.mss.val
          | .Cubic => if previous.cwnd > row.incarnation.congestion.mss
            then previous.cwnd.val - 1 else previous.cwnd.val)) := by
  let cur := row.incarnation.congestion
  by_cases outside : (((row.incarnation.send_cold.prev_loss_end = 0#u64) ||
      (row.incarnation.send.una < row.incarnation.send_cold.prev_loss_start)) ||
      (row.incarnation.send.una >= row.incarnation.send_cold.prev_loss_end)) = true
  · have off : PrevLossCap row = false := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
      rcases outside with (empty | before) | after
      · simp [PrevLossCap, empty]
      · have notInside : ¬ row.incarnation.send_cold.prev_loss_start ≤ row.incarnation.send.una :=
          not_le.mpr before
        simp [PrevLossCap, notInside]
      · have notInside : ¬ row.incarnation.send.una < row.incarnation.send_cold.prev_loss_end :=
          not_lt.mpr after
        simp [PrevLossCap, notInside]
    refine ⟨cur.cwnd, cur.ssthresh, ?_, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, ?_⟩
    · simp only [arrive.Conn.cap_successive_loss, outside, ↓reduceIte]
      rfl
    · simp [off]
  · have on : PrevLossCap row = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at outside
      have ⟨⟨live, afterStart⟩, beforeEnd⟩ := outside
      have start := le_of_not_gt afterStart
      have finish := lt_of_not_ge beforeEnd
      simp [PrevLossCap, live, start, finish]
    obtain ⟨less, lessRun, lessValue⟩ := seq_sub0_spec previous.ssthresh 1#u64
    have hmss : cur.mss.val ≤ 65535 := mssBound
    obtain ⟨floor, floorRun, floorValue⟩ := ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := cur.mss) (by
        rw [u64_max_eq]; change 2 * cur.mss.val ≤ _; omega))
    obtain ⟨limit, limitRun, limitValue⟩ := TcpEffect.max64_exists less floor
    obtain ⟨th, thRun, thValue⟩ := TcpEffect.min64_exists cur.ssthresh limit
    have tv : th.val = min cur.ssthresh.val (max (previous.ssthresh.val - 1) (2 * cur.mss.val)) := by
      rw [thValue, limitValue, lessValue, floorValue]; rfl
    have bound : th.val ≤ cur.ssthresh.val := by rw [thValue]; exact Nat.min_le_left _ _
    have choose : ∃ cap : U64,
        (match row.settings.algorithm with
          | .Reno => do
              let half ← previous.cwnd / 2#u64
              let upper ← seq.max64 half cur.mss
              ok (congestion.Algorithm.Reno, upper)
          | .Cubic => do
              let upper ← if previous.cwnd > cur.mss then previous.cwnd - 1#u64 else ok previous.cwnd
              ok (congestion.Algorithm.Cubic, upper)) = ok (row.settings.algorithm, cap) ∧
        cap.val = (match row.settings.algorithm with
          | .Reno => max (previous.cwnd.val / 2) cur.mss.val
          | .Cubic => if previous.cwnd > cur.mss then previous.cwnd.val - 1 else previous.cwnd.val) := by
      cases algorithm : row.settings.algorithm with
      | Reno =>
        obtain ⟨half, halfRun, halfValue⟩ := UScalar.div_spec (x := previous.cwnd) (y := 2#u64) (by decide)
        obtain ⟨cap, capRun, capValue⟩ := TcpEffect.max64_exists half cur.mss
        refine ⟨cap, by simp only [halfRun, capRun, bind_ok], ?_⟩
        rw [capValue, halfValue]; rfl
      | Cubic =>
        by_cases above : previous.cwnd > cur.mss
        · have positive : cur.mss.val < previous.cwnd.val := above
          obtain ⟨cap, capRun, capValue, _⟩ := ok_of_spec
            (UScalar.sub_spec (x := previous.cwnd) (y := 1#u64) (by change 1 ≤ _; omega))
          exact ⟨cap, by simp only [above, ↓reduceIte, capRun, bind_ok],
            by simpa only [above, ↓reduceIte, show (1#u64).val = 1 from rfl] using capValue⟩
        · exact ⟨previous.cwnd, by simp only [above, ↓reduceIte, bind_ok], by simp only [above, ↓reduceIte]⟩
    obtain ⟨cap, capRun, capValue⟩ := choose
    obtain ⟨wnd, wndRun, wndValue⟩ := TcpEffect.min64_exists th cap
    refine ⟨wnd, th, ?_, by simp [on], bound, fun _ => ⟨tv, wndValue.trans (congrArg (min th.val) capValue)⟩⟩
    unfold arrive.Conn.cap_successive_loss
    have inactive : ¬ (((row.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (row.incarnation.send.una < row.incarnation.send_cold.prev_loss_start)) ||
        (row.incarnation.send.una >= row.incarnation.send_cold.prev_loss_end)) = true := outside
    dsimp only [cur] at capRun floorRun thRun
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, lessRun, bind_ok, floorRun, limitRun, thRun]
    refine (congrArg (fun x => Std.bind x _) capRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair, wndRun]

structure SackRecoveryEntryFields {B E : Type} (row next : conn.Conn B E) : Prop where
  recovery : next.incarnation.congestion.recovery = .Fast
  resend : next.incarnation.resend = .First
  recover : next.incarnation.congestion.recover.val = row.incarnation.send.max.val - 1
  loss_flight : next.incarnation.send_cold.loss_flight.val = row.incarnation.send.max.val - row.incarnation.send.una.val
  mss : next.incarnation.congestion.mss = row.incarnation.congestion.mss
  sack_resent : next.incarnation.send_cold.sack_resent = 0#u64
  ep_seg_sent : next.incarnation.send_cold.ep_seg_sent = 0#u64
  ssthresh_bound : next.incarnation.congestion.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
    (row.incarnation.send.max.val - row.incarnation.send.una.val - row.incarnation.send_cold.limited_sent.val)
    row.incarnation.congestion.mss.val
  episode_budget : (1 < next.incarnation.send_cold.ep_seg_budget.val →
    0 < row.incarnation.send_cold.largest_flight_segment.val ∧
    next.incarnation.send_cold.ep_seg_budget.val ≤ max ((((row.incarnation.send.max.val - row.incarnation.send.una.val) -
      (recoverySynLen row row.incarnation.send.una row.incarnation.send.max +
        recoveryFinLen row row.incarnation.send.una row.incarnation.send.max) +
      row.incarnation.send_cold.largest_flight_segment.val - 1) /
        row.incarnation.send_cold.largest_flight_segment.val) / 2) 1)
  urgent : next.incarnation.send_cold.urgent = row.incarnation.send_cold.urgent
  urgent_active : next.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active
  path_mss : next.incarnation.send_cold.path_mss = row.incarnation.send_cold.path_mss
  ts_bytes_at : next.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at
  ts_bytes : next.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes
  ts_offset : next.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset
  ecn : next.incarnation.ecn = TcpLayerArrive.sackEntryEcn row.incarnation.agreed.ecn row.incarnation.ecn row.incarnation.send.max
  sack_dups : next.incarnation.send_cold.sack_dups = 0#u8

/-- The initial SACK duplicate-ACK counter bump step in `enter_sack_recovery` is total and
preserves `ColdMaskSound` and `COLD_DEFERRED`. -/
theorem enter_sack_dup_step_total (row : conn.Conn B E) (newSack : Bool)
    (maskSound : ColdMaskSound row) :
    ∃ row1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      ColdMaskSound row1 ∧
      (row1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  by_cases hcond : row.incarnation.congestion.recovery = .None ∧
      row.incarnation.send.iss < row.incarnation.send.una ∧
      row.incarnation.send.una < row.incarnation.send.max ∧
      newSack = true
  · obtain ⟨hnone, hiss, hflt, hnew⟩ := hcond
    by_cases hlt : row.incarnation.send_cold.sack_dups < 3#u8
    · obtain ⟨nextDups, hadd, _⟩ := ok_of_spec (UScalar.add_spec
        (x := row.incarnation.send_cold.sack_dups) (y := 1#u8) (by
          have hltv : row.incarnation.send_cold.sack_dups.val < 3 := hlt
          have h1 : (1#u8).val = 1 := rfl
          have hmax : UScalar.max .U8 = 255 := by rw [UScalar.max_def]; decide
          omega))
      obtain ⟨mask, hmask, hdef, hsound⟩ :=
        refresh_cold_mask_spec iR iM eR eM (TcpEffect.enterSackDupRow row nextDups)
      exact ⟨_, .bump_inc hnone hiss hflt hnew hlt hadd hmask, hsound, hdef⟩
    · obtain ⟨mask, hmask, hdef, hsound⟩ :=
        refresh_cold_mask_spec iR iM eR eM
          (TcpEffect.enterSackDupRow row row.incarnation.send_cold.sack_dups)
      exact ⟨_, .bump_cap hnone hiss hflt hnew (Nat.le_of_not_lt hlt) hmask, hsound, hdef⟩
  · have hkeep : row.incarnation.congestion.recovery ≠ .None ∨
        row.incarnation.send.una ≤ row.incarnation.send.iss ∨
        row.incarnation.send.max ≤ row.incarnation.send.una ∨
        newSack = false := by
      by_cases h1 : row.incarnation.congestion.recovery = .None
      · by_cases h2 : row.incarnation.send.iss < row.incarnation.send.una
        · by_cases h3 : row.incarnation.send.una < row.incarnation.send.max
          · by_cases h4 : newSack = true
            · exact absurd ⟨h1, h2, h3, h4⟩ hcond
            · exact Or.inr (Or.inr (Or.inr (Bool.eq_false_iff.mpr h4)))
          · exact Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt h3)))
        · exact Or.inr (Or.inl (Nat.le_of_not_lt h2))
      · exact Or.inl h1
    exact ⟨row, .keep hkeep, maskSound, rfl⟩

/-- The additional SACK pass can enter recovery once three ACKs with new SACK
octets arrive or the scoreboard marks the first segment lost. -/
theorem enter_sack_recovery_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (ece ended newSack : Bool) (maskSound : ColdMaskSound row)
    (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.incarnation.send.una.val)
    (ceiling : row.incarnation.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic) :
    ∃ (next row1 : conn.Conn B E) (edge : U64),
      TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok edge ∧
      arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next ∧
      next = { row with
        incarnation.congestion := next.incarnation.congestion,
        incarnation.cc := next.incarnation.cc, incarnation.send_cold := next.incarnation.send_cold,
        incarnation.cold_mask := next.incarnation.cold_mask, incarnation.resend := next.incarnation.resend,
        incarnation.ecn := next.incarnation.ecn, recovery_exit := next.recovery_exit } ∧
      next.ecn.enabled = row.ecn.enabled ∧ next.ecn.ece_owed = row.ecn.ece_owed ∧
      next.ecn.timer_hold = row.ecn.timer_hold ∧
      CongestionWf next.incarnation.congestion next.incarnation.cc.cubic ∧ ColdMaskSound next ∧
      (next.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      next.congestion.repair = row.congestion.repair ∧
      (let before := row.incarnation
       let stops := before.congestion.recovery ≠ .None ∨ before.send.una.val - 1 < before.congestion.recover.val ∨
         before.send.max.val ≤ before.send.una.val ∨
         (row1.incarnation.send_cold.sack_dups.val < 3 ∧ edge.val ≤ before.send.una.val)
       (stops → next = row1) ∧ (¬ stops →
         SackRecoveryEntryFields row next)) := by
  let old := row.incarnation
  obtain ⟨row1, dupStep, maskSound1, def1⟩ := enter_sack_dup_step_total iR iM eR eM row newSack maskSound
  obtain ⟨dups1, mask1, hrow1⟩ := dupStep.exists_shape
  subst hrow1
  obtain ⟨edge, edgeRun, _⟩ := runs_lost_edge_total eR eM lwE row.sacked old.send.una.val old.send.max.val
    (TcpLayerSackInv.runsInv_mono board (Nat.le_succ _) (Nat.le_refl _)) ceiling old.congestion.mss congestionOk.1
  let stops := old.congestion.recovery ≠ .None ∨ old.send.una.val - 1 < old.congestion.recover.val ∨
    old.send.max.val ≤ old.send.una.val ∨
    (dups1.val < 3 ∧ edge.val ≤ old.send.una.val)
  by_cases stopped : stops
  · exact ⟨_, _, edge, dupStep, edgeRun,
      enter_sack_recovery_no_change iR iM eR eM row _ ece ended newSack edge dupStep edgeRun stopped,
      rfl, rfl, rfl, rfl, congestionOk, maskSound1, def1, rfl, fun _ => rfl,
      fun entered => (entered stopped).elim⟩
  have tests : old.congestion.recovery = .None ∧
      old.congestion.recover.val ≤ old.send.una.val - 1 ∧
      old.send.una.val < old.send.max.val ∧
      (3 ≤ dups1.val ∨ old.send.una.val < edge.val) := by
    have h := stopped
    simp only [stops, not_or, not_ne_iff, not_lt, not_le, not_and_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨previous, previousRun, previousValue⟩ := seq_sub0_spec old.send.una 1#u64
  have pastRecover : old.congestion.recover ≤ previous := by
    change old.congestion.recover.val ≤ previous.val
    rw [previousValue]; exact tests.2.1
  obtain ⟨flight, flightRun, flightValue⟩ := seq_sub0_spec old.send.max old.send.una
  obtain ⟨dataFlight, dataRun, dataValue⟩ := seq_sub0_spec flight old.send_cold.limited_sent
  obtain ⟨recover, recoverRun, recoverValue⟩ := seq_sub0_spec old.send.max 1#u64
  have properFlight : congestion.flight old.send.una old.send.max = ok flight := flightRun
  have start : ∃ (cg : congestion.Congestion) (cc : conn.Cc),
      TcpEffect.EnterSackRecoveryCc { row with incarnation := { row.incarnation with cold_mask := mask1, send_cold := { row.incarnation.send_cold with sack_dups := dups1 } } } dataFlight cg cc ∧
      cg.mss = old.congestion.mss ∧ cg.repair = old.congestion.repair ∧ cg.ssthresh.val =
        lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val old.congestion.mss.val := by
    cases algorithm : row.settings.algorithm with
    | Reno =>
      obtain ⟨threshold, run, value⟩ := loss_threshold_total_spec dataFlight old.congestion.mss congestionOk.1
      exact ⟨{ old.congestion with ssthresh := threshold }, old.cc,
        .reno algorithm run,
        rfl, rfl, by simpa [isCubic, lossThresholdFor, lossThreshold] using value⟩
    | Cubic =>
      obtain ⟨cg, cb, run, mss, _, _, repair, _, _, threshold, _⟩ := cubic_on_loss_total_spec
        { old.congestion with recovery := .None } old.cc.cubic dataFlight congestionOk.1
      have hrecNone : { old.congestion with recovery := .None } = old.congestion := by
        cases hc : old.congestion
        have hr : old.congestion.recovery = .None := tests.1
        rw [hc] at hr; cases hr; rfl
      rw [hrecNone] at run
      exact ⟨cg, _,
        .cubic algorithm run,
        mss, repair, by simpa [isCubic, lossThresholdFor, Nat.mul_comm 7] using threshold⟩
  obtain ⟨cg, cc, ccStep, mss, repair, threshold⟩ := start
  let cappedCg := TcpEffect.enterSackCapSsthresh { row with incarnation := { row.incarnation with cold_mask := mask1, send_cold := { row.incarnation.send_cold with sack_dups := dups1 } } } ece cg
  have lowerBound : cappedCg.ssthresh.val ≤ cg.ssthresh.val := by
    dsimp only [cappedCg, TcpEffect.enterSackCapSsthresh]
    cases ece
    · exact Nat.le_refl _
    · change (TcpEffect.lesser cg.ssthresh old.congestion.ssthresh).val ≤ cg.ssthresh.val
      rw [TcpEffect.lesser_val]; exact Nat.min_le_left _ _
  let entered := TcpEffect.enterSackPreCap { row with incarnation := { row.incarnation with cold_mask := mask1, send_cold := { row.incarnation.send_cold with sack_dups := dups1 } } } ece ended cg cc
  obtain ⟨window, th, cappedRun, _, cappedBound, _⟩ := cap_successive_loss_total iR iM eR eM entered
    old.congestion (by
      change cappedCg.mss.val ≤ 65535
      have hm : cappedCg.mss = cg.mss := by
        dsimp only [cappedCg, TcpEffect.enterSackCapSsthresh]; cases ece <;> rfl
      rw [hm, mss]; exact congestionOk.1)
  let capped := { entered with incarnation.congestion.cwnd := window, incarnation.congestion.ssthresh := th }
  let adjusted := TcpEffect.enterSackCapCwnd { row with incarnation := { row.incarnation with cold_mask := mask1, send_cold := { row.incarnation.send_cold with sack_dups := dups1 } } } capped ece
  let limited := (mask1 &&& conn.COLD_LIMITED) != 0#u8
  let clearedMask := if limited then mask1 &&& ~~~conn.COLD_LIMITED else mask1
  let clearedCold := if limited then { { old.send_cold with sack_dups := dups1 } with limited_sent := 0#u64, limited_credit := 0#u8 }
    else { old.send_cold with sack_dups := dups1 }
  let cleared := { adjusted with incarnation.cold_mask := clearedMask, incarnation.send_cold := clearedCold }
  have clearRun : conn.Conn.clear_limited_transmit iR iM eR eM adjusted = ok cleared := by
    rewrite [conn.Conn.clear_limited_transmit_eq]
    have hcm : adjusted.incarnation.cold_mask = mask1 := by
      dsimp only [adjusted, TcpEffect.enterSackCapCwnd, capped, entered, TcpEffect.enterSackPreCap]
      cases ece <;> rfl
    have hsc : adjusted.incarnation.send_cold = { old.send_cold with sack_dups := dups1 } := by
      dsimp only [adjusted, TcpEffect.enterSackCapCwnd, capped, entered, TcpEffect.enterSackPreCap]
      cases ece <;> rfl
    simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit, hcm, hsc, cleared, clearedMask, clearedCold, limited]
    by_cases branch : ((mask1 &&& conn.COLD_LIMITED) != 0#u8) = true <;>
      simp only [branch, Bool.false_eq_true, ↓reduceIte]
  have clearDeferred : clearedMask.val &&& conn.COLD_DEFERRED.val = mask1.val &&& conn.COLD_DEFERRED.val := by
    unfold clearedMask
    split
    · rw [UScalar.val_and, Nat.and_assoc]
      have separate : (~~~conn.COLD_LIMITED : U8).val &&& conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.val := by
        rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
        decide
      rw [separate]
    · rfl
  let recovering := TcpEffect.enterSackPreBudget cleared flight recover
  obtain ⟨budget, budgetRun, budgetBound⟩ :=
    init_recovery_budget_value_spec iR iM eR eM recovering flight old.send.una old.send.max
  let budgeted := { recovering with
    incarnation.send_cold.ep_seg_budget := budget,
    incarnation.send_cold.ep_seg_sent := 0#u64, incarnation.send_cold.ep_partial := .NotYet }
  let accounted := TcpEffect.enterSackPreRefresh row budgeted
  obtain ⟨newMask, maskRun, deferred, sound⟩ := refresh_cold_mask_spec iR iM eR eM accounted
  let next := { accounted with incarnation.cold_mask := newMask }
  have hrun : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next := by
    refine TcpEffect.enter_sack_recovery_of_run iR iM eR eM (.entered tests.1 dupStep previousRun pastRecover
      tests.2.2.1 edgeRun tests.2.2.2 properFlight
      dataRun ccStep cappedRun clearRun recoverRun budgetRun maskRun)
  have hshape : next = { row with
        incarnation.congestion := next.incarnation.congestion,
        incarnation.cc := next.incarnation.cc, incarnation.send_cold := next.incarnation.send_cold,
        incarnation.cold_mask := next.incarnation.cold_mask, incarnation.resend := next.incarnation.resend,
        incarnation.ecn := next.incarnation.ecn, recovery_exit := next.recovery_exit } := by
    dsimp only [next, accounted, TcpEffect.enterSackPreRefresh, budgeted, recovering,
      TcpEffect.enterSackPreBudget, cleared, adjusted, TcpEffect.enterSackCapCwnd, capped,
      entered, TcpEffect.enterSackPreCap]
    cases ece <;> rfl
  have ecnEq : next.incarnation.ecn =
      TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max := by
    dsimp only [next, accounted, TcpEffect.enterSackPreRefresh, TcpEffect.enterSackEcnState,
      budgeted, recovering, TcpEffect.enterSackPreBudget, cleared, adjusted,
      TcpEffect.enterSackCapCwnd, capped, entered, TcpEffect.enterSackPreCap]
    cases ece <;> simp only [TcpLayerArrive.sackEntryEcn, old, Bool.false_eq_true, ↓reduceIte] <;> cases row.incarnation.agreed.ecn <;> rfl
  have ecnFields : next.ecn.enabled = row.ecn.enabled ∧ next.ecn.ece_owed = row.ecn.ece_owed ∧
      next.ecn.timer_hold = row.ecn.timer_hold := by
    change next.incarnation.ecn.enabled = old.ecn.enabled ∧
      next.incarnation.ecn.ece_owed = old.ecn.ece_owed ∧
      next.incarnation.ecn.timer_hold = old.ecn.timer_hold
    rw [ecnEq]
    unfold TcpLayerArrive.sackEntryEcn
    cases old.agreed.ecn <;> exact ⟨rfl, rfl, rfl⟩
  have hdefAll : (newMask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have h1 : (accounted.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (clearedMask.val &&& conn.COLD_DEFERRED.val) := rfl
    have h2 : (mask1.val &&& conn.COLD_DEFERRED.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := def1
    rw [deferred, h1, clearDeferred, h2]
  have hm_eq : next.incarnation.congestion.mss = old.congestion.mss := by
    have : cappedCg.mss = cg.mss := by
      dsimp only [cappedCg, TcpEffect.enterSackCapSsthresh]; cases ece <;> rfl
    have h2 : next.incarnation.congestion.mss = cappedCg.mss := by
      dsimp only [next, accounted, TcpEffect.enterSackPreRefresh, budgeted, recovering,
        TcpEffect.enterSackPreBudget, cleared, adjusted, TcpEffect.enterSackCapCwnd, capped,
        entered, TcpEffect.enterSackPreCap]
      cases ece <;> rfl
    rw [h2, this, mss]
  have hrep_eq : next.congestion.repair = row.congestion.repair := by
    have : cappedCg.repair = cg.repair := by
      dsimp only [cappedCg, TcpEffect.enterSackCapSsthresh]; cases ece <;> rfl
    have h2 : next.incarnation.congestion.repair = cappedCg.repair := by
      dsimp only [next, accounted, TcpEffect.enterSackPreRefresh, budgeted, recovering,
        TcpEffect.enterSackPreBudget, cleared, adjusted, TcpEffect.enterSackCapCwnd, capped,
        entered, TcpEffect.enterSackPreCap]
      cases ece <;> rfl
    exact h2.trans (this.trans repair)
  refine ⟨next, _, edge, dupStep, edgeRun, hrun, hshape, ecnFields.1, ecnFields.2.1, ecnFields.2.2,
    ?_, sound, hdefAll, hrep_eq, ?_⟩
  · refine ⟨by rw [hm_eq]; exact congestionOk.1, ?_, ?_⟩
    · change seq.CYCLE.val ≤ recover.val
      rw [recoverValue]
      change seq.CYCLE.val ≤ old.send.max.val - 1
      have strict := tests.2.2.1
      change seq.CYCLE.val ≤ old.send.una.val at floor
      omega
    · change recover.val < seq.LIMIT.val
      rw [recoverValue]
      change old.send.max.val - 1 < seq.LIMIT.val
      have strict := tests.2.2.1
      change old.send.max.val ≤ seq.LIMIT.val at ceiling
      omega
  · refine ⟨fun impossible => (stopped impossible).elim, fun _ => ?_⟩
    have h6 : clearedCold.urgent = old.send_cold.urgent ∧
          clearedCold.urgent_active = old.send_cold.urgent_active ∧
          clearedCold.path_mss = old.send_cold.path_mss ∧
          clearedCold.ts_bytes_at = old.send_cold.ts_bytes_at ∧
          clearedCold.ts_bytes = old.send_cold.ts_bytes ∧
          clearedCold.ts_offset = old.send_cold.ts_offset := by
        unfold clearedCold
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, ?_, flightValue, hm_eq, rfl, rfl, ?_, ?_,
      h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, ecnEq, rfl⟩
    · change recover.val = old.send.max.val - 1
      rw [recoverValue]; rfl
    · have hss : next.incarnation.congestion.ssthresh = th := by
        dsimp only [next, accounted, TcpEffect.enterSackPreRefresh, budgeted, recovering,
          TcpEffect.enterSackPreBudget, cleared, adjusted, TcpEffect.enterSackCapCwnd, capped,
          entered, TcpEffect.enterSackPreCap]
        cases ece <;> rfl
      rw [hss, ← flightValue, ← dataValue, ← threshold]
      exact cappedBound.trans lowerBound
    · intro big
      obtain ⟨pos, bound⟩ := budgetBound big
      have keepL : recovering.incarnation.send_cold.largest_flight_segment =
          old.send_cold.largest_flight_segment := by
        change clearedCold.largest_flight_segment = old.send_cold.largest_flight_segment
        unfold clearedCold
        split <;> rfl
      have hsendR : recovering.incarnation.send = row.incarnation.send := by
        dsimp only [recovering, TcpEffect.enterSackPreBudget, cleared, adjusted,
          TcpEffect.enterSackCapCwnd, capped, entered, TcpEffect.enterSackPreCap]
        cases ece <;> rfl
      rw [keepL] at pos
      rw [keepL, flightValue,
        recoverySynLen_congr (d := recovering) (c := row) (congrArg conn.Sending.iss hsendR),
        recoveryFinLen_congr (d := recovering) (c := row) (congrArg conn.Sending.fin hsendR)] at bound
      exact ⟨pos, bound⟩

/-- A native entry into SACK recovery has loss evidence either from three SACK
duplicate ACKs or on the retained scoreboard even when the first outstanding
octet itself is SACKed. -/
structure SackRecoveryEntry (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) : Prop where
  idle : row.congestion.recovery = .None
  guard : row.congestion.recover.val ≤ row.send.una.val - 1
  flight : row.send.una.val < row.send.max.val
  fast : next.congestion.recovery = .Fast
  first_owed : next.resend = .First
  loss : 3 ≤ row.send_cold.sack_dups.val ∨
    TcpProtoSpec.SackRecovery.isLost
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
      row.congestion.mss.val row.send.una.val = true
  send : next.send = row.send
  boundary : next.congestion.recover.val + 1 = row.send.max.val
  ecn : next.ecn = TcpLayerArrive.sackEntryEcn row.agreed.ecn row.ecn row.send.max

theorem enter_sack_recovery_retained_loss (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended newSack : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok next)
    (changed : next.congestion.recovery ≠ row.congestion.recovery) :
    ∃ row1, TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1 ∧
      SackRecoveryEntry eR eM lwE row1 next := by
  obtain ⟨out, row1, edge, dupStep, edgeRun, outRun, shape, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended newSack mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  obtain ⟨dups1, mask1, hrow1⟩ := dupStep.exists_shape
  subst hrow1
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨
      (dups1.val < 3 ∧ edge.val ≤ row.send.una.val)) := by
    intro blocked
    have hEq := stops blocked
    rw [hEq] at changed
    exact changed rfl
  have conditions : row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧
      row.send.una.val < row.send.max.val ∧
      (3 ≤ dups1.val ∨ row.send.una.val < edge.val) := by
    simpa only [not_or, not_ne_iff, not_lt, not_le, not_and_or] using allowed
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have boundary : next.congestion.recover.val + 1 = row.send.max.val := by
    have recovery := (enters allowed).recover
    change next.congestion.recover.val = row.send.max.val - 1 at recovery
    have positive := conditions.2.2.1
    omega
  refine ⟨_, dupStep, {
    idle := conditions.1,
    guard := conditions.2.1,
    flight := conditions.2.2.1,
    fast := (enters allowed).recovery,
    first_owed := (enters allowed).resend,
    loss := conditions.2.2.2.imp_right (fun hlt =>
      TcpLayerScoreboard.lost_edge_implies_loss (lwE.view row.sacked.rows)
        row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart hlt),
    send := by rw [shape],
    boundary := boundary,
    ecn := (enters allowed).ecn }⟩
theorem limited_credit_total (mask credit : U8) (grant : Bool)
    (room : grant = true → credit < 2#u8) :
    ∃ mask' credit' : U8,
      (if grant then do
        let credit' ← credit + 1#u8
        let mask' ← lift (mask ||| conn.COLD_LIMITED)
        ok (mask', credit')
      else ok (mask, credit)) = ok (mask', credit') ∧
      (mask'.val &&& conn.COLD_TX.val) = (mask.val &&& conn.COLD_TX.val) ∧
      (mask'.val &&& conn.COLD_RX.val) = (mask.val &&& conn.COLD_RX.val) ∧
      (mask'.val &&& conn.COLD_DEFERRED.val) = (mask.val &&& conn.COLD_DEFERRED.val) := by
  cases grant
  · exact ⟨mask, credit, rfl, rfl, rfl, rfl⟩
  · have bound : credit.val < 2 := room rfl
    obtain ⟨next, added, _⟩ := ok_of_spec
      (UScalar.add_spec (x := credit) (y := 1#u8) (by
        have maxByte : UScalar.max .U8 = 255 := by
          rw [UScalar.max_def]
          simp [UScalarTy.numBits]
        rw [maxByte]
        change credit.val + 1 ≤ 255
        omega))
    have bit (k : Nat) (separate : (conn.COLD_LIMITED.val &&& k) = 0) :
        ((mask ||| conn.COLD_LIMITED).val &&& k) = (mask.val &&& k) := by
      rw [UScalar.val_or, Nat.and_or_distrib_right, separate, Nat.or_zero]
    refine ⟨mask ||| conn.COLD_LIMITED, next, by simp only [↓reduceIte, added, bind_ok, lift],
      bit _ ?_, bit _ ?_, bit _ ?_⟩
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_TX_eq]
      decide
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_RX_eq]
      decide
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
      decide

/-- `clear_limited_transmit` changes only the mask's Limited Transmit bit and
the Limited Transmit counters. -/
theorem clear_limited_transmit_total (x : conn.Conn B E) :
    ∃ (mask : U8) (cold : conn.SendCold),
      conn.Conn.clear_limited_transmit iR iM eR eM x =
        ok { x with incarnation.cold_mask := mask, incarnation.send_cold := cold } ∧
      (mask.val &&& conn.COLD_TX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
      (mask.val &&& conn.COLD_RX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_RX.val) ∧
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      cold = { x.incarnation.send_cold with
        limited_sent := cold.limited_sent, limited_credit := cold.limited_credit } := by
  rewrite [conn.Conn.clear_limited_transmit_eq]
  by_cases limited : ((x.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true
  · let mask := x.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED
    have bit (k : Nat) (separate : ((~~~conn.COLD_LIMITED : U8).val &&& k) = k) :
        (mask.val &&& k) = (x.incarnation.cold_mask.val &&& k) := by
      rw [show mask.val = x.incarnation.cold_mask.val &&& (~~~conn.COLD_LIMITED : U8).val by
        exact UScalar.val_and _ _, Nat.and_assoc, separate]
    refine ⟨mask, { x.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 },
      by simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit, limited, ↓reduceIte, mask], bit _ ?_, bit _ ?_, bit _ ?_, rfl⟩
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_TX_eq]
      decide
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_RX_eq]
      decide
    · rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
      decide
  · exact ⟨x.incarnation.cold_mask, x.incarnation.send_cold,
      by simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit, limited, Bool.false_eq_true, ↓reduceIte],
      rfl, rfl, rfl, rfl⟩

end ConnUna
end TcpLayerTopCloseArriveUnaSpec
