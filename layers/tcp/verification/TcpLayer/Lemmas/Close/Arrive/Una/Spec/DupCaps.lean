import TcpLayer.Lemmas.Close.Arrive.CcSpec
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
/-! # TcpLayerTopCloseArriveUnaSpec: duplicate's parts: successive-loss cap, entering SACK recovery, limited transmit -/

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
    obtain ⟨limit, limitRun, limitValue⟩ := seq_max64_total less floor
    obtain ⟨th, thRun, thValue⟩ := seq_min64_total cur.ssthresh limit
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
        obtain ⟨cap, capRun, capValue⟩ := seq_max64_total half cur.mss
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
    obtain ⟨wnd, wndRun, wndValue⟩ := seq_min64_total th cap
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

/-- The additional SACK pass can enter recovery once the scoreboard marks the first segment lost. -/
theorem enter_sack_recovery_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (ece ended : Bool) (maskSound : ColdMaskSound row)
    (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.incarnation.send.una.val)
    (ceiling : row.incarnation.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic) :
    ∃ (next : conn.Conn B E) (edge : U64),
      assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok edge ∧
      arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next ∧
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
       let _after := next.incarnation
       let stops := before.congestion.recovery ≠ .None ∨ before.send.una.val - 1 < before.congestion.recover.val ∨
         before.send.max.val ≤ before.send.una.val ∨ edge.val ≤ before.send.una.val
       (stops → next = row) ∧ (¬ stops →
         SackRecoveryEntryFields row next)) := by
  let old := row.incarnation
  obtain ⟨edge, edgeRun, _⟩ := runs_lost_edge_total eR eM lwE row.sacked old.send.una.val old.send.max.val
    (TcpLayerSackInv.runsInv_mono board (Nat.le_succ _) (Nat.le_refl _)) ceiling old.congestion.mss congestionOk.1
  let stops := old.congestion.recovery ≠ .None ∨ old.send.una.val - 1 < old.congestion.recover.val ∨
    old.send.max.val ≤ old.send.una.val ∨ edge.val ≤ old.send.una.val
  by_cases stopped : stops
  · exact ⟨row, edge, edgeRun, enter_sack_recovery_no_change iR iM eR eM row ece ended edge edgeRun stopped,
      rfl, rfl, rfl, rfl, congestionOk, maskSound, rfl, rfl, fun _ => rfl,
      fun entered => (entered stopped).elim⟩
  have tests : old.congestion.recovery = .None ∧
      old.congestion.recover.val ≤ old.send.una.val - 1 ∧
      old.send.una.val < old.send.max.val ∧ old.send.una.val < edge.val := by
    simpa only [stops, not_or, not_ne_iff, not_lt, not_le] using stopped
  obtain ⟨previous, previousRun, previousValue⟩ := seq_sub0_spec old.send.una 1#u64
  have afterLast : ¬ previous < old.congestion.recover := by
    change ¬ previous.val < _
    exact not_lt.mpr (by simpa [previousValue] using tests.2.1)
  obtain ⟨flight, flightRun, flightValue⟩ := seq_sub0_spec old.send.max old.send.una
  obtain ⟨dataFlight, dataRun, dataValue⟩ := seq_sub0_spec flight old.send_cold.limited_sent
  obtain ⟨recover, recoverRun, recoverValue⟩ := seq_sub0_spec old.send.max 1#u64
  have properFlight : congestion.flight old.send.una old.send.max = ok flight := flightRun
  have start : ∃ (cg : congestion.Congestion) (cc : conn.Cc),
      (match row.settings.algorithm with
        | .Reno => do
            let threshold ← congestion.loss_threshold dataFlight old.congestion.mss
            ok ({ old.congestion with recovery := .None, ssthresh := threshold }, old.cc)
        | .Cubic => do
            let (cg, cb) ← congestion.cubic_on_loss { old.congestion with recovery := .None }
              old.cc.cubic dataFlight
            ok (cg, ({ cubic := cb } : conn.Cc))) = ok (cg, cc) ∧
      cg.mss = old.congestion.mss ∧ cg.repair = old.congestion.repair ∧ cg.ssthresh.val =
        lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val old.congestion.mss.val := by
    cases algorithm : row.settings.algorithm with
    | Reno =>
      obtain ⟨threshold, run, value⟩ := loss_threshold_total_spec dataFlight old.congestion.mss congestionOk.1
      exact ⟨{ old.congestion with recovery := .None, ssthresh := threshold }, old.cc,
        by simp only [run, bind_ok], rfl, rfl, by simpa [isCubic, lossThresholdFor, lossThreshold] using value⟩
    | Cubic =>
      obtain ⟨cg, cb, run, mss, _, _, repair, _, _, threshold, _⟩ := cubic_on_loss_total_spec
        { old.congestion with recovery := .None } old.cc.cubic dataFlight congestionOk.1
      exact ⟨cg, { cubic := cb }, by simp only [run, bind_ok, uncurry_apply_pair], mss, repair,
        by simpa [isCubic, lossThresholdFor, Nat.mul_comm 7] using threshold⟩
  obtain ⟨cg, cc, startRun, mss, repair, threshold⟩ := start
  have lowered : ∃ th0 : U64,
      (if ece then do
        let th0 ← seq.min64 cg.ssthresh old.congestion.ssthresh
        ok { cg with ssthresh := th0 }
       else ok cg) = ok { cg with ssthresh := th0 } ∧ th0.val ≤ cg.ssthresh.val := by
    cases ece
    · exact ⟨cg.ssthresh, rfl, Nat.le_refl _⟩
    · obtain ⟨t, tr, tv⟩ := seq_min64_total cg.ssthresh old.congestion.ssthresh
      exact ⟨t, by simp only [↓reduceIte, tr, bind_ok], by rw [tv]; exact Nat.min_le_left _ _⟩
  obtain ⟨th0, lowerRun, lowerBound⟩ := lowered
  let exitRec : Option conn.RecoveryExit :=
    if ended then some ⟨row.incarnation.congestion.cwnd, row.incarnation.congestion.ssthresh,
      row.incarnation.congestion.mss⟩ else row.recovery_exit
  have exitRun : (if ended then ok (some (⟨row.incarnation.congestion.cwnd,
      row.incarnation.congestion.ssthresh, row.incarnation.congestion.mss⟩ : conn.RecoveryExit))
      else ok row.recovery_exit) = ok exitRec := by
    simp only [exitRec]
    cases ended <;> rfl
  let entered := { row with
    incarnation.congestion := { cg with ssthresh := th0, cwnd := th0 }, incarnation.cc := cc,
    recovery_exit := exitRec }
  obtain ⟨window, th, cappedRun, _, cappedBound, _⟩ := cap_successive_loss_total iR iM eR eM entered
    old.congestion (by change cg.mss.val ≤ 65535; rw [mss]; exact congestionOk.1)
  let capped := { entered with incarnation.congestion.cwnd := window, incarnation.congestion.ssthresh := th }
  have clamped : ∃ window' : U64,
      (if ece then do
        let window' ← seq.min64 window old.congestion.cwnd
        ok { capped with incarnation.congestion.cwnd := window' }
       else ok capped) = ok { capped with incarnation.congestion.cwnd := window' } := by
    cases ece
    · exact ⟨window, rfl⟩
    · obtain ⟨w, wr, _⟩ := seq_min64_total window old.congestion.cwnd
      exact ⟨w, by simp only [↓reduceIte, wr, bind_ok]⟩
  obtain ⟨window', clampRun⟩ := clamped
  let adjusted := { capped with incarnation.congestion.cwnd := window' }
  let limited := (old.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  let clearedMask := if limited then old.cold_mask &&& ~~~conn.COLD_LIMITED else old.cold_mask
  let clearedCold := if limited then { old.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 }
    else old.send_cold
  let cleared := { adjusted with incarnation.cold_mask := clearedMask, incarnation.send_cold := clearedCold }
  have clearRun : conn.Conn.clear_limited_transmit iR iM eR eM adjusted = ok cleared := by
    unfold conn.Conn.clear_limited_transmit
    simp only [lift, bind_ok]
    change (if limited then _ else _) = _
    split <;> rename_i branch <;>
      simp only [cleared, clearedMask, clearedCold, branch, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have clearDeferred : clearedMask.val &&& conn.COLD_DEFERRED.val = old.cold_mask.val &&& conn.COLD_DEFERRED.val := by
    unfold clearedMask
    split
    · rw [UScalar.val_and, Nat.and_assoc]
      have separate : (~~~conn.COLD_LIMITED : U8).val &&& conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.val := by
        unfold conn.COLD_LIMITED conn.COLD_DEFERRED
        decide
      rw [separate]
    · rfl
  let recovering := { cleared with
    incarnation.congestion.recovery := .Fast,
    incarnation.congestion.recover := recover, incarnation.send_cold.loss_flight := flight,
    incarnation.send_cold.sack_resent := 0#u64 }
  obtain ⟨budget, budgetRun, budgetBound⟩ :=
    init_recovery_budget_value_spec iR iM eR eM recovering flight old.send.una old.send.max
  let budgeted := { recovering with
    incarnation.send_cold.ep_seg_budget := budget,
    incarnation.send_cold.ep_seg_sent := 0#u64, incarnation.send_cold.ep_partial := .NotYet }
  let accounted := { budgeted with
    incarnation.resend := .First,
    incarnation.ecn := TcpLayerArrive.sackEntryEcn budgeted.incarnation.agreed.ecn
      budgeted.incarnation.ecn old.send.max,
    incarnation.send_cold := { budgeted.incarnation.send_cold with rxt := old.send.una } }
  obtain ⟨newMask, maskRun, deferred, sound⟩ := refresh_cold_mask_spec iR iM eR eM accounted
  let next := { accounted with incarnation.cold_mask := newMask }
  have ecnFields : next.ecn.enabled = row.ecn.enabled ∧ next.ecn.ece_owed = row.ecn.ece_owed ∧
      next.ecn.timer_hold = row.ecn.timer_hold := by
    change (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).enabled = old.ecn.enabled ∧
      (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).ece_owed = old.ecn.ece_owed ∧
      (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).timer_hold = old.ecn.timer_hold
    unfold TcpLayerArrive.sackEntryEcn
    split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨next, edge, edgeRun, ?_, rfl, ecnFields.1, ecnFields.2.1, ecnFields.2.2,
    ?_, sound, deferred.trans clearDeferred, repair, ?_⟩
  · have nonempty : ¬ old.send.max ≤ old.send.una := not_le.mpr tests.2.2.1
    have lost : ¬ edge ≤ old.send.una := not_le.mpr tests.2.2.2
    unfold arrive.Conn.enter_sack_recovery
    simp only [show row.incarnation.congestion.recovery = .None from tests.1,
      bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [previousRun, bind_ok]
    dsimp only [old] at afterLast nonempty edgeRun lost properFlight dataRun startRun recoverRun budgetRun
    simp only [afterLast, Bool.false_eq_true, ↓reduceIte, nonempty, edgeRun, lost, exitRun, properFlight,
      bind_ok, dataRun]
    refine (congrArg (fun x => Std.bind x _) startRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) lowerRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) cappedRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) clampRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) clearRun).trans ?_
    rw [bind_ok, recoverRun, bind_ok]
    refine (congrArg (fun x => Std.bind x _) budgetRun).trans ?_
    rw [bind_ok]
    exact (TcpLayerArrive.sack_entry_refresh iR iM eR eM budgeted old.send.max old.send.una).trans maskRun
  · refine ⟨by change cg.mss.val ≤ 65535; rw [mss]; exact congestionOk.1, ?_, ?_⟩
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
    refine ⟨rfl, rfl, ?_, flightValue, mss, rfl, rfl, ?_, ?_,
      h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, rfl⟩
    · change recover.val = old.send.max.val - 1
      rw [recoverValue]; rfl
    · change th.val ≤ _
      rw [← flightValue, ← dataValue, ← threshold]
      exact cappedBound.trans lowerBound
    · intro big
      obtain ⟨pos, bound⟩ := budgetBound big
      have keepL : recovering.incarnation.send_cold.largest_flight_segment =
          old.send_cold.largest_flight_segment := by
        change clearedCold.largest_flight_segment = old.send_cold.largest_flight_segment
        unfold clearedCold
        split <;> rfl
      rw [keepL] at pos
      rw [keepL, flightValue,
        recoverySynLen_congr (d := recovering) (c := row) rfl,
        recoveryFinLen_congr (d := recovering) (c := row) rfl] at bound
      exact ⟨pos, bound⟩

/-- A successful native SACK check changes the row exactly when the recovery
point permits a new episode and the first outstanding octet is lost. -/
theorem enter_sack_recovery_outcome (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (uncovered : TcpProtoSpec.SackRecovery.sacked
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len) row.send.una.val = false)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    (next ≠ row ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true) ∧
    (next ≠ row → next.congestion.recovery = .Fast ∧ next.resend = .First) := by
  obtain ⟨out, edge, edgeRun, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have lost := (TcpLayerScoreboard.lost_edge_kept (lwE.view row.sacked.rows)
    row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart) row.send.una.val uncovered
  let stopsHere := row.congestion.recovery ≠ .None ∨
    row.send.una.val - 1 < row.congestion.recover.val ∨
    row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
  have guard : ¬ stopsHere ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true := by
    simp only [stopsHere, not_or, not_ne_iff, not_lt, not_le, lost]
  refine ⟨?_, fun changed => ?_⟩
  · constructor
    · exact fun changed => guard.mp fun stop => changed (stops stop)
    · intro allowed eq
      have go := guard.mpr allowed
      have fast := (enters go).recovery
      rw [eq, allowed.1] at fast
      cases fast
  · have go : ¬ stopsHere := fun stop => changed (stops stop)
    exact ⟨(enters go).recovery, (enters go).resend⟩

/-- A native entry into SACK recovery has loss evidence on the retained
scoreboard even when the first outstanding octet itself is SACKed. -/
theorem enter_sack_recovery_retained_loss (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (changed : next ≠ row) :
    row.congestion.recovery = .None ∧ row.congestion.recover.val ≤ row.send.una.val - 1 ∧
      row.send.una.val < row.send.max.val ∧ next.congestion.recovery = .Fast ∧
      next.resend = .First ∧ TcpProtoSpec.SackRecovery.isLost
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.congestion.mss.val row.send.una.val = true ∧
      next.send = row.send ∧ next.congestion.recover.val + 1 = row.send.max.val ∧
      next.ecn = TcpLayerArrive.sackEntryEcn row.agreed.ecn row.ecn row.send.max := by
  obtain ⟨out, edge, edgeRun, outRun, shape, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val) :=
    fun blocked => changed (stops blocked)
  have conditions : row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧
      row.send.una.val < row.send.max.val ∧ row.send.una.val < edge.val := by
    simpa only [not_or, not_ne_iff, not_lt, not_le] using allowed
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have boundary : next.congestion.recover.val + 1 = row.send.max.val := by
    have recovery := (enters allowed).recover
    change next.congestion.recover.val = row.send.max.val - 1 at recovery
    have positive := conditions.2.2.1
    omega
  exact ⟨conditions.1, conditions.2.1, conditions.2.2.1, (enters allowed).recovery,
    (enters allowed).resend, TcpLayerScoreboard.lost_edge_implies_loss (lwE.view row.sacked.rows)
      row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart conditions.2.2.2,
    by rw [shape], boundary, (enters allowed).ecn⟩

/-- **The episode budget of a SACK recovery entry** (RFC 6675 section 5 entering loss
recovery, RFC 5681 section 4.3 "half the number of outstanding segments"): when the native
SACK check enters recovery, a budget above one segment is at most half the row's data flight
(SND.MAX - SND.UNA without the SYN and FIN octets) in `largest_flight_segment` units, rounded
up, and `largest_flight_segment` is positive. Read from `enter_sack_recovery_total`. -/
theorem enter_sack_recovery_budget (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (changed : next ≠ row) :
    1 < next.send_cold.ep_seg_budget.val →
      0 < row.send_cold.largest_flight_segment.val ∧
      next.send_cold.ep_seg_budget.val ≤ max ((((row.send.max.val - row.send.una.val) -
        (recoverySynLen row row.send.una row.send.max +
          recoveryFinLen row row.send.una row.send.max) +
        row.send_cold.largest_flight_segment.val - 1) /
          row.send_cold.largest_flight_segment.val) / 2) 1 := by
  obtain ⟨out, edge, _, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val) :=
    fun blocked => changed (stops blocked)
  exact (enters allowed).episode_budget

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
    · unfold conn.COLD_LIMITED conn.COLD_TX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_RX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_DEFERRED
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
  unfold conn.Conn.clear_limited_transmit
  simp only [lift, bind_ok]
  split
  · let mask := x.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED
    have bit (k : Nat) (separate : ((~~~conn.COLD_LIMITED : U8).val &&& k) = k) :
        (mask.val &&& k) = (x.incarnation.cold_mask.val &&& k) := by
      rw [show mask.val = x.incarnation.cold_mask.val &&& (~~~conn.COLD_LIMITED : U8).val by
        exact UScalar.val_and _ _, Nat.and_assoc, separate]
    refine ⟨mask, { x.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 },
      rfl, bit _ ?_, bit _ ?_, bit _ ?_, rfl⟩
    · unfold conn.COLD_LIMITED conn.COLD_TX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_RX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_DEFERRED
      decide
  · exact ⟨x.incarnation.cold_mask, x.incarnation.send_cold, rfl, rfl, rfl, rfl, rfl⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.enter_sack_recovery_budget

end TcpLayerTopCloseArriveUnaSpec
