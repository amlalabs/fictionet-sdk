import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.ClearLimitedTransmit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section EntryRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The SACK entry on an advancing ACK (`TcpLayerTopDataGeneralGoAdvCongEntry`)

After `advance_una_inner` the ACK check runs `enter_sack_recovery` (RFC 6675
section 5: the first outstanding octet is lost on the scoreboard). On an ACK
that advances SND.UNA it fires when the row is then outside recovery with
`recover` covered: after an ordinary advancing ACK, or after the full ACK
that ends fast recovery (RFC 6582 section 3.2 step 3). The row enters fast
recovery at SND.MAX with the loss flight and a fresh round budget; the
record's reaction is the loss of the octet at the new SND.UNA and the
congestion record of the row's values (`entryReaction`).

* `enter_sack_recovery_entered`: what the entry leaves of the duplicate
  count, `round_end` and the cold send state.
* `adv_entry_row`: the row the ACK check leaves when the entry fires, from
  either side (`hentered`, `hnp`).
* `adv_cong_sync_entry`: `cong_sync` for the new log, with `hbudget`
  stated as `same_ack_cong_sync_third`'s.
* `adv_cong_sync_slice_entry` and `adv_cong_sync_slice_any` on the slice:
  the latter needs no premise on whether the entry fires (`advEntered`).
-/

/-- The episode budget `init_recovery_budget` sets on a row `x` (`init_recovery_budget_value_spec`),
restated against a row `row` with the same send sequence variables and largest flight segment,
when the flight it is given is `row`'s SND.MAX - SND.UNA. -/
theorem init_budget_bound_row {x row : conn.Conn B E} {flight bud : U64}
    (hval : 1 < bud.val → 0 < x.incarnation.send_cold.largest_flight_segment.val ∧
      bud.val ≤ max (((flight.val -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen x row.send.una row.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen x row.send.una row.send.max) +
        x.incarnation.send_cold.largest_flight_segment.val - 1) /
          x.incarnation.send_cold.largest_flight_segment.val) / 2) 1)
    (hs : x.incarnation.send = row.incarnation.send)
    (hl : x.incarnation.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
    (hf : flight.val = row.send.max.val - row.send.una.val) :
    1 < bud.val → 0 < row.send_cold.largest_flight_segment.val ∧
      bud.val ≤ max ((((row.send.max.val - row.send.una.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen row row.send.una row.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen row row.send.una row.send.max) +
        row.send_cold.largest_flight_segment.val - 1) /
          row.send_cold.largest_flight_segment.val) / 2) 1 := by
  intro hgt
  obtain ⟨hpos, hb⟩ := hval hgt
  rw [TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr (congrArg (·.iss) hs),
    TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr (congrArg (·.fin) hs), hl, hf] at hb
  rw [hl] at hpos
  exact ⟨hpos, hb⟩

#print axioms init_budget_bound_row

/-- `enter_sack_recovery` when it enters fast recovery (the row changed):
the duplicate count and `round_end` kept, the loss flight SND.MAX - SND.UNA,
no segment of the new round sent, the previous loss window kept, and the
new episode's budget: above one segment at most half the row's data flight
(SND.MAX - SND.UNA without the SYN and FIN octets) in `largest_flight_segment`
units, rounded up (RFC 5681 section 4.3, as `duplicate_first_cold`'s). Read
from the translated code. -/
theorem enter_sack_recovery_entered {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (hne : next ≠ row) :
    next.congestion.duplicate_acks = row.congestion.duplicate_acks ∧
      next.congestion.round_end = row.congestion.round_end ∧
      next.send_cold.loss_flight.val = row.send.max.val - row.send.una.val ∧
      next.send_cold.ep_seg_sent.val = 0 ∧
      next.send_cold.prev_loss_start = row.send_cold.prev_loss_start ∧
      next.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
      (1 < next.send_cold.ep_seg_budget.val →
        0 < row.send_cold.largest_flight_segment.val ∧
        next.send_cold.ep_seg_budget.val ≤ max ((((row.send.max.val - row.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen row row.send.una row.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen row row.send.una row.send.max) +
          row.send_cold.largest_flight_segment.val - 1) /
            row.send_cold.largest_flight_segment.val) / 2) 1) ∧
      next.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment ∧
      (ended = true → next.recovery_exit = some ⟨row.congestion.cwnd, row.congestion.ssthresh,
        row.congestion.mss⟩) := by
  unfold arrive.Conn.enter_sack_recovery at run
  cases hr : row.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact absurd (ok_inj run).symm hne
  | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact absurd (ok_inj run).symm hne
  | None =>
  simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
  obtain ⟨prev, prevRun, -⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
  rw [prevRun, bind_ok] at run
  by_cases reached : prev < row.incarnation.congestion.recover
  · simp only [reached, ↓reduceIte] at run
    exact absurd (ok_inj run).symm hne
  simp only [reached, ↓reduceIte] at run
  by_cases empty : row.incarnation.send.una >= row.incarnation.send.max
  · simp only [empty, ↓reduceIte] at run
    exact absurd (ok_inj run).symm hne
  simp only [empty, ↓reduceIte] at run
  obtain ⟨edge, -, run⟩ := bind_ok_inv run
  by_cases atEdge : edge ≤ row.incarnation.send.una
  · simp only [atEdge, ↓reduceIte] at run
    exact absurd (ok_inj run).symm hne
  simp only [atEdge, ↓reduceIte] at run
  obtain ⟨o, oRun, run⟩ := bind_ok_inv run
  obtain ⟨flight, flightRun, run⟩ := bind_ok_inv run
  obtain ⟨dataFlight, -, run⟩ := bind_ok_inv run
  obtain ⟨⟨cg, _⟩, startRun, run⟩ := bind_ok_inv run
  obtain ⟨capped, thresholdRun, run⟩ := bind_ok_inv run
  obtain ⟨self1, capRun, run⟩ := bind_ok_inv run
  obtain ⟨self2, eceRun, run⟩ := bind_ok_inv run
  obtain ⟨self3, clearRun, run⟩ := bind_ok_inv run
  obtain ⟨rec, -, run⟩ := bind_ok_inv run
  obtain ⟨self4, budgetRun, run⟩ := bind_ok_inv run
  have flightVal : flight.val = row.send.max.val - row.send.una.val := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max row.incarnation.send.una
    have same : congestion.flight row.incarnation.send.una row.incarnation.send.max = ok f := fRun
    rw [same] at flightRun
    rw [← ok_inj flightRun]; exact fVal
  have start : cg.duplicate_acks = row.congestion.duplicate_acks ∧
      cg.round_end = row.congestion.round_end := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨threshold, thRun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec dataFlight
          row.incarnation.congestion.mss hmss
      rw [thRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      exact ⟨rfl, rfl⟩
    · obtain ⟨cg', _, lossRun, -, -, -, -, lossRe, lossDup, -, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_on_loss_total_spec
          { row.incarnation.congestion with recovery := congestion.Recovery.None }
          row.incarnation.cc.cubic dataFlight hmss
      rw [lossRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      exact ⟨lossDup, lossRe⟩
  have threshold : capped.duplicate_acks = cg.duplicate_acks ∧
      capped.round_end = cg.round_end := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at thresholdRun
      obtain ⟨_, -, thresholdRun⟩ := bind_ok_inv thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      exact ⟨rfl, rfl⟩
  have capFacts : self1.congestion.duplicate_acks = capped.duplicate_acks ∧
      self1.congestion.round_end = capped.round_end ∧ self1.send_cold = row.send_cold ∧
      self1.send = row.send ∧ self1.recovery_exit = o := by
    unfold arrive.Conn.cap_successive_loss at capRun
    split at capRun
    · rw [← ok_inj capRun]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · iterate 4 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
      iterate 2 (obtain ⟨_, _, capRun⟩ := bind_ok_inv capRun)
      rw [← ok_inj capRun]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have eceFacts : self2.congestion.duplicate_acks = self1.congestion.duplicate_acks ∧
      self2.congestion.round_end = self1.congestion.round_end ∧
      self2.send_cold = self1.send_cold ∧ self2.send = self1.send ∧
      self2.recovery_exit = self1.recovery_exit := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at eceRun
      obtain rfl := (ok_inj eceRun).symm
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at eceRun
      obtain ⟨_, -, eceRun⟩ := bind_ok_inv eceRun
      obtain rfl := (ok_inj eceRun).symm
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have clearFacts : self3.congestion = self2.congestion ∧
      self3.send_cold.prev_loss_start = self2.send_cold.prev_loss_start ∧
      self3.send_cold.prev_loss_end = self2.send_cold.prev_loss_end ∧
      self3.send = self2.send ∧
      self3.send_cold.largest_flight_segment = self2.send_cold.largest_flight_segment ∧
      self3.recovery_exit = self2.recovery_exit := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have send3 : self3.incarnation.send = row.incarnation.send :=
    clearFacts.2.2.2.1.trans (eceFacts.2.2.2.1.trans capFacts.2.2.2.1)
  have lfs3 : self3.incarnation.send_cold.largest_flight_segment =
      row.send_cold.largest_flight_segment :=
    clearFacts.2.2.2.2.1.trans
      (congrArg (·.largest_flight_segment) (eceFacts.2.2.1.trans capFacts.2.2.1))
  obtain ⟨bud, budgetShape, budgetVal⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_value_spec
    iR iM eR eM
    { self3 with
      incarnation.congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast, recover := rec },
      incarnation.send_cold := { self3.incarnation.send_cold with
        loss_flight := flight, sack_resent := 0#u64 } }
    flight row.incarnation.send.una row.incarnation.send.max
  have budgetRow := init_budget_bound_row budgetVal send3 lfs3 flightVal
  rw [budgetShape] at budgetRun
  have e4 := ok_inj budgetRun
  replace run := (TcpLayerArrive.sack_entry_refresh iR iM eR eM self4 row.incarnation.send.max row.incarnation.send.una).symm.trans run
  obtain ⟨_, maskRun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { self4 with
      incarnation.resend := conn.Resend.First,
      incarnation.ecn := TcpLayerArrive.sackEntryEcn self4.incarnation.agreed.ecn
        self4.incarnation.ecn row.incarnation.send.max,
      incarnation.send_cold := { self4.incarnation.send_cold with rxt := row.incarnation.send.una } }
  rw [maskRun] at run
  obtain rfl := (ok_inj run).symm
  subst e4
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, budgetRow, ?_, fun hend => ?_⟩
  · change self3.congestion.duplicate_acks = _
    rw [clearFacts.1, eceFacts.1, capFacts.1, threshold.1, start.1]
  · change self3.congestion.round_end = _
    rw [clearFacts.1, eceFacts.2.1, capFacts.2.1, threshold.2, start.2]
  · change flight.val = _
    exact flightVal
  · change self3.send_cold.prev_loss_start = _
    rw [clearFacts.2.1, eceFacts.2.2.1, capFacts.2.2.1]
  · change self3.send_cold.prev_loss_end = _
    rw [clearFacts.2.2.1, eceFacts.2.2.1, capFacts.2.2.1]
  · change self3.send_cold.largest_flight_segment = _
    exact lfs3
  · change self3.recovery_exit = _
    rw [clearFacts.2.2.2.2.2, eceFacts.2.2.2.2, capFacts.2.2.2.2]
    subst hend
    exact (ok_inj oRun).symm

#print axioms enter_sack_recovery_entered

/-- Leaving the SYN octet out of the flight only lowers the budget bound. -/
theorem budget_drop_syn {b F S Fi L : Nat}
    (h : b ≤ max (((F - (S + Fi) + L - 1) / L) / 2) 1) :
    b ≤ max (((F - Fi + L - 1) / L) / 2) 1 :=
  Nat.le_trans h (max_le_max (Nat.div_le_div_right (Nat.div_le_div_right (by omega))) (le_refl 1))

#print axioms budget_drop_syn

/-- The SACK entry check on a same ACK (`same_ack_congestion`'s entry disjunct),
from the row `r3` the duplicate stage left (`PreEntry` against the row `c` the
ACK check started from) to the final row `c2`, whose congestion and cold send
state are those `enter_sack_recovery` left: the duplicate count and
`round_end` of the duplicate stage's values `c3`, the loss flight SND.MAX -
SND.UNA of `c`, no segment of the new round sent, the previous loss window
of `c` kept, and the new episode's budget against `c`'s data flight
(`enter_sack_recovery_entered`; the duplicate stage keeps the send sequence
variables and the largest flight segment, `PreEntry`). -/
theorem same_ack_entry_facts {c r3 d c2 : conn.Conn B E} {c3 : congestion.Congestion} {ece : Bool}
    (hmss : r3.congestion.mss.val ≤ 65535)
    (pre : TcpLayerTopDataGeneralGoReactCong.PreEntry c r3 c3 c2.sacked)
    (sec : TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
      r3 c2.sacked c2.congestion)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM r3 ece ended = ok d)
    (hcong : c2.congestion = d.congestion) (hcold : c2.send_cold = d.send_cold) :
    c2.congestion.duplicate_acks = c3.duplicate_acks ∧
      c2.congestion.round_end = c3.round_end ∧
      c2.send_cold.loss_flight.val = c.send.max.val - c.send.una.val ∧
      c2.send_cold.ep_seg_sent.val = 0 ∧
      c2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      (1 < c2.send_cold.ep_seg_budget.val →
        0 < c.send_cold.largest_flight_segment.val ∧
        c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
          c.send_cold.largest_flight_segment.val - 1) /
            c.send_cold.largest_flight_segment.val) / 2) 1) := by
  obtain ⟨pu, pm, -, pcong, ppls, pple, -, piss, pfin, plfs⟩ := pre
  have hne : d ≠ r3 := by
    intro same
    have h0 := sec.1
    have h1 := sec.2.2.2.2.1
    rw [hcong, same, h0] at h1
    cases h1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := enter_sack_recovery_entered hmss run hne
  refine ⟨by rw [hcong, k1, pcong], by rw [hcong, k2, pcong], ?_, by rw [hcold]; exact k4,
    by rw [hcold, k5, ppls], by rw [hcold, k6, pple], ?_⟩
  · rw [hcold, k3, pu, pm]
  · intro hgt
    rw [hcold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := k7 hgt
    rw [pu, pm, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr piss,
      TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr pfin, plfs] at hb
    rw [plfs] at hpos
    exact ⟨hpos, hb⟩

#print axioms same_ack_entry_facts

/-- The SACK entry check's facts against the row `x` it ran on, carried to the
final row `c2` (the tail keeps the congestion state): when `c2` is in fast
recovery and `x` was not, the entry fired, so `SackEntryCong` holds with
`c2`'s congestion values. -/
theorem entry_sec {x d c2 : conn.Conn B E} {ece : Bool}
    (hrecX : x.congestion.recovery = .None)
    (tail : CcKeep d c2) (hentered : c2.congestion.recovery = .Fast)
    {adv : Bool}
    (branch : d = x ∨ (arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv = ok d ∧
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        x x.sacked d.congestion)) :
    TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
      x x.sacked c2.congestion := by
  obtain ⟨tcong, -, -⟩ := tail
  rcases branch with same | ⟨-, sec⟩
  · subst same
    rw [tcong, hrecX] at hentered
    cases hentered
  · rw [tcong]; exact sec

#print axioms entry_sec

/-- Whether the advancing ACK to `ack` takes the SACK entry: the final row
`c2` of the ACK check is in fast recovery and the row `c` was not in fast
recovery on a partial ACK (which keeps fast recovery, RFC 6582 section 3.2
step 3). -/
abbrev advEntered (c c2 : conn.Conn B E) (ack : U64) : Prop :=
  c2.congestion.recovery = .Fast ∧
    ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)

end EntryRow

section EntryCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (CongCwnd congCwnd_isReaction congCwnd_of_quiet_rs
  dupAcks_append_congCwnd lossEpisode_append_congCwnd rtoRecoveryPoint_append_congCwnd
  dupAcks_snoc_lossDetected rtoRecoveryPoint_snoc_lossDetected lossEpisode_snoc_lossDetected
  caGrowth_after_loss sent_index_before avoid_step sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralClassify (OpenEnv)

variable {B E : Type}

/-! ## `cong_sync` after the SACK entry on an advancing ACK -/

/-- The reaction the record enters for the SACK entry on an advancing ACK to
the row `c'`'s SND.UNA at `t`: the loss of the octet at SND.UNA, the
congestion record of the row's values, and `cwndReduced` when `reduced`. -/
def entryReaction (c' : conn.Conn B E) (t : Nat) (reduced : Bool) : List (Entry Msg) :=
  Entry.lossDetected t (UInt32.ofNat c'.send.una.val) ::
    Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
      c'.congestion.mss.val⟩ ::
    TcpLayerTopDataProcBurst.optCwnd reduced t

theorem entryReaction_loss_una (row : conn.Conn B E) (time : Nat) (reduced : Bool)
    {t : Nat} {y : UInt32} (member : Entry.lossDetected t y ∈ entryReaction row time reduced) :
    y = UInt32.ofNat row.send.una.val := by
  have equal : t = time ∧ y = UInt32.ofNat row.send.una.val := by
    cases reduced <;> simpa [entryReaction, TcpLayerTopDataProcBurst.optCwnd] using member
  exact equal.2

/-- A congestion record after a receive's RTT sample and report and a loss
detection answers no ordinary ACK: congestion avoidance grows nothing there. -/
theorem caGrowth_entry_take {M : Type} (a : Agreed) (base hs q : List (Entry M)) (e0 : Entry M)
    (t : Nat) (y : UInt32) (hhs : ∀ e ∈ hs, ∀ t c, e ≠ .congestion t c)
    (hq : ∀ e ∈ q, e.isReaction = true) {j t' : Nat} {cv' : CongestionVars}
    (hj : (hs ++ Entry.lossDetected t y :: q)[j]? = some (.congestion t' cv')) :
    caGrowth a (base ++ e0 :: (hs ++ Entry.lossDetected t y :: q).take j) = false := by
  rcases Nat.lt_or_ge j hs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj
    exact absurd rfl (hhs _ (List.mem_of_getElem? hj) t' cv')
  rcases index_split hge with rfl | ⟨j', rfl⟩
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
    cases hj
  · rw [List.take_append, List.take_of_length_le (by omega),
      show hs.length + 1 + j' - hs.length = j' + 1 by omega, List.take_succ_cons,
      show base ++ e0 :: (hs ++ Entry.lossDetected t y :: q.take j') =
        (base ++ e0 :: hs) ++ Entry.lossDetected t y :: q.take j' by simp]
    exact caGrowth_after_loss a _ _ t y (fun e he => hq e (List.mem_of_mem_take he))

#print axioms caGrowth_entry_take

/-- The entries before a receive's congestion record (an RTT sample, an urgent
report) are reaction entries. -/
theorem headEs_reactEntry (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)),
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      exact Or.inl ⟨_, _, he⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      exact Or.inr (Or.inl ⟨_, _, he⟩)

#print axioms headEs_reactEntry

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowPreviousLoss` carries over to a log with the same previous loss window
inside a loss episode (the only clause the episode changes is then empty). -/
theorem rowPreviousLoss_in_episode {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : rowPreviousLoss row inc)
    (h2 : (lossEpisode inc'.agreed (entries inc'.log)).2 =
      (lossEpisode inc.agreed (entries inc.log)).2)
    (h1 : (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true) :
    rowPreviousLoss row inc' := by
  unfold rowPreviousLoss at h ⊢
  rw [h2]
  revert h
  cases (lossEpisode inc.agreed (entries inc.log)).2 with
  | none => exact id
  | some w =>
    rintro ⟨a1, a2, a3, a4, -, a6, a7, a8⟩
    refine ⟨a1, a2, a3, a4, fun h => ?_, a6, a7, a8⟩
    rw [h] at h1
    cases h1

#print axioms rowPreviousLoss_in_episode

/-- An ACK of new data that covers the native recovery point ends any
loss episode in the log before the receive's reactions are appended. -/
theorem lossEpisode_none_after_ack_cover
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {ack : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (establishedRow : established inc.agreed inc.proto = true)
    (newAck : acksNew inc.agreed inc.proto x = true)
    (una : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (covered : c.congestion.recover.val + 1 ≤ ack) (withinFlight : ack ≤ c.send.max.val) :
    (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none := by
  cases current : (lossEpisode inc.agreed (entries inc.log)).1 with
  | none => exact lossEpisode_fst_snoc_received_none _ _ _ _ current
  | some ep =>
    obtain ⟨_, _, _, _, _, _, _, bound, _⟩ := hm.cong_sync four establishedRow
    obtain ⟨point, _, lower, _⟩ := bound ep current
    have flight := env.flight_le
    have repaired : repairs inc.agreed (entries inc.log) x = true := by
      unfold repairs
      rw [current]
      dsimp only
      rw [show proj (entries inc.log) = inc.proto from rfl, newAck, point, una,
        le32_ofNat_of_le (c.congestion.recover.val + 1) ack covered (by omega)]
      rfl
    exact lossEpisode_after_repair inc.agreed _ x m repaired

/-- An ACK of new data that covers the native recovery point ends any post-RTO recovery
point in the log (RFC 6675 section 5.1: HighACK at or past RecoveryPoint). -/
theorem rtoRecoveryPoint_none_after_ack_cover
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {ack : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (establishedRow : established inc.agreed inc.proto = true)
    (newAck : acksNew inc.agreed inc.proto x = true)
    (una : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (covered : c.congestion.recover.val + 1 ≤ ack) (withinFlight : ack ≤ c.send.max.val) :
    rtoRecoveryPoint inc.agreed (entries inc.log ++ [.received x m]) = none := by
  obtain ⟨-, -, -, -, -, -, -, -, o9, -⟩ := hm.cong_sync four establishedRow
  have hflt := env.flight_le
  have hrp : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.received x m]) =
      (match rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => none
        | some rp => if (acksNew inc.agreed (proj (entries inc.log)) x &&
            le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed (entries inc.log)) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hrp]
  cases hr : rtoRecoveryPoint inc.agreed (entries inc.log) with
  | none => rfl
  | some rp =>
    have hR := (o9.2 rp hr).1
    have hun := o9.1 (by rw [hr]; simp)
    have hle32 : le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una =
        true := by
      have hp : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
        rw [TcpLayerTopDataRfc.proj_append]; rfl
      rw [hp, una, hR]
      exact le32_ofNat_of_le _ _ covered (by omega)
    dsimp only
    simp only [show proj (entries inc.log) = inc.proto from rfl, newAck, hle32, Bool.and_self,
      ↓reduceIte]

#print axioms rtoRecoveryPoint_none_after_ack_cover

/-- **The SACK entry's step on `cong_sync`, from the row just before it.** `x` is the row the
ACK check holds right before `enter_sack_recovery` and `inc` the record's log up to the entry
(on an advancing ACK: the receive, its RTT sample, its urgent report and the pre-entry congestion
record), with `cong_sync` of `x` on `inc` (`hpre`). The entry
appends its reaction (`entryReaction`): the loss detection starts an episode at SND.NXT with
the flight SND.NXT - SND.UNA, the congestion record after it grows nothing, and the loss
detection ends the premise of every earlier repair. `c'` is the row after the entry
(`entry_core`'s facts against `x`); `hbudget` as `adv_cong_sync_entry`'s. -/
theorem entry_cong_sync_step
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {x c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {reduced : Bool}
    (hpre : Fld.cong_sync.holds lwB lwE l nm x inc)
    (hft : HasFourTuple x.state) (hest : established inc.agreed inc.proto = true)
    (hrecX : x.congestion.recovery = .None) (hdupX : x.congestion.duplicate_acks = 0#u64)
    (hrto : rtoRecoveryPoint inc.agreed (entries inc.log) = none)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat x.send.max.val)
    (hiss : (sndState inc.agreed inc.proto).iss.isSome = true)
    (huna : (sndState inc.agreed inc.proto).una = UInt32.ofNat x.send.una.val)
    (hlt : x.send.una.val < x.send.max.val)
    (hflt : x.send.max.val - x.send.una.val < 2147483648)
    (hunaC : c'.send.una = x.send.una) (hmax : c'.send.max = x.send.max)
    (hagreed : c'.agreed = x.agreed) (hends : c'.ends = x.ends)
    (hmss : c'.congestion.mss = x.congestion.mss) (hdup : c'.congestion.duplicate_acks = 0#u64)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = x.send.max.val - 1)
    (hround : c'.congestion.round_end = x.congestion.round_end)
    (hlf : c'.send_cold.loss_flight.val = x.send.max.val - x.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hpls : c'.send_cold.prev_loss_start = x.send_cold.prev_loss_start)
    (hple : c'.send_cold.prev_loss_end = x.send_cold.prev_loss_end)
    (hwin : c'.has_rx_ack_window = x.has_rx_ack_window)
    (hlast : c'.last_rx_ack_window = x.last_rx_ack_window)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log) / 2) 1) :
    Fld.cong_sync.holds lwB lwE l' nm' c' (procInc inc (entryReaction c' t reduced)) := by
  have hp := hpre
  dsimp only [Fld.holds] at hp ⊢
  intro _ _
  set tr := entries inc.log with htr
  set cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  set ld : Entry Msg := Entry.lossDetected t (UInt32.ofNat c'.send.una.val) with hldd
  set q : List (Entry Msg) :=
    Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd reduced t with hqd
  have hreact : entryReaction c' t reduced = ld :: q := rfl
  rw [hreact]
  have hqC : ∀ e ∈ q, CongCwnd e := congCwnd_of_quiet_rs (Or.inr ⟨t, reduced, rfl⟩)
  have hqR : ∀ e ∈ q, e.isReaction = true := fun e he => congCwnd_isReaction (hqC e he)
  have hent : entries (procInc inc (ld :: q)).log = tr ++ ld :: q := procInc_entries _ _
  have hagr : (procInc inc (ld :: q)).agreed = inc.agreed := rfl
  have hRE : ∀ e ∈ ld :: q, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_cons.mp he with he | he
    · rw [hldd] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, he⟩)))
    · rcases hqC e he with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
      · exact Or.inr (Or.inl ⟨_, _, h⟩)
  have hproto : (procInc inc (ld :: q)).proto = inc.proto ++ proj (ld :: q) := by
    show proj (entries (procInc inc (ld :: q)).log) = proj tr ++ _
    rw [hent, TcpLayerTopDataRfc.proj_append]
  rw [hent, hproto, hagr]
  obtain ⟨-, o2, o3, -, o5, o6, -, -, -, o10, o11, o12⟩ := hp hft hest
  have hloss1 : (lossEpisode inc.agreed tr).1 = none := by
    cases h : (lossEpisode inc.agreed tr).1 with
    | none => rfl
    | some _ =>
      have hF := o6.mpr (Or.inr (by rw [h]; rfl))
      rw [hrecX] at hF
      cases hF
  have hd0 : dupAcks inc.agreed tr = 0 := by
    have h5 := o5 (by rw [hdupX]; decide)
    rw [hdupX] at h5
    exact h5.symm
  have hsplit : tr ++ ld :: q = (tr ++ [ld]) ++ q := by simp
  set ep0 : LossEpisode :=
    { recover := (sndState inc.agreed (proj tr)).nxt,
      segments := outstandingSegments inc.agreed tr,
      flight := if (sndState inc.agreed (proj tr)).iss.isSome then
        ((sndState inc.agreed (proj tr)).nxt - (sndState inc.agreed (proj tr)).una).toNat
        else 0 }
  have hl2 : lossEpisode inc.agreed (tr ++ [ld]) = (some ep0, (lossEpisode inc.agreed tr).2) := by
    rw [hldd]
    exact lossEpisode_snoc_lossDetected _ _ _ _ hloss1
  have hlossE : lossEpisode inc.agreed (tr ++ ld :: q) =
      (some ep0, (lossEpisode inc.agreed tr).2) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC, hl2]
  have hdupE : dupAcks inc.agreed (tr ++ ld :: q) = 0 := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, hldd, dupAcks_snoc_lossDetected, hd0]
  have hrtoE : rtoRecoveryPoint inc.agreed (tr ++ ld :: q) = none := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, hldd,
      rtoRecoveryPoint_snoc_lossDetected, hrto]
  have hsplit2 : tr ++ ld :: q =
      ((tr ++ [ld]) ++ [Entry.congestion t cv]) ++ TcpLayerTopDataProcBurst.optCwnd reduced t := by
    simp [hqd]
  have hcn : congestionNow (tr ++ ld :: q) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : rxs (inc.proto ++ proj (ld :: q)) = rxs inc.proto :=
    TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hRE)
  have hnoSent : ∀ i s n, (tr ++ ld :: q)[i]? = some (.sent s n) → i < tr.length := by
    intro i s n hget
    by_contra hn
    rw [List.getElem?_append_right (by omega)] at hget
    rcases hRE _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ |
      ⟨_, _, h⟩ <;> cases h
  have hlen : (tr ++ ld :: q).length = tr.length + (ld :: q).length := List.length_append
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]; exact Iff.rfl
  · intro _; rw [hdupE, hdup]; rfl
  · rw [hrecovery, hlossE]; simp
  · rw [hlossE]; intro _; rfl
  · rw [hlossE]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, hbudget, ?_, ?_⟩
    · show (sndState inc.agreed inc.proto).nxt = _
      rw [hnxt, hrecover]
      congr 1
      omega
    · show (if (sndState inc.agreed inc.proto).iss.isSome then
          ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat
          else 0) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hiss), hnxt, huna, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hlt) (by omega)
    · rw [hrecover, hunaC]; omega
    · rw [hrecover, hmax]; omega
    · intro hpos; omega
    · intro i s n _ hget _ _ hcont _ _
      exfalso
      have hi' := hnoSent i s n hget
      have hk : (lossEpisode inc.agreed ((tr ++ ld :: q).take tr.length)).1.isSome = true :=
        hcont _ (Nat.le_of_lt hi') (by rw [hlen]; omega)
      rw [List.take_left' rfl, hloss1] at hk
      cases hk
  · rw [hrtoE]
    exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
  · rw [hwin, hrxs]; exact o10
  · intro r hr
    rw [hrxs] at hr
    rw [hlast]
    exact o11 r hr
  · obtain ⟨prev, avoid, -⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE]
      dsimp only
      revert prev
      cases (lossEpisode inc.agreed tr).2 with
      | none => intro prev; rw [hple]; exact prev
      | some w =>
        rintro ⟨a1, a2, a3, a4, -, a6, a7, a8⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hple]; exact a1
        · rw [hpls]; exact a2
        · rw [hple]; exact a3
        · rw [hpls, hple]; exact a4
        · intro h; cases h
        · rw [hpls, hple]; exact a6
        · rw [hpls, hunaC]; exact a7
        · rw [hple, hunaC]; exact a8
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      have hi' := hnoSent i s n hget
      have hget' : tr[i]? = some (.sent s n) := by
        rw [List.getElem?_append_left hi'] at hget; exact hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [hmax] at hy2
      rw [hunaC] at hy1
      rw [hlen]
      refine avoid_step hy2 (Or.inl (by rw [hround])) ?_ ?_
        (avoid i s n hi' hget' hss y hy1 hy2 hocc (stay_of_prefix ⟨_, rfl⟩ hstay))
      · refine sum_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide, htr] at hk ⊢; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · obtain ⟨j, rfl⟩ : ∃ j, k = tr.length + j := ⟨k - tr.length, by omega⟩
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          rcases j with _ | j
          · rw [List.getElem?_cons_zero, hldd]
          · rw [List.getElem?_cons_succ]
            cases hj : q[j]? with
            | none => cases congestionNow _ <;> rfl
            | some e =>
              by_cases hce : ∃ t' cv', e = .congestion t' cv'
              · obtain ⟨t', cv', rfl⟩ := hce
                have htk : (tr ++ ld :: q).take (tr.length + (j + 1)) = tr ++ ld :: q.take j := by
                  rw [List.take_append, List.take_of_length_le (by omega),
                    show tr.length + (j + 1) - tr.length = j + 1 by omega, List.take_succ_cons]
                have hcg : caGrowth inc.agreed (tr ++ ld :: q.take j) = false := by
                  rw [hldd]
                  exact caGrowth_after_loss _ _ _ _ _
                    (fun e he => hqR e (List.mem_of_mem_take he))
                rw [htk]
                cases congestionNow _ <;> simp [hcg]
              · cases e
                all_goals first
                  | exact absurd ⟨_, _, rfl⟩ hce
                  | (cases congestionNow _ <;> rfl)
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide, htr] at hk ⊢; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · refine rowRepairHistory_of_kill tr.length ld ?_ (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · intro i x' m' hi hget
        rw [hent] at hget
        exfalso
        rw [List.getElem?_append_right (by omega)] at hget
        rcases hRE _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
          ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms entry_cong_sync_step

end EntryCongSync
end TcpLayerTopDataGeneralGoAdvCongCc
