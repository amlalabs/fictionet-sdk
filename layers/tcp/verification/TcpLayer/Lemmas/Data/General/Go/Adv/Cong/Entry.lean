import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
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
    unfold conn.Conn.clear_limited_transmit at clearRun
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

/-- The SACK entry check after `advance_una_inner`, from the row `x` it ran
on (outside recovery, the duplicate count cleared, SND.UNA at `ack`, SND.MAX
the row `c`'s) to the final row `c2` (the tail keeps the congestion and cold
send state): when `c2` is in fast recovery, the entry fired, and the new
episode's budget is bounded by the data flight SND.MAX - `ack` without the
FIN octet of `c` (`x` keeps `c`'s FIN, `hfinX`) in units of `c2`'s largest
flight segment (the entry keeps it). -/
theorem entry_core {c x d c2 : conn.Conn B E} {ece : Bool} {ack : U64}
    (hmssX : x.congestion.mss.val ≤ 65535)
    (hrecX : x.congestion.recovery = .None)
    (hdupX : x.congestion.duplicate_acks = 0#u64)
    (huna : x.send.una = ack) (hmax : x.send.max = c.send.max)
    (hadv : c.send.una.val < ack.val)
    (tail : CcKeep d c2) (hentered : c2.congestion.recovery = .Fast)
    {adv : Bool}
    (branch : d = x ∨ (arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv = ok d ∧
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        x x.sacked d.congestion))
    (hfinX : x.send.fin = c.send.fin) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.round_end = x.congestion.round_end ∧
      c2.congestion.recover.val = c.send.max.val - 1 ∧
      x.congestion.recover.val + 1 ≤ ack.val ∧ ack.val < c.send.max.val ∧
      c2.send_cold.loss_flight.val = c.send.max.val - ack.val ∧
      c2.send_cold.ep_seg_sent.val = 0 ∧
      c2.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
      c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      (1 < c2.send_cold.ep_seg_budget.val →
        0 < c2.send_cold.largest_flight_segment.val ∧
        c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - ack.val) -
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c ack c.send.max + c2.send_cold.largest_flight_segment.val - 1) /
            c2.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (adv = true → c2.recovery_exit = some ⟨x.congestion.cwnd, x.congestion.ssthresh,
        x.congestion.mss⟩) ∧
      c2.settings = x.settings := by
  obtain ⟨tcong, tcold, -, texit, tset⟩ := tail
  rcases branch with same | ⟨run, sec⟩
  · subst same
    rw [tcong, hrecX] at hentered
    cases hentered
  have hne : d ≠ x := by
    intro same
    have h1 := sec.2.2.2.2.1
    rw [same, hrecX] at h1
    cases h1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := enter_sack_recovery_entered hmssX run hne
  obtain ⟨-, s2, s3, -, -, s6, s7, -⟩ := sec
  rw [huna, hmax] at s3
  rw [hmax] at s7
  refine ⟨by rw [tcong]; exact s6, by rw [tcong, k1, hdupX], by rw [tcong, k2], by rw [tcong]; exact s7,
    ?_, s3, ?_, by rw [tcold]; exact k4, by rw [tcold]; exact k5, by rw [tcold]; exact k6, ?_,
    fun hadv' => by rw [texit]; exact k9 hadv',
    by rw [tset]; exact (TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch hmssX run).2.2.1⟩
  · rw [huna] at s2
    omega
  · rw [tcold, k3, huna, hmax]
  · intro hgt
    rw [tcold] at hgt ⊢
    rw [k8]
    obtain ⟨hpos, hb⟩ := k7 hgt
    rw [huna, hmax, TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr hfinX] at hb
    exact ⟨hpos, budget_drop_syn hb⟩

#print axioms entry_core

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

/-- The row the ACK check leaves when the advancing ACK to `ack` takes the
SACK entry (`advEntered`), from fast recovery after a full ACK or from
outside it, ECN-Echo taken or not, for either controller: fast recovery at
SND.MAX, the duplicate count cleared, SMSS kept, `round_end` kept or at
SND.MAX, `recover` covered by `ack` before the entry, the loss flight
SND.MAX - `ack`, no segment of the new round sent, and the previous loss
window the advance left (`finish_fast_recovery`'s after a full ACK,
`prevAfter` outside fast recovery); and the row `x` the SACK check ran on (SND.UNA
at `ack`, SND.MAX and SMSS of `c`, the scoreboard `c2` keeps) with the entry's
`SackEntryCong` facts against it (`entry_sec`). -/
theorem adv_entry_row (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hent : advEntered c c2 ack) :
    c2.congestion.recovery = .Fast ∧
      c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      (c2.congestion.round_end.val = c.congestion.round_end.val ∨
        c2.congestion.round_end.val = c.send.max.val) ∧
      c2.congestion.recover.val = c.send.max.val - 1 ∧
      c.congestion.recover.val + 1 ≤ ack.val ∧ ack.val < c.send.max.val ∧
      c2.send_cold.loss_flight.val = c.send.max.val - ack.val ∧
      c2.send_cold.ep_seg_sent.val = 0 ∧
      (c.congestion.recovery = .Fast →
        c2.send_cold.prev_loss_start = ack ∧
        c2.send_cold.prev_loss_end.val =
          (if ack.val < c.send.max.val then
            max (ack.val + max c.send_cold.loss_flight.val 1) c.send.max.val else 0)) ∧
      (c.congestion.recovery ≠ .Fast →
        c2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
        c2.send_cold.prev_loss_end = prevAfter c.send_cold.prev_loss_end ack c.send.max) ∧
      (1 < c2.send_cold.ep_seg_budget.val →
        0 < c2.send_cold.largest_flight_segment.val ∧
        c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - ack.val) -
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c ack c.send.max + c2.send_cold.largest_flight_segment.val - 1) /
            c2.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (∃ x : conn.Conn B E, x.send.una = ack ∧ x.send.max = c.send.max ∧
        c2.sacked = x.sacked ∧ x.congestion.mss = c.congestion.mss ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          x x.sacked c2.congestion ∧
        c2.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
        c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
        c2.recovery_exit = some ⟨x.congestion.cwnd, x.congestion.ssthresh, x.congestion.mss⟩ ∧
        c2.settings = x.settings) := by
  obtain ⟨hentered, hnp⟩ := hent
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  by_cases hf : c.congestion.recovery = .Fast
  · have hgt : c.congestion.recover.val < ack.val := by
      by_contra h
      exact hnp ⟨hf, by omega⟩
    obtain ⟨ece, x, d, -, full, -, xuna, xmax, -, xsk, tail, branch, -, xfin, _⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        hiu hgo hlift hadv hle hf hcms (hsum hf)
    obtain ⟨f1, f2, f3, f4, f5, -, -, f8, f9, -⟩ := full hgt
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [f3]; exact hmss) f1 f4 xuna xmax hadv tail hentered branch xfin
    refine ⟨hentered, r1.trans f3, r2, Or.inr (by rw [r3, f5]), r4, by rw [← f2]; exact r5, r6, r7,
      r8, fun _ => ⟨r9.trans f8, by rw [r10]; exact f9⟩, fun h => absurd hf h, r11,
      x, xuna, xmax, xsk, f3, entry_sec f1 tail hentered branch, r9, r10, r12 rfl, r13⟩
  by_cases hE : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨ce, x, d, frame, -, round, xcong, xcold, xuna, xmax, -, xsk, tail, branch, -, xfin, -⟩ :=
      adv_ack_congestion_cases_ece lwE hsacked hlim hwfc
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hE.1 hE.2
    obtain ⟨m1, m2, -⟩ := frame
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [xcong]; show ce.mss.val ≤ 65535; rw [m1]; exact hmss)
        (by rw [xcong]) (by rw [xcong]) xuna xmax hadv tail hentered branch xfin
    refine ⟨hentered, by rw [r1, xcong]; exact m1, r2, ?_, r4,
      by rw [xcong] at r5; rw [← m2]; exact r5, r6, r7, r8, fun h => absurd h hf,
      fun _ => ⟨r9.trans xcold.2.2.2.1, r10.trans xcold.2.2.2.2⟩, r11,
      x, xuna, xmax, xsk, by rw [xcong]; exact m1,
      entry_sec (by rw [xcong]) tail hentered branch, r9, r10, r12 rfl, r13⟩
    rw [r3, xcong]
    rcases round with h | h
    · exact Or.inl (congrArg UScalar.val h)
    · exact Or.inr (congrArg UScalar.val h)
  · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
    obtain ⟨_, cg, x, d, step, xcong, xcold, -, xuna, xmax, -, xsk, tail, branch, -, -, -, -, xfin⟩ :=
      adv_ack_congestion_cases_cc lwE hsacked hlim hmss
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hnoece hcms
    have shape : cg.mss = c.congestion.mss ∧ cg.recover = c.congestion.recover ∧
        cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 ∧
        (cg.round_end.val = c.congestion.round_end.val ∨ cg.round_end.val = c.send.max.val) := by
      rcases step with hopen | ⟨-, hshape⟩
      · obtain ⟨heq, -, -, hround⟩ := open_ack_step hopen
        refine ⟨by rw [heq], by rw [heq], by rw [heq], by rw [heq], ?_⟩
        rcases hround with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl (congrArg UScalar.val h)
        · exact Or.inr h
      · exact ⟨by rw [hshape.1], by rw [hshape.1], by rw [hshape.1], by rw [hshape.1],
          Or.inl (by rw [hshape.1])⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := shape
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
      entry_core (by rw [xcong, g1]; exact hmss)
        (by rw [xcong]; exact g3) (by rw [xcong]; exact g4) xuna xmax hadv tail hentered branch xfin
    refine ⟨hentered, by rw [r1, xcong]; exact g1, r2, by rw [r3, xcong]; exact g5, r4,
      by rw [xcong, g2] at r5; exact r5, r6, r7, r8, fun h => absurd h hf,
      fun _ => ⟨r9.trans xcold.2.2.2.1, r10.trans xcold.2.2.2.2⟩, r11,
      x, xuna, xmax, xsk, by rw [xcong]; exact g1,
      entry_sec (by rw [xcong]; exact g3) tail hentered branch, r9, r10, r12 rfl, r13⟩

#print axioms adv_entry_row

/-- **No CUBIC epoch after an advancing SACK entry**: the ACK check that takes the SACK entry on
an advancing ACK (`advEntered`) leaves no active CUBIC epoch, given the row's own `cubic_sync`
(an active epoch only under CUBIC, outside fast recovery). From fast recovery the epoch was not
active before; with ECN-Echo an active epoch keeps the row outside fast recovery; otherwise an
active epoch means the entry did not run. -/
theorem adv_entry_epoch_off (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hepo : c.cc.cubic.epoch_active = true →
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
    (hent : advEntered c c2 ack) :
    c2.cc.cubic.epoch_active = false := by
  cases hact : c2.cc.cubic.epoch_active with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨hentered, hnp⟩ := hent
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  by_cases hf : c.congestion.recovery = .Fast
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, epoch, -⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        hiu hgo hlift hadv hle hf hcms (hsum hf)
    exact (hepo (epoch hact)).2 hf
  by_cases hE : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, epoch, -⟩ :=
      adv_ack_congestion_cases_ece lwE hsacked hlim hwfc
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hE.1 hE.2
    exact (epoch (fun e => (hepo e).1) hact).2.2 hentered
  · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
    obtain ⟨_, cg, x, d, step, xcong, -, -, -, -, -, -, tail, -, -, -, -, epoch, -⟩ :=
      adv_ack_congestion_cases_cc lwE hsacked hlim hmss
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hf hnoece hcms
    have hdx : d = x := epoch (fun e => (hepo e).1) hact
    have hcg : cg.recovery = .None := by
      rcases step with hopen | ⟨-, hshape⟩
      · obtain ⟨heq, -, -, -⟩ := open_ack_step hopen
        rw [heq]
      · rw [hshape.1]
    have h1 : c2.congestion.recovery = cg.recovery := by
      rw [tail.1, hdx, xcong]
    rw [h1, hcg] at hentered
    cases hentered

#print axioms adv_entry_epoch_off

end EntryRow

/-! ## `cong_sync` after the SACK entry on an advancing ACK -/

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

/-- `RowMatchesInc.cong_sync` of the processed row after an advancing ACK that
takes the SACK entry (RFC 6675 section 5), for the record's new log
`inc.log ++ .received x m :: headEs ++ entryReaction`. The log: the receive
ends any loss episode (it covers `recover`), and the loss detection starts
one at SND.NXT with the flight SND.NXT - SND.UNA. The row facts are
`adv_entry_row`'s. One premise about the new episode, as
`same_ack_cong_sync_third`'s: `hbudget`, the segment budget
`init_recovery_budget` sets against the log's outstanding segments. `hprevL`: the
previous loss window the receive leaves (`adv_prev_loss` or
`adv_prev_loss_finish`). -/
theorem adv_cong_sync_entry
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hadv : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hguard : c.congestion.recover.val + 1 ≤ c'.send.una.val)
    (hlt : c'.send.una.val < c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hdup : c'.congestion.duplicate_acks = 0#u64)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = c.send.max.val - 1)
    (hround : c'.congestion.round_end.val = c.congestion.round_end.val ∨
      c'.congestion.round_end.val = c.send.max.val)
    (hlf : c'.send_cold.loss_flight.val = c.send.max.val - c'.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hprevL : rowPreviousLoss c' (procInc inc (Entry.received x m :: headEs t optRtt optUrg)))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  dsimp only [Fld.holds]
  intro _ _
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg
  set cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  set ld : Entry Msg := Entry.lossDetected t (UInt32.ofNat c'.send.una.val) with hldd
  set q : List (Entry Msg) :=
    Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd reduced t with hqd
  set rx : Entry Msg := Entry.received x m with hrxd
  have hreact : entryReaction c' t reduced = ld :: q := rfl
  rw [hreact]
  have hqC : ∀ e ∈ q, CongCwnd e := congCwnd_of_quiet_rs (Or.inr ⟨t, reduced, rfl⟩)
  have hqR : ∀ e ∈ q, e.isReaction = true := fun e he => congCwnd_isReaction (hqC e he)
  have hq3H : ∀ e ∈ hs, Quiet3 e ∧ ∀ t c, e ≠ .congestion t c := headEs_quiet3 t optRtt optUrg
  have hneuH : ∀ e ∈ hs, Neutral e := fun e he => (hq3H e he).1.neutral
  -- the log and its projection
  set pre : List (Entry Msg) := tr ++ rx :: hs with hpred
  have hent : entries (procInc inc (rx :: (hs ++ ld :: q))).log = tr ++ rx :: (hs ++ ld :: q) :=
    procInc_entries _ _
  have hagr : (procInc inc (rx :: (hs ++ ld :: q))).agreed = inc.agreed := rfl
  have hRE : ∀ e ∈ hs ++ ld :: q, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact headEs_reactEntry t optRtt optUrg e he
    · rcases List.mem_cons.mp he with he | he
      · rw [hldd] at he
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, he⟩)))
      · rcases hqC e he with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
        · exact Or.inr (Or.inl ⟨_, _, h⟩)
  have hproto : (procInc inc (rx :: (hs ++ ld :: q))).proto =
      inc.proto ++ [.received x] ++ proj (hs ++ ld :: q) :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc _ _ _ _
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have hprojH : proj hs = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases (hq3H e he).1 with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hprojPre : proj pre = inc.proto ++ [.received x] := by
    rw [hpred, show tr ++ rx :: hs = (tr ++ [rx]) ++ hs by simp,
      TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil,
      hproj]
    rfl
  have hRS : ∀ e ∈ hs ++ ld :: q, ∀ s n, e ≠ .sent s n := by
    intro e he s n h
    rcases hRE e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
      (rw [h] at h'; cases h')
  have hRR : ∀ e ∈ hs ++ ld :: q, ∀ x' m', e ≠ .received x' m' := by
    intro e he x' m' h
    rcases hRE e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
      (rw [h] at h'; cases h')
  have hsplit : tr ++ rx :: (hs ++ ld :: q) = (pre ++ [ld]) ++ q := by simp [hpred]
  have hpreSplit : pre = (tr ++ [rx]) ++ hs := by simp [hpred]
  -- the old row's field
  obtain ⟨-, o2, o3, -, -, o6, o7, -, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
  have hflt := env.flight_le
  -- the receive ends any loss episode: it covers `recover`
  have hloss1 : (lossEpisode inc.agreed (tr ++ [rx])).1 = none :=
    lossEpisode_none_after_ack_cover env hm hft hestL hnew huna' hguard (Nat.le_of_lt hlt)
  have hlossPre : lossEpisode inc.agreed pre = lossEpisode inc.agreed (tr ++ [rx]) := by
    rw [hpreSplit, lossEpisode_append_neutral _ _ _ hneuH]
  have hnxtP : (sndState inc.agreed (proj pre)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojPre, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2]
    exact env.snd_nxt
  have hissP : (sndState inc.agreed (proj pre)).iss.isSome = true := by
    rw [hprojPre, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
    exact hiss
  have hunaP : (sndState inc.agreed (proj pre)).una = UInt32.ofNat c'.send.una.val := by
    rw [hprojPre]; exact huna'
  set ep0 : LossEpisode :=
    { recover := (sndState inc.agreed (proj pre)).nxt,
      segments := outstandingSegments inc.agreed pre,
      flight := if (sndState inc.agreed (proj pre)).iss.isSome then
        ((sndState inc.agreed (proj pre)).nxt - (sndState inc.agreed (proj pre)).una).toNat
        else 0 }
  have hl2 : lossEpisode inc.agreed (pre ++ [ld]) = (some ep0, (lossEpisode inc.agreed pre).2) := by
    rw [hldd]
    exact lossEpisode_snoc_lossDetected _ _ _ _ (by rw [hlossPre]; exact hloss1)
  have hlossE : lossEpisode inc.agreed (tr ++ rx :: (hs ++ ld :: q)) =
      (some ep0, (lossEpisode inc.agreed pre).2) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC, hl2]
  -- the other log observers
  have hdupE : dupAcks inc.agreed (tr ++ rx :: (hs ++ ld :: q)) = 0 := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, hldd, dupAcks_snoc_lossDetected, hpreSplit,
      dupAcks_append_neutral _ _ _ hneuH, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj, hnew]
    rfl
  have hrtoE : rtoRecoveryPoint inc.agreed (tr ++ rx :: (hs ++ ld :: q)) = none := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, hldd, rtoRecoveryPoint_snoc_lossDetected,
      hpreSplit, rtoRecoveryPoint_append_neutral _ _ _ hneuH]
    exact rtoRecoveryPoint_none_after_ack_cover env hm hft hestL hnew huna' hguard
      (Nat.le_of_lt hlt)
  have hsplit2 : tr ++ rx :: (hs ++ ld :: q) =
      ((pre ++ [ld]) ++ [Entry.congestion t cv]) ++ TcpLayerTopDataProcBurst.optCwnd reduced t := by
    simp [hpred, hqd]
  have hcn : congestionNow (tr ++ rx :: (hs ++ ld :: q)) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj (hs ++ ld :: q))).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hRE),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]; exact Iff.rfl
  · intro _; rw [hdupE, hdup]; rfl
  · rw [hrecovery, hlossE]; simp
  · rw [hlossE]; intro _; rfl
  · -- the new loss episode
    rw [hlossE]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, hbudget, ?_, ?_⟩
    · show (sndState inc.agreed (proj pre)).nxt = _
      rw [hnxtP, hrecover]
      congr 1
      omega
    · show (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hissP), hnxtP, hunaP, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hlt) (by omega)
    · rw [hrecover]; omega
    · rw [hrecover, hmax]; omega
    · intro hpos; omega
    · -- an earlier send is in no running episode at the ACK itself, which ends any
      intro i s n _ hget _ _ hcont _ _
      exfalso
      obtain ⟨hi', -⟩ := sent_index_before hRS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      have hk : (lossEpisode inc.agreed ((tr ++ rx :: (hs ++ ld :: q)).take
          (tr.length + 1))).1.isSome = true :=
        hcont _ (by omega) (by simp [hent])
      have htake : (tr ++ rx :: (hs ++ ld :: q)).take (tr.length + 1) = tr ++ [rx] := by
        simp [List.take_append]
      rw [htake, hloss1] at hk
      cases hk
  · rw [hrtoE]
    exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨-, avoid, -⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · refine rowPreviousLoss_in_episode hprevL ?_ ?_
      · rw [hent, hagr, hlossE, procInc_entries]
        all_goals rfl
      · rw [hent, hagr, hlossE]
        all_goals rfl
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_before hRS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [hmax] at hy2
      have hlen : (tr ++ rx :: (hs ++ ld :: q)).length =
          tr.length + ((hs ++ ld :: q).length + 1) := by
        rw [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 hround ?_ ?_ (avoid i s n hi' hget' hss y (by omega) hy2 hocc (stay_of_prefix ⟨_, rfl⟩ hstay))
      · refine sum_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide, htr] at hk ⊢; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · rcases index_split hk1 with rfl | ⟨j, rfl⟩
          · rw [get_at_arrival]
          · rw [get_after_arrival, take_after_arrival]
            cases hj : (hs ++ ld :: q)[j]? with
            | none => cases congestionNow _ <;> rfl
            | some e =>
              by_cases hce : ∃ t' cv', e = .congestion t' cv'
              · obtain ⟨t', cv', rfl⟩ := hce
                have hcg : caGrowth inc.agreed (tr ++ rx :: (hs ++ ld :: q).take j) = false := by
                  rw [hldd] at hj ⊢
                  exact caGrowth_entry_take inc.agreed tr hs q rx t _ (fun e he => (hq3H e he).2)
                    hqR hj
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
    · -- the repair history: the loss detection ends the premise of every earlier repair
      refine rowRepairHistory_of_kill (tr.length + 1 + hs.length) ld ?_ (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, get_after_arrival, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · intro i x' m' hi hget
        rw [hent] at hget
        exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
        rw [get_after_arrival] at hget
        exact hRR _ (List.mem_of_getElem? hget) x' m' rfl

#print axioms adv_cong_sync_entry

/-- **The SACK entry's step on `cong_sync`, from the row just before it.** `x` is the row the
ACK check holds right before `enter_sack_recovery` and `inc` the record's log up to the entry
(on an advancing ACK: the receive, its RTT sample, its urgent report and the pre-entry congestion
record, RULING 2026-11-29 10:47:51), with `cong_sync` of `x` on `inc` (`hpre`). The entry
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

/-! ## `cong_sync` on the advancing slice, from the run -/

section EntryCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The advancing ACK that takes the SACK entry (`advEntered`), using fields
kept by its receive tail: `cong_sync` of the processed row for the log with
`entryReaction` (`adv_entry_row`, `adv_cong_sync_entry`), for either
controller, from fast recovery after a full ACK or from outside it, ECN-Echo
taken or not. Named inputs: `hsaved` (the saved loss flight's bound, in
fast recovery) and `hbudget` (`adv_cong_sync_entry`'s). -/
theorem adv_cong_sync_of_ack_view_entry (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (view : ackView c' = ackView c2) (cold : c'.send_cold = c2.send_cold)
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hent : advEntered c c2 ack)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [vsend, una2']
  have hmx : c'.send.max = c.send.max := by rw [vsend, max2]
  -- the row the SACK entry leaves
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rFast, rOpen, -⟩ :=
    adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim env.cong
      notSynReceived notTimeWait hiu env.next_lim
      env.send_shift hgo hlift hadv range.2 env.cold hsum hent
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hwin : c'.has_rx_ack_window = true := by rw [vhas, has2]
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  -- the previous loss window the receive leaves
  have hneu : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)), Neutral e :=
    fun e he => (headEs_quiet3 t optRtt optUrg e he).1.neutral
  have hents : entries (procInc inc (Entry.received x m :: headEs t optRtt optUrg)).log =
      (entries inc.log ++ [Entry.received x m]) ++ headEs t optRtt optUrg := by
    rw [procInc_entries]; simp
  obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: headEs t optRtt optUrg)) := by
    by_cases hF : c.congestion.recovery = .Fast
    · have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
        rcases o6.mp hF with h | h
        · exact o7 h
        · exact h
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
      obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
      obtain ⟨p1, p2⟩ := rFast hF
      exact adv_prev_loss_finish (m := m) hep e1 e2 (hsaved hF) e3 (by rw [hua]; omega) hnew
        env.snd_nxt (by rw [hua]; exact range.2) huna'' env.flight_le
        (by rw [cold, hua]; exact p1) (by rw [cold, hua]; exact p2) hneu hents rfl
    · have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hF
      obtain ⟨p1, p2⟩ := rOpen hF
      exact adv_prev_loss (m := m) o12.1 hep hnew env.snd_nxt (by rw [hua]; exact hadv)
        (by rw [hua]; exact range.2) huna'' (by have := env.flight_le; omega)
        (by rw [cold]; exact p1) (by rw [cold, hua]; exact p2) hneu hents rfl
  exact adv_cong_sync_entry env hm hft hestL hiu hact hack hnew (by rw [hua]; exact hadv) huna''
    (by rw [hua]; exact r5) (by rw [hua]; exact r6) hmx (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact r1) (by rw [vcong]; exact r2) (by rw [vcong]; exact r0)
    (by rw [vcong]; exact r4) (by rw [vcong]; exact r3) (by rw [cold, hua]; exact r7)
    (by rw [cold]; exact r8) hprevL hwin hlastw hbudget

#print axioms adv_cong_sync_of_ack_view_entry

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack` and takes the SACK entry
(`advEntered`; RFC 6675 section 5), for the record's log with
`entryReaction`. Named inputs as `adv_cong_sync_of_ack_view_entry`'s. -/
theorem adv_cong_sync_slice_entry (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hent : advEntered c c2 ack)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        entryReaction c' t reduced))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact adv_cong_sync_of_ack_view_entry lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) view cold
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hent hsaved hbudget

#print axioms adv_cong_sync_slice_entry

end EntryCongSlice

section HostCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack`, in fast recovery or not, with or
without a previous loss window, for either controller and either ECN
agreement, with the segment's ECN-Echo taken or not, the SACK entry taken or
not (`advEntered`, RFC 6675 section 5): without the entry the record's
reaction is the congestion record of the row's values
(`adv_cong_sync_slice_cc`, `adv_cong_sync_slice_ece`,
`adv_cong_sync_slice_fast`), with it `entryReaction`
(`adv_cong_sync_slice_entry`). In fast recovery the saved loss flight's bound
is read from the record's valid log (`valid`, `saved_flight_from_log`); the
round's send count after a partial ACK is the native one, kept or ended.
Named input: on the entry `hbudget`. -/
theorem adv_cong_sync_slice_any {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (hwf : RingWf (bufLaw laws) c.recv_buffer)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length -
          c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hbudget : advEntered c c2 ack → c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          entryReaction c' t reduced)))) := by
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 := by
    intro hF
    have hft : HasFourTuple c.state := hest.hasFourTuple
    have hestL : established inc.agreed inc.proto = true := by
      have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      unfold established; rw [env.peer_syn, hsynA]; rfl
    exact TcpLayerTopTimersTickRtoOk.saved_flight_from_log hm valid hft hestL hF
  refine ⟨fun hno => ?_, fun hent => adv_cong_sync_slice_entry (bufLaw laws) (runsLaw laws) env hm
    hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu
    hact hlift hadv huna' hent hsaved (hbudget hent)⟩
  have quiet : c2.congestion.recovery = .Fast →
      c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val := by
    intro h2
    by_contra hn
    exact hno ⟨h2, hn⟩
  by_cases hF : c.congestion.recovery = .Fast
  · exact adv_cong_sync_slice_fast (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF (fun h => (quiet h).2) (hsaved hF)
  have quiet' : c2.congestion.recovery ≠ .Fast := fun h => hF (quiet h).1
  by_cases hE : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
  · exact adv_cong_sync_slice_ece (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF hE.1 hE.2 quiet'
  · refine adv_cong_sync_slice_cc (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF ?_ quiet'
    cases hk : c.agreed.ecn
    · exact Or.inl rfl
    · right
      cases h2 : x.seg.header.flags.ece
      · rfl
      · exact absurd ⟨hk, h2⟩ hE

#print axioms adv_cong_sync_slice_any

end HostCongSlice

end TcpLayerTopDataGeneralGoAdvCongCc
