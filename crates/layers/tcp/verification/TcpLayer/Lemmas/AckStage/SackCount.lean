import TcpLayer.Lemmas.AckStage.FastGate
import TcpLayer.Lemmas.Close.Arrive.CcSpec.DuplicateCases
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvanceUnaInnerFast
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksLearned

/-! # The count of ACKs with a new SACK block across the ACK stage

RFC 6675 section 5 counts an ACK that has a new SACK block, whether or not it advances SND.UNA, and
starts from zero after an ACK of new data. `sack_count` says what the ACK stage makes of
that count (`sack_dups`), and when a Limited Transmit credit is left with SACK on. `pruned` says
what it makes of the scoreboard that holds the ACK's blocks. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)
open TcpLayerTopAckStageGate (LimitedMask)
open TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopAckStageSackCount

variable {B E : Type}

/-- SND.UNA after the ACK. -/
def unaAfter (before : conn.Conn B E) (ack : U64) : U64 :=
  if before.send.una.val < ack.val then ack else before.send.una

/-- After the ACK our SYN is acknowledged and something is in flight. -/
def FlightLeft (before : conn.Conn B E) (ack : U64) : Prop :=
  before.send.iss.val < (unaAfter before ack).val ∧ (unaAfter before ack).val < before.send.max.val

/-- The count the ACK adds to: an ACK of new data starts it again. -/
def dupsFrom (before : conn.Conn B E) (ack : U64) : U8 :=
  if before.send.una.val < ack.val then 0#u8 else before.send_cold.sack_dups

/-- The count and the credit after the ACK stage. `learned`: the ACK had a new SACK block. -/
structure SackCount (before row : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (hasSack learned : Bool) : Prop where
  exits : row.congestion.recovery ≠ .Fast → before.congestion.recovery = .Fast →
    before.send.una.val < ack.val ∧ before.congestion.recover.val < ack.val
  fast : row.congestion.recovery = .Fast → row.send_cold.sack_dups.val ≤ (dupsFrom before ack).val
  counted : row.congestion.recovery ≠ .Fast → learned = true → FlightLeft before ack →
    row.send_cold.sack_dups = TcpEffect.enterSackDups (dupsFrom before ack)
  kept : row.congestion.recovery ≠ .Fast → ¬ (learned = true ∧ FlightLeft before ack) →
    row.send_cold.sack_dups = dupsFrom before ack
  credit : row.congestion.recovery ≠ .Fast → before.agreed.sack ≠ .Off →
    row.send_cold.limited_credit ≠ 0#u8 →
    (learned = true ∧ FlightLeft before ack ∧ row.send_cold.sack_dups.val < 3 ∧
        row.sacked.dropped.val ≤ (unaAfter before ack).val) ∨
      (¬ before.send.una.val < ack.val ∧ ¬ (learned = true ∧ FlightLeft before ack) ∧
        (before.send.una.val ≤ ack.val → hasSack = true → FlightLeft before ack →
          row.sacked.dropped.val ≤ (unaAfter before ack).val) ∧
        ¬ CountedDuplicate before seg ack ∧
        row.send_cold.limited_credit = before.send_cold.limited_credit)

/-- A step after the ACK stage that keeps the congestion state, the counters and the scoreboard. -/
theorem SackCount.after {before row row1 : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {hasSack learned : Bool} (count : SackCount before row seg ack hasSack learned)
    (congestion : row1.congestion = row.congestion) (cold : row1.send_cold = row.send_cold)
    (board : row1.sacked = row.sacked) : SackCount before row1 seg ack hasSack learned := by
  obtain ⟨exits, fast, counted, kept, credit⟩ := count
  constructor <;> rw [congestion] <;> try rw [cold]
  · exact exits
  · exact fast
  · exact counted
  · exact kept
  · rw [board]
    exact credit

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `enter_sack_recovery` only counts the ACK, or enters fast recovery with the count at zero. -/
theorem enter_sack_counted {x d : conn.Conn B E} {ece advancing learned : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM x ece advancing learned = ok d) :
    TcpEffect.EnterSackDupStep iR iM eR eM x ece learned d ∨
      (d.congestion.recovery = .Fast ∧ d.send_cold.sack_dups = 0#u8) := by
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM run with
  | inRecovery _ step | beforeRecover _ step _ _ | noLostEdge _ step _ _ _ _ _ _ => exact .inl step
  | noFlight _ _ _ idle => exact .inl (.keep (.inr (.inr (.inl idle))))
  | entered _ _ _ _ _ _ _ _ _ _ _ _ _ budgetRun refreshRun =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refreshRun
    rw [TcpEffect.init_recovery_budget_eq] at budgetRun
    cases ok_inj budgetRun
    exact .inr ⟨rfl, rfl⟩

/-- The count and the credit before `enter_sack_recovery`. -/
private structure AckedCount (before acked : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (learned : Bool) : Prop where
  exits : acked.congestion.recovery ≠ .Fast → before.congestion.recovery = .Fast →
    before.send.una.val < ack.val ∧ before.congestion.recover.val < ack.val
  fast : acked.send_cold.sack_dups.val ≤ (dupsFrom before ack).val
  slow : acked.congestion.recovery ≠ .Fast → acked.send_cold.sack_dups = dupsFrom before ack
  credit : acked.congestion.recovery ≠ .Fast → before.agreed.sack ≠ .Off →
    acked.send_cold.limited_credit ≠ 0#u8 →
    (learned = true ∧ FlightLeft before ack) ∨
      (¬ before.send.una.val < ack.val ∧ ¬ CountedDuplicate before seg ack ∧
        acked.send_cold.limited_credit = before.send_cold.limited_credit)

variable {lwE : PoolProofs.Lawful eR eM} {before row prepared acked selected : conn.Conn B E}
  {threshold : U64} {seg : arrive.Seg} {ack : U64}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
  {hasSack ece learned : Bool}

private theorem acked_count
    (facts : AckSackStageFacts iR iM eR eM lwE before threshold row prepared acked selected seg ack
      sack sack_len hasSack ece learned)
    (mss : before.congestion.mss.val ≤ 65535) (limited : LimitedMask before) :
    AckedCount before acked seg ack learned := by
  have cold := facts.prepared_cold
  have stayed (fast : before.congestion.recovery = .Fast) : prepared.congestion.recovery = .Fast :=
    facts.ece_frame.recovery_kept.trans fast
  by_cases advances : before.send.una.val < ack.val
  · obtain ⟨advanced, run, same⟩ := (facts.advancing advances).1
    have none : acked.send_cold.limited_credit = 0#u8 := by
      rw [same]
      exact (TcpLayerTopAckStageGate.advance_una_inner_gate iR iM eR eM _ _ _ _ _ run).2.2.2.1
        (facts.prepared_limited limited)
    have zero : acked.send_cold.sack_dups = dupsFrom before ack := by
      rw [dupsFrom, ite_eq_left advances, same]
      change advanced.send_cold.sack_dups = 0#u8
      exact TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero run
        (.inr facts.prepared_mask.2)
    refine ⟨fun slow fast => ⟨advances, ?_⟩, Nat.le_of_eq (congrArg UScalar.val zero), fun _ => zero,
      fun _ _ some => absurd none some⟩
    by_contra partialAck
    rw [← show prepared.congestion.recover = before.congestion.recover from
      facts.ece_frame.recover_kept] at partialAck
    have still := ((TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_fast run (stayed fast)
      (.inr facts.prepared_mask.2) fun full => absurd full partialAck).1 (Nat.le_of_not_lt partialAck)).1
    exact slow (by rw [same]; exact still)
  · have from_ : dupsFrom before ack = prepared.send_cold.sack_dups := by
      rw [dupsFrom, ite_eq_right advances, cold]
    have una : unaAfter before ack = before.send.una := ite_eq_right advances
    have flight : TcpEffect.AckOfFlight prepared ack ↔ TcpEffect.AckOfFlight before ack := by
      unfold TcpEffect.AckOfFlight
      rw [facts.prepared_una, facts.prepared_max, facts.prepared_iss]
    have credit : prepared.send_cold.limited_credit = before.send_cold.limited_credit := by rw [cold]
    have mss : prepared.congestion.mss.val ≤ 65535 := by rw [facts.ece_frame.mss_kept]; exact mss
    cases facts.duplicate_run advances with
    | ran atUna run =>
      have left : FlightLeft before ack := by
        obtain ⟨_, below, synchronized⟩ := flight.mp atUna
        rw [FlightLeft, una]
        exact ⟨synchronized, below⟩
      have gate := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM _ _ _ _ _ mss run
      have counts : acked.send_cold.sack_dups.val ≤ (dupsFrom before ack).val ∧
          (acked.congestion.recovery ≠ .Fast → acked.send_cold.sack_dups = dupsFrom before ack ∧
            acked.congestion.recovery = prepared.congestion.recovery) := by
        rw [from_]
        rcases TcpLayerTopCloseArriveCcSpec.duplicate_cases mss run with ⟨-, starts⟩ | ⟨-, keeps⟩
        · exact ⟨by rw [starts.sack_dups]; exact Nat.zero_le _, fun slow => absurd starts.recovery slow⟩
        · exact ⟨Nat.le_of_eq (congrArg UScalar.val keeps.sack_dups), fun _ => ⟨keeps.sack_dups, keeps.recovery⟩⟩
      refine ⟨fun slow fast => absurd ((counts.2 slow).2.trans (stayed fast)) slow, counts.1,
        fun slow => (counts.2 slow).1, fun slow on some => ?_⟩
      rcases (gate.outside_fast slow).2 some with ⟨other, same⟩ | ⟨_, _, off | news⟩
      · refine .inr ⟨advances, fun counted => other ?_, same.trans credit⟩
        have counts := (countedDuplicate_iff.mp counted).2
        exact { counts with
          heard := facts.prepared_seen_window.trans counts.heard
          same_window := facts.prepared_window.trans counts.same_window }
      · exact absurd (facts.prepared_agreed ▸ off) on
      · exact .inl ⟨news, left⟩
    | kept same carries =>
      subst same
      refine ⟨fun slow fast => absurd (stayed fast) slow,
        Nat.le_of_eq (congrArg UScalar.val from_.symm), fun _ => from_.symm, fun _ _ _ =>
        .inr ⟨advances, fun counted => ?_, credit⟩⟩
      obtain ⟨atUna, counts⟩ := countedDuplicate_iff.mp counted
      exact carries (flight.mpr atUna) ⟨counts.no_text, counts.no_fin⟩

/-- The count and the credit after the ACK stage, with the scoreboard as the SACK option left it. -/
theorem sack_count
    (facts : AckSackStageFacts iR iM eR eM lwE before threshold row prepared acked selected seg ack
      sack sack_len hasSack ece learned)
    (mss : before.congestion.mss.val ≤ 65535) (limited : LimitedMask before)
    (upper : ack.val ≤ before.send.max.val) :
    SackCount before row seg ack hasSack learned := by
  have start := acked_count facts mss limited
  have una : acked.send.una = unaAfter before ack := facts.acked_una
  have left : FlightLeft before ack ↔
      acked.send.iss.val < acked.send.una.val ∧ acked.send.una.val < acked.send.max.val := by
    rw [una, facts.acked_max, facts.acked_iss, FlightLeft]
  have run := facts.sack_run
  by_cases reads : hasSack = true ∧ before.send.una.val ≤ ack.val
  case neg =>
    have unlearned : learned = false := by
      rcases facts.sack_read with ⟨_, no, _⟩ | ⟨yes, _, _, _, _, _, ingested, _⟩
      · exact no
      · refine Bool.eq_false_iff.mpr fun news => reads ⟨yes, ?_⟩
        have inspected := (TcpLayerTopRowSackNative.ingest_sack_blocks_kept iR iM ingested).2 news
        unfold TcpEffect.acceptAckInspectNew at inspected
        simp only [Bool.and_eq_true, decide_eq_true_eq] at inspected
        exact inspected.1.1
    have same : acked = selected := by
      split at run
      · rename_i yes
        rw [ite_eq_right (show ¬ before.send.una ≤ ack from fun lower => reads ⟨yes, lower⟩)] at run
        exact ok_inj run
      · exact ok_inj run
    subst same unlearned
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [facts.row_congestion]
    · exact start.exits
    all_goals rw [facts.row_cold]
    · exact fun _ => start.fast
    · exact fun _ news => nomatch news
    · exact fun slow _ => start.slow slow
    · refine fun slow on some => (start.credit slow on some).imp (fun news => nomatch news.1) ?_
      exact fun ⟨same, other, kept⟩ =>
        ⟨same, (nomatch ·.1), fun lower yes => absurd ⟨yes, lower⟩ reads, other, kept⟩
  case pos =>
    obtain ⟨rfl, lower⟩ := reads
    have max : ack ≤ acked.send.max := by rw [facts.acked_max]; exact upper
    rw [ite_eq_left rfl, ite_eq_left (show before.send.una ≤ ack from lower), ite_eq_left max] at run
    rcases enter_sack_counted run with step | ⟨fast, zero⟩
    · have cong : selected.congestion = acked.congestion :=
        (TcpLayerTopAckStageGate.enter_sack_dup_gate iR iM eR eM step).2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [facts.row_congestion, cong]
      · exact start.exits
      all_goals rw [facts.row_cold]
      · intro fast
        rw [step.kept iR iM eR eM (.inl fast)]
        exact start.fast
      · intro slow news flight
        obtain ⟨synchronized, below⟩ := left.mp flight
        cases step with
        | counted _ _ _ _ refreshed =>
          obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refreshed
          obtain ⟨_, _, shape⟩ := TcpEffect.enterSackDupRow_writes acked ece
          rw [shape, ← start.slow slow]
        | unseen _ _ _ none => rw [news] at none; cases none
        | keep still =>
          rcases still with fast | early | idle | ⟨none, _⟩
          · exact absurd fast slow
          · exact absurd synchronized (Nat.not_lt_of_le early)
          · exact absurd below (Nat.not_lt_of_le idle)
          · rw [news] at none; cases none
      · intro slow still
        cases step with
        | counted _ synchronized below news => exact absurd ⟨news, left.mpr ⟨synchronized, below⟩⟩ still
        | unseen | keep => exact start.slow slow
      · intro slow on
        rw [facts.row_board]
        cases step with
        | counted _ synchronized below news refreshed =>
          intro some
          obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refreshed
          refine .inl ⟨news, left.mpr ⟨synchronized, below⟩, ?_⟩
          unfold TcpEffect.enterSackDupRow at some ⊢
          split at some
          · rename_i few
            obtain ⟨_, _, shape⟩ := TcpEffect.allowLimited_writes
              { acked with incarnation.send_cold.sack_dups :=
                  TcpEffect.enterSackDups acked.send_cold.sack_dups } ece
            rw [ite_eq_left few, shape, ← una]
            exact few
          · exact absurd rfl some
        | unseen => exact fun some => absurd rfl some
        | keep still =>
          intro some
          have old : ¬ (learned = true ∧ FlightLeft before ack) := by
            rintro ⟨news, flight⟩
            obtain ⟨synchronized, below⟩ := left.mp flight
            rcases still with fast | early | idle | ⟨none, _⟩
            · exact slow fast
            · exact Nat.not_lt_of_le early synchronized
            · exact Nat.not_lt_of_le idle below
            · rw [news] at none; cases none
          obtain news | ⟨same, other, kept⟩ := start.credit slow on some
          · exact absurd news old
          · refine .inr ⟨same, old, fun _ _ flight => ?_, other, kept⟩
            obtain ⟨synchronized, below⟩ := left.mp flight
            rcases still with fast | early | idle | ⟨_, sure⟩
            · exact absurd fast slow
            · exact absurd synchronized (Nat.not_lt_of_le early)
            · exact absurd below (Nat.not_lt_of_le idle)
            · rw [← una]; exact sure
    · have fast : row.congestion.recovery = .Fast := by rw [facts.row_congestion]; exact fast
      refine ⟨fun slow => absurd fast slow, fun _ => ?_, fun slow => absurd fast slow,
        fun slow => absurd fast slow, fun slow => absurd fast slow⟩
      rw [facts.row_cold, zero]
      exact Nat.zero_le _

/-- A scoreboard pruned at SND.UNA `una`: it keeps the runs above `una` as they were, and drops the
others with their ends at or below `una` or the dropped marker. -/
structure Pruned (una : Nat) (board : List (Nat × Nat)) (dropped : Nat)
    (board1 : List (Nat × Nat)) (dropped1 : Nat) : Prop where
  marker : dropped ≤ dropped1
  kept : ∀ run ∈ board1, run ∈ board ∧ una < run.1
  gone : ∀ run ∈ board, run ∈ board1 ∨ run.2 ≤ una ∨ run.2 ≤ dropped1

/-- The scoreboard after the ACK stage is the one that holds the ACK's blocks, pruned. -/
theorem pruned
    (facts : AckSackStageFacts iR iM eR eM lwE before threshold row prepared acked selected seg ack
      sack sack_len hasSack ece learned)
    (ordered : RunsInv lwE prepared.sacked (before.send.una.val + 1) before.send.max.val) :
    Pruned (unaAfter before ack).val (boardOf (lwE.view prepared.sacked.rows) prepared.sacked.len)
      prepared.sacked.dropped.val (boardOf (lwE.view row.sacked.rows) row.sacked.len)
      row.sacked.dropped.val := by
  rw [facts.row_board]
  by_cases advances : before.send.una.val < ack.val
  · rw [unaAfter, ite_eq_left advances]
    rcases facts.pruned_board advances with cut | ⟨same, empty⟩
    · obtain ⟨marker, _, kept, gone⟩ := TcpLayerTopRowSackNative.runs_prune_below_board lwE ordered cut
      have within := (TcpLayerSackInv.runs_prune_below_inv_above lwE _ _ ack _ _ ordered cut).1.within
      refine ⟨marker, fun run member => ?_, gone⟩
      have above : ack.val < run.1 := (Nat.le_max_right _ _).trans (within run member).1
      exact ⟨kept run member above, above⟩
    · have none : boardOf (lwE.view prepared.sacked.rows) prepared.sacked.len = [] := by
        simp [boardOf, empty]
      rw [same, none]
      exact ⟨Nat.le_refl _, by simp, by simp⟩
  · rw [unaAfter, ite_eq_right advances, facts.kept_board advances]
    exact ⟨Nat.le_refl _, fun run member => ⟨member, (ordered.within run member).1⟩, fun _ => .inl⟩

end TcpLayerTopAckStageSackCount
