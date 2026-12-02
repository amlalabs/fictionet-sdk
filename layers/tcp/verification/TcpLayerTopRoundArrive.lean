import TcpLayerTopRowRecoveryRound
import TcpLayerTopRowRecovery
import TcpLayerTopRoundIngest
import TcpLayerTopCloseArriveAckSyncSpecStages

/-! # TcpLayerTopRoundArrive: the open recovery rounds across a processed ACK (`SpecRound`)

`specRound_ack`: `SpecRound` of the row after the ACK stage against the log after the receipt
and its reactions, from `SpecRound` before. The four arms of the ACK stage
(`TcpLayerTopOpenGoRowRecords.ack_cases`) are read as `AckArms`:

* an ACK of new data that keeps `recover` and stays in fast recovery (a partial ACK). With SACK
  repair the count is kept, or reset: a reset comes with an ACK past the round's last send, a
  SACK block over it, or the round's time passed, and each ends every open round in the log.
  Without SACK the ACK passes SND.UNA, where every retransmission of an open round starts, so
  those rounds end; the rounds left hold no retransmission.
* an ACK of nothing new that keeps the recovery state: the same with SACK; without SACK the
  count, the partial-ACK mark and the owed first resend are kept.
* a loss entry (after an ACK of new data that ended the episode, or on an ACK of nothing new):
  the receipt leaves no episode, so the new episode has no round yet.

The native facts of the stage are the premise `StageRound`; the log facts of the site are
premises (`AckLog`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRoundSpec
open TcpLayerTopRowRecovery
open TcpLayerTopRowSackMerge (seqOff)
open TcpLayerTopRowSackNative (specValid)

set_option autoImplicit false

namespace TcpLayerTopRoundArrive

/-- A SACK block of the segment, accepted against the row's SND.UNA and SND.MAX, whose span
holds the round's last send, on a row that agreed SACK. -/
def BlockCovers {Bf Rn : Type} (c : conn.Conn Bf Rn)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  c.agreed.sack = .On ∧
    ∃ blk ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (specValid c.send.una.val c.send.max.val),
      c.send.una.val + seqOff c.send.una.val blk.left ≤ c.send_cold.ep_last_seq.val ∧
        c.send_cold.ep_last_seq.val < c.send.una.val + seqOff c.send.una.val blk.right

/-- Recover the reason for a count reset while preparing the ACK stage. -/
theorem prepared_round_reason {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row prepared : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (count : TcpLayerTopCloseArriveAckSyncSpec.AckPreRoundCount iR iM eR eM row prepared sack sack_len)
    (len : sack_len.val ≤ 4) (unaLower : 4294967296 ≤ row.send.una.val)
    (unaLimit : row.send.una.val < seq.LIMIT.val) (unaMax : row.send.una.val ≤ row.send.max.val)
    (span : row.send.max.val - row.send.una.val < 2147483648) :
    prepared.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent ∨
      (prepared.send_cold.ep_seg_sent = 0#u64 ∧
        (BlockCovers row sack sack_len ∨
          (row.congestion.repair = .Sack ∧ row.send_cold.ep_round_until.val < seq.FAR.val ∧
            row.send_cold.ep_round_until.val ≤ row.now.val))) := by
  rcases count with kept | ⟨input, inspect, learned, ingested, una, max, sackOn, now, repair, cold,
    run, preparedCount⟩
  · exact Or.inl kept
  · have reason := (TcpLayerTopRoundIngest.ingest_sack_blocks_reason input ingested sack sack_len
      inspect run len (by rw [una]; exact unaLower) (by rw [una]; exact unaLimit)
      (by rw [una, max]; exact unaMax) (by rw [una, max]; exact span)).2.2.2.2.2
    change input.incarnation.send_cold = row.incarnation.send_cold at cold
    rw [una, max, now, repair, cold] at reason
    rw [preparedCount]
    rcases reason with kept | ⟨zero, _, elapsed | ⟨_, covered⟩⟩
    · exact Or.inl kept
    · exact Or.inr ⟨zero, Or.inr elapsed⟩
    · exact Or.inr ⟨zero, Or.inl ⟨sackOn, covered⟩⟩

open TcpLayerTopCloseArriveAckSyncSpec (AckSackStage DuplicateAckEntry duplicateAckTest)

/-- An advancing ACK within the recovery point can keep the episode open. Its count can
reset during SACK ingestion or when the native recovery ACK closes the round. -/
theorem advancing_ack_round_reason {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (advancing : before.send.una.val < ack.val) (within : ack.val ≤ before.congestion.recover.val)
    (fast : before.congestion.recovery = .Fast) (remainsFast : row.congestion.recovery = .Fast)
    (len : sack_len.val ≤ 4) (unaLower : 4294967296 ≤ before.send.una.val)
    (unaLimit : before.send.una.val < seq.LIMIT.val) (unaMax : before.send.una.val ≤ before.send.max.val)
    (span : before.send.max.val - before.send.una.val < 2147483648) :
    row.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget ∧
    TcpLayerTopAckStageGate.RoundTiming before row ∧
    (row.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
      (row.send_cold.ep_seg_sent = 0#u64 ∧
        (BlockCovers before sack sack_len ∨
          (before.send_cold.ep_round_until.val < seq.FAR.val ∧
            before.send_cold.ep_round_until.val ≤ before.now.val) ∨
          before.send_cold.ep_last_seq.val < ack.val))) ∧
    (before.congestion.repair = .Partial →
      row.send_cold.ep_partial = .Seen ∧ row.incarnation.resend ≠ .Lost) := by
  unfold AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, frame, _, _, advance, _, _, outcome, ackedUna, _, rowCongestion,
    _, _, _, _, _, _, _, rowResend, rowCold, _, _, _, _, preparedCold,
    ⟨_, preparedClock, preparedCount⟩, _, rowRepair⟩ := stage
  obtain ⟨run, ackedRecover, _⟩ := advance advancing
  have selectedAcked : selected = acked := by
    rcases outcome with same | ⟨_, _, _, _, guard, _⟩
    · exact same
    · have positive : 0 < ack.val := by omega
      simp only [advancing, ↓reduceIte] at ackedUna
      rw [ackedUna, ackedRecover] at guard
      omega
  have ackedFast : acked.congestion.recovery = .Fast := by
    rw [rowCongestion, selectedAcked] at remainsFast
    exact remainsFast
  have preparedFast : prepared.congestion.recovery = .Fast := frame.2.2.1.trans fast
  have preparedWithin : ¬ prepared.congestion.recover.val < ack.val := by
    rw [frame.2.1]
    exact Nat.not_lt.mpr within
  obtain ⟨ackedFacts, feedback⟩ :=
    (TcpLayerTopAckStageGate.advance_una_inner_gate iR iM eR eM prepared acked ack _ _ run).2.2
      preparedFast preparedWithin ackedFast
  have oldTiming : TcpLayerTopAckStageGate.RoundTiming before prepared :=
    ⟨by rw [preparedCold], by rw [preparedCold]⟩
  have finalTiming : TcpLayerTopAckStageGate.RoundTiming acked row :=
    ⟨by rw [rowCold, selectedAcked], by rw [rowCold, selectedAcked]⟩
  refine ⟨?_, oldTiming.trans (feedback.timing.trans finalTiming), ?_, ?_⟩
  · rw [rowCold, selectedAcked, ackedFacts.1, preparedCold]
  · rw [rowCold, selectedAcked]
    rcases feedback.count with kept | ⟨zero, covered | expired⟩
    · rw [kept]
      rcases prepared_round_reason preparedCount len unaLower unaLimit unaMax span with
        count | ⟨zero, coverage | ⟨_, expired⟩⟩
      · exact Or.inl count
      · exact Or.inr ⟨zero, Or.inl coverage⟩
      · exact Or.inr ⟨zero, Or.inr (Or.inl expired)⟩
    · exact Or.inr ⟨zero, Or.inr (Or.inr (by rw [oldTiming.last] at covered; exact covered))⟩
    · rw [oldTiming.until_, preparedClock] at expired
      exact Or.inr ⟨zero, Or.inr (Or.inl expired)⟩
  · intro partialRepair
    have mode : acked.congestion.repair = .Partial := by
      rw [rowCongestion, selectedAcked] at rowRepair
      exact rowRepair.trans partialRepair
    rw [rowCold, rowResend, selectedAcked]
    exact ackedFacts.2.2.1 mode

/-- A non-advancing ACK in fast recovery preserves round timing. Only SACK ingestion or
an elapsed round deadline can reset the count. -/
theorem same_ack_round_reason {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (fast : before.congestion.recovery = .Fast) (noAdvance : ¬ before.send.una.val < ack.val)
    (mss : before.congestion.mss.val ≤ 65535)
    (len : sack_len.val ≤ 4) (unaLower : 4294967296 ≤ before.send.una.val)
    (unaLimit : before.send.una.val < seq.LIMIT.val) (unaMax : before.send.una.val ≤ before.send.max.val)
    (span : before.send.max.val - before.send.una.val < 2147483648)
    (noSack : before.congestion.repair = .Partial → before.agreed.sack ≠ .On) :
    row.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget ∧
    TcpLayerTopAckStageGate.RoundTiming before row ∧
    (row.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
      (row.send_cold.ep_seg_sent = 0#u64 ∧
        (BlockCovers before sack sack_len ∨
          (before.congestion.repair = .Sack ∧ before.send_cold.ep_round_until.val < seq.FAR.val ∧
            before.send_cold.ep_round_until.val ≤ before.now.val)))) ∧
    (before.congestion.repair = .Partial →
      row.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∧
      row.send_cold.ep_partial = before.send_cold.ep_partial ∧
      row.incarnation.resend = before.incarnation.resend) := by
  unfold AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, frame, _, _, _, sameStage, _, outcome, _, _, _, _, _, _, duplicateRun,
    _, _, _, rowResend, rowCold, _, _, preparedResend, _, preparedCold,
    ⟨_, preparedNow, preparedCount⟩, _, _⟩ := stage
  have preparedFast : prepared.congestion.recovery = .Fast := frame.2.2.1.trans fast
  have noEntry : ¬ DuplicateAckEntry prepared seg ack := fun entry => entry.2.2.2.1 preparedFast
  have ackedFast : acked.congestion.recovery = .Fast :=
    ((sameStage noAdvance).2 noEntry).2.trans preparedFast
  have selectedAcked : selected = acked := by
    rcases outcome with same | ⟨_, _, _, none, _⟩
    · exact same
    · rw [ackedFast] at none
      cases none
  have duplicateFacts : TcpLayerTopAckStageGate.DupFast prepared acked := by
    by_cases isDuplicate : duplicateAckTest prepared seg ack = true
    · obtain ⟨newSack, run⟩ := (duplicateRun noAdvance).1 isDuplicate
      have preparedMss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.1]; exact mss
      exact (TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM prepared acked _ _ newSack
        preparedMss run).2.2.1 preparedFast
    · rw [(duplicateRun noAdvance).2 isDuplicate]
      exact ⟨rfl, rfl, TcpLayerTopAckStageGate.CB.refl _, Or.inl rfl, Iff.rfl,
        fun lost => Or.inr lost, ⟨rfl, rfl⟩, rfl, fun _ => rfl⟩
  obtain ⟨budget, phase, _, duplicateCount, _, _, timing, _, owed⟩ := duplicateFacts
  have count :
      row.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
        (row.send_cold.ep_seg_sent = 0#u64 ∧
          (BlockCovers before sack sack_len ∨
            (before.congestion.repair = .Sack ∧ before.send_cold.ep_round_until.val < seq.FAR.val ∧
              before.send_cold.ep_round_until.val ≤ before.now.val))) := by
    rw [rowCold, selectedAcked]
    rcases duplicateCount with kept | ⟨zero, repair, finite, elapsed⟩
    · rw [kept]
      exact prepared_round_reason preparedCount len unaLower unaLimit unaMax span
    · exact Or.inr ⟨zero, Or.inr ⟨frame.2.2.2.2.2.2.symm.trans repair,
        by rw [preparedCold] at finite; exact finite,
        by rw [preparedCold, preparedNow] at elapsed; exact elapsed⟩⟩
  refine ⟨by rw [rowCold, selectedAcked, budget, preparedCold], ⟨?_, ?_⟩, count, ?_⟩
  · rw [rowCold, selectedAcked, timing.last, preparedCold]
  · rw [rowCold, selectedAcked, timing.until_, preparedCold]
  · intro partialRepair
    have keptCount : row.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent := by
      rcases count with kept | ⟨_, covered | ⟨mode, _⟩⟩
      · exact kept
      · exact (noSack partialRepair covered.1).elim
      · rw [partialRepair] at mode
        cases mode
    refine ⟨keptCount, by rw [rowCold, selectedAcked, phase, preparedCold], ?_⟩
    rw [rowResend, selectedAcked, owed (frame.2.2.2.2.2.2.trans partialRepair)]
    exact preparedResend

/-- Fast recovery entered after the old recovery point schedules the first repair. -/
theorem ack_stage_entry_first {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (fast : row.congestion.recovery = .Fast)
    (past : before.congestion.recover.val <
      (if before.send.una.val < ack.val then ack else before.send.una).val)
    (keptAdvance : before.send.una.val < ack.val →
      row.congestion.recover = before.congestion.recover → ack.val ≤ before.congestion.recover.val)
    (oldUna : before.congestion.recovery = .Fast → before.send.una.val ≤ before.congestion.recover.val) :
    row.incarnation.resend = .First := by
  unfold AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, frame, _, _, advance, duplicate, _, outcome, _, _,
    rowCongestion, _, _, _, _, _, _, _, rowResend, _⟩ := stage
  rw [rowResend]
  rcases outcome with same | ⟨_, _, _, _, _, _, _, first, _⟩
  · rw [same]
    by_cases advancing : before.send.una.val < ack.val
    · have kept : row.congestion.recover = before.congestion.recover := by
        rw [rowCongestion, same]
        exact (advance advancing).2.1
      have bound := keptAdvance advancing kept
      simp only [advancing, ↓reduceIte] at past
      omega
    · obtain ⟨outcome, kept⟩ := duplicate advancing
      by_cases entered : DuplicateAckEntry prepared seg ack
      · exact (outcome.2.2.2.1 entered.1 entered.2).1
      · have sameRecovery := (kept entered).2.trans frame.2.2.1
        have beforeFast : before.congestion.recovery = .Fast := by
          rw [rowCongestion, same] at fast
          exact sameRecovery.symm.trans fast
        have bound := oldUna beforeFast
        simp only [advancing, ↓reduceIte] at past
        omega
  · exact first

/-- Unchanged round fields preserve the bound when the log adds entries without sends,
including a transition between states that both have a four-tuple. -/
theorem specRound_append_kept {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {es : List (Entry Msg)}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : after.send_cold = row.send_cold)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ es)
    (establishedBefore : established next.agreed next.proto = true →
      established inc.agreed inc.proto = true)
    (episodeBefore : (lossEpisode next.agreed (entries next.log)).1.isSome = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (noSends : ∀ e ∈ es, ∀ tx m, e ≠ .sent tx m) :
    SpecRound after next := by
  intro four establishedNow episode fast
  obtain ⟨sack, partialRounds⟩ := prior (fourBefore four) (establishedBefore establishedNow)
    (episodeBefore episode) (recovery ▸ fast)
  rw [repair, una, cold, resend, agreement, history]
  refine ⟨fun h => (sack h).append_quiet noSends (Nat.le_refl _) (Nat.le_refl _) id, ?_⟩
  intro h
  obtain ⟨notLost, firstOwed, rounds⟩ := partialRounds h
  exact ⟨notLost, firstOwed, rounds.append_quiet noSends (Nat.le_refl _) id id (Nat.le_refl _)⟩

/-- Quiet entries preserve the active episode and the row's open recovery rounds. -/
theorem specRound_append_quiet {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {es : List (Entry Msg)}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : after.send_cold = row.send_cold)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ (fun e member => (quiet e member).not_sent)
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rwa [agreement, history, established_append_quiet inc.agreed (entries inc.log) es quiet] at newEstablished
  · intro episode
    rwa [agreement, history, append_quiet_of_snoc (lossEpisode inc.agreed)
      (lossEpisode_snoc_quiet inc.agreed) (entries inc.log) es quiet] at episode

/-- Refusing a first hand-off adds no send and keeps the episode's open rounds. -/
theorem specRound_lowerDeferred {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {t : Nat} {y : UInt32} {syn : Bool}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : after.send_cold = row.send_cold)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ [.lowerDeferred t y syn]) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ ?_
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rw [agreement, history] at newEstablished
    change established inc.agreed (proj (entries inc.log)) = true
    unfold proj at newEstablished ⊢
    rw [List.filterMap_append] at newEstablished
    simpa only [List.filterMap_cons, Entry.event?, List.filterMap_nil, List.append_nil] using newEstablished
  · intro episode
    rwa [agreement, history, lossEpisode_snoc_lowerDeferred] at episode
  · intro e member tx more
    obtain rfl := List.mem_singleton.mp member
    intro impossible
    cases impossible

/-- **The native round facts of the ACK stage**, from the row `c` before it to the row `c2`
after it.

* Staying in fast recovery with `recover` kept: the budget is kept. With SACK repair the round's
  time and last send are kept, and the count is kept or reset with its reason. Without SACK
  (no `Lost` resend owed before): an ACK of new data marks the partial ACK and owes no `Lost`
  resend; an ACK of nothing new keeps the count, the mark, and whether the first resend is
  owed.
* Fast recovery beginning past the old recovery point owes the first resend. -/
structure StageRound {Bf Rn : Type} (c c2 : conn.Conn Bf Rn)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop where
  keep : c.congestion.recovery = .Fast → c2.congestion.recovery = .Fast →
    c2.congestion.recover = c.congestion.recover →
    c2.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
    (c.congestion.repair = .Sack →
      c2.send_cold.ep_round_until = c.send_cold.ep_round_until ∧
      c2.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
      (c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
        (c2.send_cold.ep_seg_sent = 0#u64 ∧
          (BlockCovers c sack sack_len ∨
            (c.send_cold.ep_round_until.val < seq.FAR.val ∧
              c.send_cold.ep_round_until.val ≤ c.now.val) ∨
            c.send_cold.ep_last_seq.val < c2.send.una.val)))) ∧
    (c.congestion.repair = .Partial → c.incarnation.resend ≠ .Lost →
      (c.send.una.val < c2.send.una.val →
        c2.send_cold.ep_partial = .Seen ∧ c2.incarnation.resend ≠ .Lost) ∧
      (c2.send.una = c.send.una →
        c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∧
        c2.send_cold.ep_partial = c.send_cold.ep_partial ∧
        (c2.incarnation.resend = .First ↔ c.incarnation.resend = .First) ∧
        c2.incarnation.resend ≠ .Lost))
  entry : c2.congestion.recovery = .Fast →
    c.congestion.recover.val < c2.send.una.val → c2.incarnation.resend = .First

/-- **The four arms of the ACK stage** (`ack_cases`), as far as the rounds read them. -/
def AckArms {Bf Rn : Type} (c c2 : conn.Conn Bf Rn) (inc inc' : Inc Msg) (x : Rx) (m : RecvMore) :
    Prop :=
  (c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
    c2.congestion.recover = c.congestion.recover ∧
    ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
      (established inc.agreed inc.proto = true ∧
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true))) ∨
  (c2.send.una = c.send.una ∧ c2.congestion.recover = c.congestion.recover ∧
    c2.congestion.recovery = c.congestion.recovery ∧
    ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∨
  ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
    c.congestion.recover.val < c2.send.una.val)

/-- **The log facts of the site**: the receipt is a processed ACK at the row's clock, the send
state of the log is the row's before and after it, and the segment's SACK blocks are the
native ones. -/
structure AckLog {Bf Rn : Type} (c c2 : conn.Conn Bf Rn) (inc : Inc Msg) (x : Rx)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop where
  act : x.d.action = .process
  ack : x.seg.header.flags.ack = true
  time : x.t = c.now.val
  iss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true
  una : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat c.send.una.val
  nxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat c.send.max.val
  una' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
    UInt32.ofNat c2.send.una.val
  una_le : c.send.una.val ≤ c2.send.una.val
  una_max : c2.send.una.val ≤ c.send.max.val
  span : c.send.max.val - c.send.una.val < 2147483648
  sackOn : c.agreed.sack = .On → sackAgreed (proj (entries inc.log)) = true
  ackLe : le32 x.seg.header.ack (UInt32.ofNat c.send.max.val) = true
  blocks : c.agreed.sack = .On →
    (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten

section Log

variable {a : Agreed} {tr es : List (Entry Msg)}

/-- An open round counts its own send. -/
theorem specCount_pos {i : Nat} {s : Tx} (ho : OpenRound a tr i s) : 1 ≤ specCount a tr i := by
  obtain ⟨⟨m, hget⟩, hs, hl, -, -, -⟩ := ho
  have hi : i < tr.length := (List.getElem?_eq_some_iff.mp hget).1
  have hmem : i ∈ (List.range tr.length).filter (roundSendAt a tr i) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hi, ?_⟩
    unfold roundSendAt
    rw [hget]
    simp [hs, hl]
  exact List.length_pos_of_mem hmem

/-- The start of an open round is a send the native round counts. -/
theorem episodeDataSend_of_open {i : Nat} {s : Tx} (ho : OpenRound a tr i s) :
    episodeDataSend a tr i = true := by
  obtain ⟨⟨m, hget⟩, hs, hl, hep, hst, -⟩ := ho
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (lossEpisodeStart_isSome a tr hep)
  have := lossEpisode_isSome_of_start a (tr.take i) (hst.trans hq)
  unfold episodeDataSend
  rw [hget]
  simp [hs, hl, this]

/-- A processed ACK that covers the round's last send ends every open round. -/
theorem closed_of_last_covered {x : Rx} {m : RecvMore} {last : Nat}
    (hlast : RoundLast a tr last)
    (hcov : recoveryAckCovers a tr x (UInt32.ofNat last) = true)
    {i : Nat} {s : Tx} (ho : OpenRound a tr i s) :
    ¬ SpecOpen a (tr ++ Entry.received x m :: es) tcpEndpointConfig.rto i := by
  obtain ⟨L, z, n, hL, hgetL, hdata, hafter, hseq⟩ := hlast
  have hiL : i ≤ L := by
    by_contra hn
    have := hafter i (Nat.lt_of_not_le hn) ho.lt
    rw [episodeDataSend_of_open ho] at this
    cases this
  unfold episodeDataSend at hdata
  rw [hgetL] at hdata
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata
  refine not_open_of_received ho.lt (Or.inl ?_)
  exact recoveryRoundAck_of_send hiL hgetL hdata.1.1 hdata.1.2 (by rw [hseq]; exact hcov)

/-- A receipt that leaves no episode: the log after it and its reactions has no open round of
the active episode. -/
theorem no_round_after_none {x : Rx} {m : RecvMore}
    (hes : ∀ e ∈ es, ∀ z n, e ≠ .sent z n)
    (hnone : (lossEpisode a (tr ++ [Entry.received x m])).1 = none) {i : Nat} {s : Tx} :
    ¬ OpenRound a (tr ++ Entry.received x m :: es) i s := by
  intro ho
  have hes' : ∀ e ∈ Entry.received x m :: es, ∀ z n, e ≠ .sent z n := by
    intro e he z n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact hes e he z n
  obtain ⟨⟨m', hget⟩, -, -, hep, hst, -⟩ := ho
  have hit : i < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes' _ (List.mem_of_getElem? hget) s m' rfl
  rw [List.take_append_of_le_length (Nat.le_of_lt hit)] at hst
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (lossEpisodeStart_isSome a _ hep)
  have hsplit : tr ++ Entry.received x m :: es = (tr ++ [Entry.received x m]) ++ es := by simp
  rw [hsplit] at hq' hst
  rcases lossEpisodeStart_append_cases a (tr ++ [Entry.received x m]) es with h1 | h1 | ⟨q, h1, hq⟩
  · rw [h1, lossEpisodeStart_none a _ hnone] at hq'; cases hq'
  · rw [h1] at hq'; cases hq'
  · rw [h1] at hst
    have := lossEpisodeStart_lt a (tr.take i) q hst
    rw [List.length_take] at this
    rw [List.length_append, List.length_singleton] at hq
    omega

end Log

/-- **`SpecRound` across the ACK stage and its reactions.** -/
theorem specRound_ack {Bf Rn : Type} {c c2 : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (old : SpecRound c inc)
    (hagreed : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hes : ∀ e ∈ es, ∀ z n, e ≠ .sent z n)
    (four : HasFourTuple c.state)
    (arms : AckArms c c2 inc inc' x m)
    (stage : StageRound c c2 sack sack_len)
    (log : AckLog c c2 inc x sack sack_len)
    (repair2 : c2.congestion.repair = c.congestion.repair)
    (hestOld : c.congestion.recovery = .Fast → established inc.agreed inc.proto = true)
    (hfastOld : established inc.agreed inc.proto = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true → c.congestion.recovery = .Fast)
    (hroundLast : established inc.agreed inc.proto = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      c.send_cold.ep_seg_sent.val > 0 →
      c.send_cold.ep_last_seq.val < c.send.max.val ∧
        RoundLast inc.agreed (entries inc.log) c.send_cold.ep_last_seq.val) :
    SpecRound c2 inc' := by
  intro _ est' _ fast2
  rw [hagreed, hlog]
  have hes' : ∀ e ∈ Entry.received x m :: es, ∀ z n, e ≠ .sent z n := by
    intro e he z n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact hes e he z n
  -- the two arms that open a new episode: no round yet
  have entryArm : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none →
      c.congestion.recover.val < c2.send.una.val →
      (c2.congestion.repair = .Sack →
        SackRounds inc.agreed (entries inc.log ++ .received x m :: es)
          c2.send_cold.ep_seg_sent.val c2.send_cold.ep_round_until.val c2.send.una.val
          c2.send_cold.ep_last_seq.val) ∧
      (c2.congestion.repair = .Partial →
        c2.incarnation.resend ≠ .Lost ∧
        (c2.send_cold.ep_partial = .NotYet → c2.send_cold.ep_seg_sent.val = 0 →
          c2.incarnation.resend = .First) ∧
        PartialRounds inc.agreed (entries inc.log ++ .received x m :: es)
          c2.send_cold.ep_seg_sent.val c2.send_cold.ep_seg_budget.val c2.send.una.val
          (c2.incarnation.resend = .First) (c2.send_cold.ep_partial = .NotYet)) := by
    intro hnone recLt
    have first := stage.entry fast2 recLt
    have notLost : c2.incarnation.resend ≠ .Lost := by
      intro lost
      rw [first] at lost
      cases lost
    exact ⟨fun _ i s ho => absurd ho (no_round_after_none hes hnone),
      fun _ => ⟨notLost, fun _ _ => first,
        fun i s ho => absurd ho (no_round_after_none hes hnone)⟩⟩
  -- the two arms that stay in the episode
  have keepArm : c.congestion.recovery = .Fast →
      established inc.agreed inc.proto = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      c2.congestion.recover = c.congestion.recover →
      (c.send.una.val < c2.send.una.val ∨ c2.send.una = c.send.una) →
      (c2.congestion.repair = .Sack →
        SackRounds inc.agreed (entries inc.log ++ .received x m :: es)
          c2.send_cold.ep_seg_sent.val c2.send_cold.ep_round_until.val c2.send.una.val
          c2.send_cold.ep_last_seq.val) ∧
      (c2.congestion.repair = .Partial →
        c2.incarnation.resend ≠ .Lost ∧
        (c2.send_cold.ep_partial = .NotYet → c2.send_cold.ep_seg_sent.val = 0 →
          c2.incarnation.resend = .First) ∧
        PartialRounds inc.agreed (entries inc.log ++ .received x m :: es)
          c2.send_cold.ep_seg_sent.val c2.send_cold.ep_seg_budget.val c2.send.una.val
          (c2.incarnation.resend = .First) (c2.send_cold.ep_partial = .NotYet)) := by
    intro cFast est epsome recover move
    obtain ⟨oS, oP⟩ := old four est epsome cFast
    obtain ⟨bud, kS, kP⟩ := stage.keep cFast fast2 recover
    have budv : c2.send_cold.ep_seg_budget.val = c.send_cold.ep_seg_budget.val := by rw [bud]
    refine ⟨fun sack2 => ?_, fun part2 => ?_⟩
    · have rep : c.congestion.repair = .Sack := by rw [← repair2]; exact sack2
      have rounds := oS rep
      obtain ⟨until2, last2, nCase⟩ := kS rep
      rw [until2, last2]
      -- every open round ends when the round's last send is covered
      have byCover : recoveryAckCovers inc.agreed (entries inc.log) x
            (UInt32.ofNat c.send_cold.ep_last_seq.val) = true →
          SackRounds inc.agreed (entries inc.log ++ .received x m :: es)
            c2.send_cold.ep_seg_sent.val c.send_cold.ep_round_until.val c2.send.una.val
            c.send_cold.ep_last_seq.val := by
        intro hcov
        refine SackRounds.of_closed hes' fun i s ho => ?_
        have hn : c.send_cold.ep_seg_sent.val > 0 := by
          have := (rounds i s ho).1
          have := specCount_pos ho
          omega
        exact closed_of_last_covered (hroundLast est epsome hn).2 hcov ho
      have lastLt : ∀ i s, OpenRound inc.agreed (entries inc.log) i s →
          c.send.una.val ≤ c.send_cold.ep_last_seq.val ∧
            c.send_cold.ep_last_seq.val < c.send.max.val := by
        intro i s ho
        have hn : c.send_cold.ep_seg_sent.val > 0 := by
          have := (rounds i s ho).1
          have := specCount_pos ho
          omega
        exact ⟨(rounds i s ho).2.2.2, (hroundLast est epsome hn).1⟩
      have byAck : c.send_cold.ep_last_seq.val < c2.send.una.val →
          SackRounds inc.agreed (entries inc.log ++ .received x m :: es)
            c2.send_cold.ep_seg_sent.val c.send_cold.ep_round_until.val c2.send.una.val
            c.send_cold.ep_last_seq.val := by
        intro past
        refine SackRounds.of_closed hes' fun i s ho => ?_
        obtain ⟨l1, l2⟩ := lastLt i s ho
        have hn : c.send_cold.ep_seg_sent.val > 0 := by
          have := (rounds i s ho).1
          have := specCount_pos ho
          omega
        exact closed_of_last_covered (hroundLast est epsome hn).2
          (TcpLayerTopRoundIngest.recoveryAckCovers_of_ack log.act log.ack log.iss log.una log.nxt
            log.una' l1 l2 past log.una_max log.span) ho
      by_cases past : c.send_cold.ep_last_seq.val < c2.send.una.val
      · exact byAck past
      · rcases nCase with keep | ⟨-, reason⟩
        · refine rounds.append_quiet hes' (Nat.le_of_eq (by rw [keep])) (Nat.le_refl _) fun _ => ?_
          omega
        · rcases reason with ⟨sackOn, blk, hmem, b1, b2⟩ | timed | past'
          · -- a SACK block over the round's last send
            refine SackRounds.of_closed hes' fun i s ho => ?_
            obtain ⟨l1, l2⟩ := lastLt i s ho
            have hn : c.send_cold.ep_seg_sent.val > 0 := by
              have := (rounds i s ho).1
              have := specCount_pos ho
              omega
            rw [log.blocks sackOn] at hmem
            exact closed_of_last_covered (hroundLast est epsome hn).2
              (TcpLayerTopRoundIngest.recoveryAckCovers_of_block log.act log.ack log.iss log.una
                log.nxt (log.sackOn sackOn) log.ackLe l1 l2 log.span hmem b1 b2) ho
          · -- the round's time has passed
            refine SackRounds.of_closed hes' fun i s ho => ?_
            obtain ⟨-, sk, t, -⟩ := rounds i s ho
            obtain ⟨⟨m', hget⟩, -⟩ := ho
            have hi : i < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            refine not_open_of_received hi (Or.inr ?_)
            unfold roundElapsed
            rw [hget]
            simp only [sk, Bool.true_and, decide_eq_true_eq]
            have h1 : (c.send_cold.ep_round_until.val : Rat) ≤ (x.t : Rat) := by
              rw [log.time]; exact_mod_cast timed.2
            exact le_trans (t timed.1) h1
          · exact absurd past' past
    · have rep : c.congestion.repair = .Partial := by rw [← repair2]; exact part2
      obtain ⟨nolost, ny0, rounds⟩ := oP rep
      obtain ⟨advK, sameK⟩ := kP rep nolost
      rw [budv]
      rcases move with adv | same
      · obtain ⟨seen, nl2⟩ := advK adv
        have notNY : ¬ c2.send_cold.ep_partial = .NotYet := by rw [seen]; intro h; cases h
        refine ⟨nl2, fun ny => absurd ny notNY,
          rounds.of_retx_closed hes' (fun i s ho hretx => ?_) (Nat.le_refl _) notNY⟩
        -- a retransmission of the round starts at SND.UNA, which the ACK passes
        have hex : ∃ k z m', i ≤ k ∧ (entries inc.log)[k]? = some (.sent z m') ∧
            streamSend inc.agreed (proj ((entries inc.log).take k)) z.seg = true ∧
            0 < z.seg.segLen ∧
            outstanding (sndState inc.agreed (proj ((entries inc.log).take k)))
              z.seg.header.seq = true := by
          by_contra hno
          apply hretx
          intro k z m' hik hget hs hl
          cases hout : outstanding (sndState inc.agreed (proj ((entries inc.log).take k)))
              z.seg.header.seq with
          | false => rfl
          | true => exact absurd ⟨k, z, m', hik, hget, hs, hl, hout⟩ hno
        obtain ⟨k, z, m', hik, hget, hs, hl, hout⟩ := hex
        have hseq := (rounds i s ho).2.1 k z m' hik hget hs hl hout
        have hlt : c.send.una.val < c.send.max.val := Nat.lt_of_lt_of_le adv log.una_max
        refine not_open_of_received ho.lt (Or.inl ?_)
        exact recoveryRoundAck_of_send hik hget hs hl (by
          rw [hseq]
          exact TcpLayerTopRoundIngest.recoveryAckCovers_of_ack log.act log.ack log.iss log.una
            log.nxt log.una' (Nat.le_refl _) hlt adv log.una_max log.span)
      · obtain ⟨nEq, pEq, firstIff, nl2⟩ := sameK same
        have unav : c2.send.una.val = c.send.una.val := by rw [same]
        rw [unav]
        refine ⟨nl2, fun ny z0 => firstIff.mpr (ny0 (by rw [← pEq]; exact ny) (by rw [← nEq]; exact z0)),
          rounds.append_quiet hes' (Nat.le_refl _) firstIff.mp (fun ny => by rw [← pEq]; exact ny)
            (Nat.le_of_eq (by rw [nEq]))⟩
  rcases arms with ⟨adv, -, recover, alt⟩ | ⟨same, recover, recovery, alt⟩ | ⟨hnone, recLt⟩
  · rcases alt with nf | ⟨est, epsome⟩
    · exact absurd fast2 (nf est')
    · exact keepArm (hfastOld est epsome) est epsome recover (Or.inl adv)
  · have cFast : c.congestion.recovery = .Fast := by rw [← recovery]; exact fast2
    rcases alt with nf | epsome
    · exact absurd fast2 (nf est')
    · exact keepArm cFast (hestOld cFast) epsome recover (Or.inr same)
  · exact entryArm hnone recLt

end TcpLayerTopRoundArrive
