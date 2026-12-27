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
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.DuplicateGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The fast-recovery gate's row clauses across the ACK stage (`TcpLayerTopAckStageFastGate`)

`AckSackStage.gate`: the row clauses of `TcpLayerTopRowRecovery.FastGate` (without the
four-tuple guard, the SACK-agreement clause and the log clause) hold after the ACK stage of
`arrive_ack_with` when they held before it. A new fast recovery (third duplicate ACK, RFC 5681
section 3.2; SACK loss entry, RFC 6675 section 5) starts a fresh round (`Entered`); a duplicate
ACK in fast recovery keeps it (`DupFast`); a partial ACK of new data keeps it and records the
partial ACK without SACK (`FastAcked`, RFC 6582 section 3.2 step 3). A partial-ACK flag set after
the stage comes from the old row's flag on an ACK of nothing new, or from this ACK of new data at
or below `recover`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopAckStageGate

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopAckStageFastGate

variable {B E : Type}

structure FastRow (row : conn.Conn B E) (nextLimit : U64) : Prop where
  next_eq : row.send.next = nextLimit
  credit_zero : row.send_cold.limited_credit = 0#u8
  budget_positive : 0 < row.send_cold.ep_seg_budget.val
  lost_budget : row.incarnation.resend = .Lost →
    row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val
  first_budget : row.incarnation.resend = .First →
    row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
      (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen)

/-- The ACK gate preserves the recovery point bound, Limited Transmit credit,
and the retransmit budget facts for a row in fast recovery. -/
structure GateRow (row : conn.Conn B E) : Prop where
  recover_end : row.send.next ≠ row.send.max → row.congestion.recover.val + 1 = row.send.max.val
  limited : LimitedMask row
  fast : row.congestion.recovery = .Fast → FastRow row row.send.max

section Stage
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem sack_branch {acked selected : conn.Conn B E} {hasSack : Bool} {una ack m : U64}
    {e a ns : Bool}
    (h : (if hasSack = true then
      if una ≤ ack then
        if ack ≤ m then arrive.Conn.enter_sack_recovery iR iM eR eM acked e a ns else ok acked
      else ok acked
     else ok acked) = ok selected) :
    selected = acked ∨ arrive.Conn.enter_sack_recovery iR iM eR eM acked e a ns = ok selected := by
  split at h
  · split at h
    · split at h
      · exact Or.inr h
      · exact Or.inl (TcpLayerArrive.ok_inj h).symm
    · exact Or.inl (TcpLayerArrive.ok_inj h).symm
  · exact Or.inl (TcpLayerArrive.ok_inj h).symm

/-- A row with no fast recovery that enters it: the fresh round, with SND.NXT at SND.MAX. -/
theorem entered_fast {row : conn.Conn B E} {m : U64} (ent : Entered row) (next : row.send.next = m) :
    FastRow row m := by
  refine {
    next_eq := next, credit_zero := ent.credit_zero, budget_positive := ent.budget_positive,
    lost_budget := fun lost => (by rw [ent.first_owed] at lost; cases lost),
    first_budget := fun _ => Or.inl ?_ }
  rw [ent.sent_zero]; exact ent.budget_positive

/-- The fast clauses of a row read through the fields the ACK stage copies from `selected`. -/
theorem fast_of_selected {row selected : conn.Conn B E} {m : U64}
    (rRes : row.incarnation.resend = selected.incarnation.resend ∨
      TcpLayerTopCloseArriveAckSyncSpec.ResentIntoClosed selected row)
    (rCold : row.send_cold = selected.send_cold) (rNext : row.send.next = selected.send.next)
    (rowCong : row.congestion = selected.congestion) (rowMax : row.send.max = m)
    (h : FastRow selected m) : FastRow row row.send.max := by
  have atMax : row.send.next = row.send.max := by rw [rNext, rowMax]; exact h.next_eq
  have rRes := rRes.resolve_right fun resent => resent.next_ne_max atMax
  exact {
    next_eq := atMax,
    credit_zero := by rw [rCold]; exact h.credit_zero,
    budget_positive := by rw [rCold]; exact h.budget_positive,
    lost_budget := by rw [rRes, rCold]; exact h.lost_budget,
    first_budget := by rw [rRes, rCold, rowCong]; exact h.first_budget }

/-- **The gate's row clauses across the ACK stage.** -/
theorem AckSackStage.gate {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E} {threshold : U64}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : TcpLayerTopCloseArriveAckSyncSpec.AckSackStage iR iM eR eM lwE before threshold row seg ack
      sack sack_len)
    (old : GateRow before)
    (unaPos : 0 < before.send.una.val)
    (unaMax : before.send.una.val ≤ before.send.max.val)
    (ackMax : ack.val ≤ before.send.max.val)
    (mss : before.congestion.mss.val ≤ 65535)
    (rowMax : row.send.max = before.send.max)
    (advFast : before.send.una.val < ack.val → row.congestion.recovery = .Fast →
      row.congestion.recover = before.congestion.recover →
      before.congestion.recovery = .Fast ∧ ack.val ≤ before.congestion.recover.val)
    (recoverMax : before.congestion.recovery = .Fast →
      before.congestion.recover.val + 1 ≤ before.send.max.val) :
    GateRow row ∧
    (row.congestion.recovery = .Fast → row.send_cold.ep_partial = .Seen →
      before.congestion.recovery = .Fast ∧
      ((before.send_cold.ep_partial = .Seen ∧ ¬ before.send.una.val < ack.val) ∨
        (before.send.una.val < ack.val ∧ ack.val ≤ before.congestion.recover.val))) ∧
    (before.send.una.val < ack.val → before.agreed.sack = .Off → row.send_cold.limited_credit = 0#u8) ∧
    (before.send.una.val < ack.val → ack.val = before.send.iss.val + 1 →
      row.congestion.recovery ≠ .Fast → iwBit row = conn.COLD_IW.val) := by
  have advR := fun adv => TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery
    iR iM eR eM stage adv
  have nadvR := fun nadv => TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
    iR iM eR eM stage nadv unaPos
  unfold TcpLayerTopCloseArriveAckSyncSpec.AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, learned, facts⟩ := stage
  have frame := facts.ece_frame
  have pUna := facts.prepared_una
  have pMax := facts.prepared_max
  have advSpec := facts.advancing
  have nadvSpec := facts.nonadvancing
  have sackRun := facts.sack_run
  have outcome := facts.sack_outcome
  have aUna := facts.acked_una
  have aMax := facts.acked_max
  have rowCong := facts.row_congestion
  have dupIff := facts.same_duplicate_entry
  have dupRun := facts.duplicate_run
  have rRes := facts.row_resend
  have rCold := facts.row_cold
  have rNext := facts.row_next
  have rBit := facts.row_limited_bit
  have pRes := facts.prepared_resend
  have pNext := facts.prepared_next
  have pCold := facts.prepared_cold
  have pSent := facts.prepared_count
  have pLim := facts.prepared_limited
  have rRepair := facts.row_repair
  have pIss := facts.prepared_iss
  have rIw := facts.row_initial_bit
  have pBudget : prepared.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget := by rw [pCold]
  have pCredit : prepared.send_cold.limited_credit = before.send_cold.limited_credit := by
    rw [pCold]
  have pPartial : prepared.send_cold.ep_partial = before.send_cold.ep_partial := by rw [pCold]
  have pRec : prepared.congestion.recovery = before.congestion.recovery := frame.recovery_kept
  have pRecover : prepared.congestion.recover = before.congestion.recover := frame.recover_kept
  have pRepair : prepared.congestion.repair = before.congestion.repair := frame.repair_kept
  have pMss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact mss
  have pL : LimitedMask prepared := pLim old.limited
  have rowRec : row.congestion.recovery = selected.congestion.recovery := by rw [rowCong]
  have rowRecover : row.congestion.recover = selected.congestion.recover := by rw [rowCong]
  have rowRepair : row.congestion.repair = selected.congestion.repair := by rw [rowCong]
  have rowL : LimitedMask selected → LimitedMask row := fun h => h.of_eq (by rw [rCold]) rBit
  -- SND.NXT before the stage is SND.MAX unless `recover` is SND.MAX - 1.
  have nextOrRecover : before.send.next = before.send.max ∨
      before.congestion.recover.val + 1 = before.send.max.val := by
    by_cases e : before.send.next = before.send.max
    · exact Or.inl e
    · exact Or.inr (old.recover_end e)
  -- the sent count after the stage never exceeds the old one
  by_cases adv : before.send.una.val < ack.val
  · -- an ACK of new data
    obtain ⟨advanced, run, stepped⟩ := (advSpec adv).1
    have aRecover : acked.congestion.recover = before.congestion.recover := (advSpec adv).2.1
    obtain ⟨aNext, cbA, faA, aZero, aIw⟩ : acked.send.next = (if prepared.send.next < ack then ack else prepared.send.next) ∧
        TcpLayerTopAckStageGate.CB prepared acked ∧
        (prepared.congestion.recovery = .Fast →
          prepared.congestion.recover.val + 1 ≤ prepared.send.max.val →
          ¬ prepared.congestion.recover.val < ack.val → acked.congestion.recovery = .Fast →
          TcpLayerTopAckStageGate.FastAcked prepared acked ∧
            TcpLayerTopAckStageGate.RoundFeedback prepared acked ack) ∧
        (LimitedMask prepared → acked.send_cold.limited_credit = 0#u8) ∧
        (prepared.send.una.val < ack.val → ack.val = prepared.send.iss.val + 1 →
          TcpLayerTopAckStageGate.iwBit acked = conn.COLD_IW.val) := by
      have facts := TcpLayerTopAckStageGate.advance_una_inner_gate iR iM eR eM prepared advanced ack
        _ _ run
      rw [stepped]
      refine ⟨facts.1, facts.2.1, fun fast recoverMax within stays => ?_, facts.2.2.2⟩
      obtain ⟨fastAcked, feedback⟩ := facts.2.2.1 fast recoverMax within stays
      exact ⟨fastAcked, ⟨feedback.timing.last, feedback.timing.until_⟩, feedback.count⟩
    have aL : LimitedMask acked := cbA.limited pL
    have aNextMax : before.send.next = before.send.max → acked.send.next = before.send.max := by
      intro e
      rw [aNext, pNext, e]
      have : ¬ before.send.max < ack := fun lt => absurd ackMax (Nat.not_le.mpr lt)
      simp only [this, ↓reduceIte]
    have ackedUna : acked.send.una = ack := by simpa only [adv, ↓reduceIte] using aUna
    have selFacts : TcpLayerTopCloseArriveAckSyncSpec.SackStageKept acked selected ∨
        (acked.congestion.recovery = .None ∧ acked.congestion.recover.val ≤ acked.send.una.val - 1 ∧
          acked.send.una.val < acked.send.max.val ∧ selected.send = acked.send ∧
          Entered selected ∧ LimitedMask selected) := by
      rcases outcome with same | entryFacts
      · exact Or.inl same
      · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
        have none : acked.congestion.recovery = .None := (congrArg (·.recovery) preKept.congestion).symm.trans rec.idle
        have guard : acked.congestion.recover.val ≤ acked.send.una.val - 1 := by
          have g := rec.guard; rw [preKept.congestion, preKept.send] at g; exact g
        have flight : acked.send.una.val < acked.send.max.val := by
          have fl := rec.flight; rw [preKept.send] at fl; exact fl
        have fast := rec.fast
        have sendEq : selected.send = acked.send := rec.send.trans preKept.send
        rcases sack_branch iR iM eR eM sackRun with same | erun
        · rw [same, none] at fast; cases fast
        · obtain ⟨-, eL, eEnt⟩ := TcpLayerTopAckStageGate.enter_sack_gate iR iM eR eM _ _ _ _ learned erun
          exact Or.inr ⟨none, guard, flight, sendEq, eEnt (by rw [none]; intro e; cases e) fast aL,
            eL aL⟩
    have selNext : selected.send.next = acked.send.next := by
      rcases selFacts with same | ⟨_, _, _, sendEq, _⟩
      · rw [same.send]
      · rw [sendEq]
    have selL : LimitedMask selected := by
      rcases selFacts with same | ⟨_, _, _, _, _, l⟩
      · exact same.limited aL
      · exact l
    have selCredit : before.agreed.sack = .Off → selected.send_cold.limited_credit = 0#u8 := by
      intro sackOff
      have run := sackRun
      simp only [sackOff, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
      rw [← TcpLayerArrive.ok_inj run]
      exact aZero pL
    refine ⟨{ recover_end := fun ne => ?_, limited := rowL selL, fast := fun rf => ?_ }, fun rf seen => ?_,
      fun _ sackOff => by rw [rCold]; exact selCredit sackOff, fun _ initial notFast => ?_⟩
    · rcases advR adv with keep | ⟨_, _, _, bound⟩
      · rw [keep, rowMax]
        rcases nextOrRecover with e | r
        · exfalso; apply ne
          rw [rNext, selNext, aNextMax e, rowMax]
        · exact r
      · rw [rowMax]; exact bound
    · rcases selFacts with same | ⟨none, guard, flight, sendEq, ent, _⟩
      · have aFast : acked.congestion.recovery = .Fast := (congrArg (·.recovery) same.congestion).symm.trans (rowRec.symm.trans rf)
        obtain ⟨bFast, notOver⟩ := advFast adv rf (rowRecover.trans (same.congestion ▸ aRecover))
        have fa := faA (pRec.trans bFast) (by rw [pRecover, pMax]; exact recoverMax bFast)
          (by rw [pRecover]; exact Nat.not_lt.mpr notOver) aFast
        obtain ⟨fa1, fa2, fa3, fa4⟩ := fa.1
        have beforeFast := old.fast bFast
        refine fast_of_selected rRes rCold rNext rowCong rowMax {
          next_eq := by rw [same.send]; exact aNextMax beforeFast.next_eq,
          credit_zero := (same.fast_credit aFast).trans (aZero pL),
          budget_positive := ?_, lost_budget := ?_, first_budget := ?_ }
        · rw [same.send_cold]; exact fa1.trans pBudget ▸ beforeFast.budget_positive
        · intro l
          rw [same.resend] at l
          rw [same.send_cold]
          cases hr : acked.congestion.repair
          · exact absurd l (fa3 hr).2
          · exact (fa4 hr).2.2 l
        · intro f
          rw [same.resend] at f
          rw [same.send_cold, same.congestion]
          cases hr : acked.congestion.repair
          · exact Or.inr ⟨rfl, (fa3 hr).1⟩
          · have bf : before.incarnation.resend = .First := by
              rw [← pRes]; exact (fa4 hr).2.1.mp f
            have bSack : before.congestion.repair = .Sack := by
              rw [← rRepair, rowRepair, same.congestion]; exact hr
            rcases beforeFast.first_budget bf with lt | ⟨bp, _⟩
            · left
              rw [fa1, pBudget]
              rcases fa2 with e | e
              · rw [e]
                rcases pSent.1 with e' | e'
                · rw [e']; exact lt
                · rw [e']; exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
              · rw [e]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
            · rw [bSack] at bp; cases bp
      · have bnext : before.send.next = before.send.max := by
          rcases nextOrRecover with e | r
          · exact e
          · exfalso
            rw [aRecover, ackedUna] at guard
            rw [ackedUna, aMax] at flight
            omega
        refine fast_of_selected rRes rCold rNext rowCong rowMax (entered_fast ent ?_)
        rw [sendEq, aNextMax bnext]
    · rcases selFacts with same | ⟨_, _, _, _, ent, _⟩
      · obtain ⟨bFast, notOver⟩ := advFast adv rf (rowRecover.trans (same.congestion ▸ aRecover))
        exact ⟨bFast, Or.inr ⟨adv, notOver⟩⟩
      · have np : selected.send_cold.ep_partial = .NotYet := ent.partial_unseen
        rw [rCold, np] at seen; cases seen
    · rw [rIw]
      rcases outcome with same | entryFacts
      · rw [same.iw_bit]
        exact aIw (by rw [pUna]; exact adv) (by rw [pIss]; exact initial)
      · obtain ⟨_, _, rec⟩ := entryFacts.recovery
        exact (notFast (rowRec.trans rec.fast)).elim
  · -- an ACK of nothing new
    have nadvS := nadvSpec adv
    have dupFacts : acked.send.next = prepared.send.next ∧ LimitedMask acked ∧
        (prepared.congestion.recovery = .Fast → DupFast prepared acked) ∧
        (prepared.congestion.recovery ≠ .Fast → acked.congestion.recovery = .Fast →
          Entered acked) := by
      obtain ⟨_, drun⟩ | ⟨e, _⟩ := dupRun adv
      · have duplicate := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM prepared
          acked _ _ _ pMss drun
        exact ⟨duplicate.send_next, duplicate.limited pL, duplicate.fast, duplicate.entered⟩
      · subst e
        exact ⟨rfl, pL, fun _ => DupFast.refl _,
          fun nf f => absurd f nf⟩
    obtain ⟨aNext, aL, aDup, aEnt⟩ := dupFacts
    have aNext' : acked.send.next = before.send.next := aNext.trans pNext
    have selFacts : TcpLayerTopCloseArriveAckSyncSpec.SackStageKept acked selected ∨
        (acked.congestion.recovery = .None ∧ selected.send = acked.send ∧
          Entered selected ∧ LimitedMask selected) := by
      rcases outcome with same | entryFacts
      · exact Or.inl same
      · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
        have none : acked.congestion.recovery = .None := (congrArg (·.recovery) preKept.congestion).symm.trans rec.idle
        have fast := rec.fast
        have sendEq : selected.send = acked.send := rec.send.trans preKept.send
        rcases sack_branch iR iM eR eM sackRun with same | erun
        · rw [same, none] at fast; cases fast
        · obtain ⟨-, eL, eEnt⟩ := TcpLayerTopAckStageGate.enter_sack_gate iR iM eR eM _ _ _ _ learned erun
          exact Or.inr ⟨none, sendEq, eEnt (by rw [none]; intro e; cases e) fast aL, eL aL⟩
    have selNext : selected.send.next = before.send.next := by
      rcases selFacts with same | ⟨_, sendEq, _⟩
      · rw [same.send, aNext']
      · rw [sendEq, aNext']
    have selL : LimitedMask selected := by
      rcases selFacts with same | ⟨_, _, _, l⟩
      · exact same.limited aL
      · exact l
    -- a row in fast recovery after the stage that was not before had SND.NXT = SND.MAX
    have enteredNext : before.congestion.recovery ≠ .Fast →
        row.congestion.recovery = .Fast → before.send.next = before.send.max := by
      intro bnf rf
      rcases nextOrRecover with e | r
      · exact e
      · exfalso
        rcases nadvR adv with ⟨entry, _, _⟩ | ⟨_, keep | ⟨_, _, lt, flight, _, _⟩⟩
        · obtain ⟨_, ⟨_, _, guard⟩⟩ := entry
          obtain ⟨_, _, below⟩ := guard
          have below' : before.congestion.recover.val < before.send.una.val - 1 := below
          omega
        · exact bnf (keep.2.symm.trans rf)
        · omega
    refine ⟨{ recover_end := fun ne => ?_, limited := rowL selL, fast := fun rf => ?_ }, fun rf seen => ?_,
      fun advancing => (adv advancing).elim, fun advancing => (adv advancing).elim⟩
    · rcases nadvR adv with ⟨_, _, bound⟩ | ⟨_, keep | ⟨_, _, _, _, _, bound⟩⟩
      · rw [rowMax]; exact bound
      · rw [keep.1, rowMax]
        rcases nextOrRecover with e | r
        · exfalso; apply ne
          rw [rNext, selNext, e, rowMax]
        · exact r
      · rw [rowMax]; exact bound
    · by_cases bFast : before.congestion.recovery = .Fast
      · -- the ACK keeps the episode: no entry, `selected = acked`
        have pFast : prepared.congestion.recovery = .Fast := pRec.trans bFast
        have noEntry : ¬ TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared seg ack :=
          fun en => en.2.2.2.1 pFast
        have aRec : acked.congestion.recovery = .Fast := (nadvS.2 noEntry).2.trans pFast
        have same : TcpLayerTopCloseArriveAckSyncSpec.SackStageKept acked selected := by
          rcases selFacts with same | ⟨none, _⟩
          · exact same
          · rw [aRec] at none; cases none
        have duplicate := aDup pFast
        have beforeFast := old.fast bFast
        have sentLe : acked.send_cold.ep_seg_sent.val ≤ before.send_cold.ep_seg_sent.val := by
          rcases duplicate.count with e | ⟨e, _⟩
          · rw [e]
            rcases pSent.1 with e' | e'
            · rw [e']
            · rw [e']; exact Nat.zero_le _
          · rw [e]; exact Nat.zero_le _
        have budgetEq : acked.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget :=
          duplicate.budget.trans pBudget
        refine fast_of_selected rRes rCold rNext rowCong rowMax {
          next_eq := by rw [same.send, aNext', beforeFast.next_eq], credit_zero := ?_, budget_positive := ?_,
          lost_budget := ?_, first_budget := ?_ }
        · rw [same.fast_credit aRec]
          rcases duplicate.credit with ⟨e, -⟩ | e
          · rw [e, pCredit, beforeFast.credit_zero]
          · exact e
        · rw [same.send_cold]; exact budgetEq ▸ beforeFast.budget_positive
        · intro l
          rw [same.resend] at l
          rw [same.send_cold]
          rcases duplicate.lost_owed l with lt | pl
          · exact lt
          · rw [budgetEq]
            exact Nat.lt_of_le_of_lt sentLe (beforeFast.lost_budget (by rw [← pRes]; exact pl))
        · intro f
          rw [same.resend] at f
          rw [same.send_cold, same.congestion]
          rcases beforeFast.first_budget (by rw [← pRes]; exact duplicate.first_owed.mp f) with lt | ⟨bp, bs⟩
          · left; rw [budgetEq]; exact Nat.lt_of_le_of_lt sentLe lt
          · right
            refine ⟨?_, ?_⟩
            · rw [← same.congestion, ← rowRepair, rRepair]; exact bp
            · rw [duplicate.partial_ack, pPartial]; exact bs
      · have bnext := enteredNext bFast rf
        have ent : Entered selected := by
          rcases selFacts with same | ⟨_, _, ent, _⟩
          · have aFast : acked.congestion.recovery = .Fast :=
              (congrArg (·.recovery) same.congestion).symm.trans (rowRec.symm.trans rf)
            have aEnt' := aEnt (by rw [pRec]; exact bFast) aFast
            exact {
              first_owed := same.resend.trans aEnt'.first_owed
              sent_zero := by rw [same.send_cold]; exact aEnt'.sent_zero
              budget_positive := by rw [same.send_cold]; exact aEnt'.budget_positive
              partial_unseen := by rw [same.send_cold]; exact aEnt'.partial_unseen
              credit_zero := (same.fast_credit aFast).trans aEnt'.credit_zero }
          · exact ent
        refine fast_of_selected rRes rCold rNext rowCong rowMax (entered_fast ent ?_)
        rw [selNext, bnext]
    · by_cases bFast : before.congestion.recovery = .Fast
      · have pFast : prepared.congestion.recovery = .Fast := pRec.trans bFast
        have noEntry : ¬ TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared seg ack :=
          fun en => en.2.2.2.1 pFast
        have aRec : acked.congestion.recovery = .Fast := (nadvS.2 noEntry).2.trans pFast
        have same : TcpLayerTopCloseArriveAckSyncSpec.SackStageKept acked selected := by
          rcases selFacts with same | ⟨none, _⟩
          · exact same
          · rw [aRec] at none; cases none
        have duplicate := aDup pFast
        refine ⟨bFast, Or.inl ⟨?_, adv⟩⟩
        rw [rCold, same.send_cold] at seen
        rw [← pPartial, ← duplicate.partial_ack]; exact seen
      · have ent : Entered selected := by
          rcases selFacts with same | ⟨_, _, ent, _⟩
          · have aFast : acked.congestion.recovery = .Fast :=
              (congrArg (·.recovery) same.congestion).symm.trans (rowRec.symm.trans rf)
            have aEnt' := aEnt (by rw [pRec]; exact bFast) aFast
            exact {
              first_owed := same.resend.trans aEnt'.first_owed
              sent_zero := by rw [same.send_cold]; exact aEnt'.sent_zero
              budget_positive := by rw [same.send_cold]; exact aEnt'.budget_positive
              partial_unseen := by rw [same.send_cold]; exact aEnt'.partial_unseen
              credit_zero := (same.fast_credit aFast).trans aEnt'.credit_zero }
          · exact ent
        have np : selected.send_cold.ep_partial = .NotYet := ent.partial_unseen
        rw [rCold, np] at seen; cases seen

end Stage

end TcpLayerTopAckStageFastGate
