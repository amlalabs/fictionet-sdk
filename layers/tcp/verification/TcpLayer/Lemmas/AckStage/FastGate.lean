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

/-- The gate's row clauses: SND.NXT below SND.MAX only with `recover` at SND.MAX - 1, a credit
only with its mask bit, and in fast recovery SND.NXT = SND.MAX, no credit, a positive budget, a
lost segment owed only with budget left, a fast retransmit owed only with budget left or after
a partial ACK without SACK. -/
def GateRow (row : conn.Conn B E) : Prop :=
  (row.send.next ≠ row.send.max → row.congestion.recover.val + 1 = row.send.max.val) ∧
  LimitedMask row ∧
  (row.congestion.recovery = .Fast →
    row.send.next = row.send.max ∧ row.send_cold.limited_credit = 0#u8 ∧
    0 < row.send_cold.ep_seg_budget.val ∧
    (row.incarnation.resend = .Lost →
      row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) ∧
    (row.incarnation.resend = .First →
      row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
      (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen)))

section Stage
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem sack_branch {acked selected : conn.Conn B E} {hasSack : Bool} {una ack m : U64}
    {e a : Bool}
    (h : (if hasSack = true then
      if una ≤ ack then
        if ack ≤ m then arrive.Conn.enter_sack_recovery iR iM eR eM acked e a else ok acked
      else ok acked
     else ok acked) = ok selected) :
    selected = acked ∨ arrive.Conn.enter_sack_recovery iR iM eR eM acked e a = ok selected := by
  split at h
  · split at h
    · split at h
      · exact Or.inr h
      · exact Or.inl (TcpLayerArrive.ok_inj h).symm
    · exact Or.inl (TcpLayerArrive.ok_inj h).symm
  · exact Or.inl (TcpLayerArrive.ok_inj h).symm

/-- A row with no fast recovery that enters it: the fresh round, with SND.NXT at SND.MAX. -/
theorem entered_fast {row : conn.Conn B E} {m : U64} (ent : Entered row) (next : row.send.next = m) :
    row.send.next = m ∧ row.send_cold.limited_credit = 0#u8 ∧
      0 < row.send_cold.ep_seg_budget.val ∧
      (row.incarnation.resend = .Lost →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) ∧
      (row.incarnation.resend = .First →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
        (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen)) := by
  refine ⟨next, ent.credit_zero, ent.budget_positive,
    fun lost => (by rw [ent.first_owed] at lost; cases lost), fun _ => Or.inl ?_⟩
  rw [ent.sent_zero]; exact ent.budget_positive

/-- The fast clauses of a row read through the fields the ACK stage copies from `selected`. -/
theorem fast_of_selected {row selected : conn.Conn B E} {m : U64}
    (rRes : row.incarnation.resend = selected.incarnation.resend)
    (rCold : row.send_cold = selected.send_cold) (rNext : row.send.next = selected.send.next)
    (rowCong : row.congestion = selected.congestion) (rowMax : row.send.max = m)
    (h : selected.send.next = m ∧ selected.send_cold.limited_credit = 0#u8 ∧
      0 < selected.send_cold.ep_seg_budget.val ∧
      (selected.incarnation.resend = .Lost →
        selected.send_cold.ep_seg_sent.val < selected.send_cold.ep_seg_budget.val) ∧
      (selected.incarnation.resend = .First →
        selected.send_cold.ep_seg_sent.val < selected.send_cold.ep_seg_budget.val ∨
        (selected.congestion.repair = .Partial ∧ selected.send_cold.ep_partial = .Seen))) :
    row.send.next = row.send.max ∧ row.send_cold.limited_credit = 0#u8 ∧
      0 < row.send_cold.ep_seg_budget.val ∧
      (row.incarnation.resend = .Lost →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) ∧
      (row.incarnation.resend = .First →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
        (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen)) := by
  rw [rRes, rCold, rNext, rowCong, rowMax]
  exact h

/-- **The gate's row clauses across the ACK stage.** -/
theorem AckSackStage.gate {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : TcpLayerTopCloseArriveAckSyncSpec.AckSackStage iR iM eR eM lwE before row seg ack
      sack sack_len)
    (old : GateRow before)
    (unaPos : 0 < before.send.una.val)
    (unaMax : before.send.una.val ≤ before.send.max.val)
    (ackMax : ack.val ≤ before.send.max.val)
    (mss : before.congestion.mss.val ≤ 65535)
    (rowMax : row.send.max = before.send.max)
    (advFast : before.send.una.val < ack.val → row.congestion.recovery = .Fast →
      row.congestion.recover = before.congestion.recover →
      before.congestion.recovery = .Fast ∧ ack.val ≤ before.congestion.recover.val) :
    GateRow row ∧
    (row.congestion.recovery = .Fast → row.send_cold.ep_partial = .Seen →
      before.congestion.recovery = .Fast ∧
      ((before.send_cold.ep_partial = .Seen ∧ ¬ before.send.una.val < ack.val) ∨
        (before.send.una.val < ack.val ∧ ack.val ≤ before.congestion.recover.val))) ∧
    (before.send.una.val < ack.val → row.send_cold.limited_credit = 0#u8) ∧
    (before.send.una.val < ack.val → ack.val = before.send.iss.val + 1 →
      row.congestion.recovery ≠ .Fast → iwBit row = conn.COLD_IW.val) := by
  have advR := fun adv => TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery
    iR iM eR eM stage adv
  have nadvR := fun nadv => TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
    iR iM eR eM stage nadv unaPos
  unfold TcpLayerTopCloseArriveAckSyncSpec.AckSackStage at stage
  dsimp only at stage
  obtain ⟨prepared, acked, selected, facts⟩ := stage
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
  obtain ⟨oldN, oldL, oldF⟩ := old
  have pBudget : prepared.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget := by rw [pCold]
  have pCredit : prepared.send_cold.limited_credit = before.send_cold.limited_credit := by
    rw [pCold]
  have pPartial : prepared.send_cold.ep_partial = before.send_cold.ep_partial := by rw [pCold]
  have pRec : prepared.congestion.recovery = before.congestion.recovery := frame.2.2.1
  have pRecover : prepared.congestion.recover = before.congestion.recover := frame.2.1
  have pRepair : prepared.congestion.repair = before.congestion.repair := frame.2.2.2.2.2.2
  have pMss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.1]; exact mss
  have pL : LimitedMask prepared := pLim oldL
  have rowRec : row.congestion.recovery = selected.congestion.recovery := by rw [rowCong]
  have rowRecover : row.congestion.recover = selected.congestion.recover := by rw [rowCong]
  have rowRepair : row.congestion.repair = selected.congestion.repair := by rw [rowCong]
  have rowL : LimitedMask selected → LimitedMask row := fun h => h.of_eq (by rw [rCold]) rBit
  -- SND.NXT before the stage is SND.MAX unless `recover` is SND.MAX - 1.
  have nextOrRecover : before.send.next = before.send.max ∨
      before.congestion.recover.val + 1 = before.send.max.val := by
    by_cases e : before.send.next = before.send.max
    · exact Or.inl e
    · exact Or.inr (oldN e)
  -- the sent count after the stage never exceeds the old one
  by_cases adv : before.send.una.val < ack.val
  · -- an ACK of new data
    have run := (advSpec adv).1
    have aRecover : acked.congestion.recover = before.congestion.recover := (advSpec adv).2.1
    obtain ⟨aNext, cbA, faA, aZero, aIw⟩ := TcpLayerTopAckStageGate.advance_una_inner_gate iR iM eR eM
      prepared acked ack _ _ run
    have aL : LimitedMask acked := cbA.limited pL
    have aNextMax : before.send.next = before.send.max → acked.send.next = before.send.max := by
      intro e
      rw [aNext, pNext, e]
      have : ¬ before.send.max < ack := fun lt => absurd ackMax (Nat.not_le.mpr lt)
      simp only [this, ↓reduceIte]
    have ackedUna : acked.send.una = ack := by simpa only [adv, ↓reduceIte] using aUna
    have selFacts : (selected = acked) ∨
        (acked.congestion.recovery = .None ∧ acked.congestion.recover.val ≤ acked.send.una.val - 1 ∧
          acked.send.una.val < acked.send.max.val ∧ selected.send = acked.send ∧
          Entered selected ∧ LimitedMask selected) := by
      rcases outcome with same | entryFacts
      · exact Or.inl same
      · have none := entryFacts.recovery.idle
        have guard := entryFacts.recovery.guard
        have flight := entryFacts.recovery.flight
        have fast := entryFacts.recovery.fast
        have sendEq := entryFacts.recovery.send
        rcases sack_branch iR iM eR eM sackRun with same | erun
        · rw [same, none] at fast; cases fast
        · obtain ⟨-, eL, eEnt⟩ := TcpLayerTopAckStageGate.enter_sack_gate iR iM eR eM _ _ _ _ erun
          exact Or.inr ⟨none, guard, flight, sendEq, eEnt (by rw [none]; intro e; cases e) fast aL,
            eL aL⟩
    have selNext : selected.send.next = acked.send.next := by
      rcases selFacts with same | ⟨_, _, _, sendEq, _⟩
      · rw [same]
      · rw [sendEq]
    have selL : LimitedMask selected := by
      rcases selFacts with same | ⟨_, _, _, _, _, l⟩
      · rw [same]; exact aL
      · exact l
    have selCredit : selected.send_cold.limited_credit = 0#u8 := by
      rcases selFacts with same | ⟨_, _, _, _, entered, _⟩
      · rw [same]
        exact aZero pL
      · exact entered.credit_zero
    refine ⟨⟨fun ne => ?_, rowL selL, fun rf => ?_⟩, fun rf seen => ?_,
      fun _ => by rw [rCold]; exact selCredit, fun _ initial notFast => ?_⟩
    · rcases advR adv with keep | ⟨_, _, _, bound⟩
      · rw [keep, rowMax]
        rcases nextOrRecover with e | r
        · exfalso; apply ne
          rw [rNext, selNext, aNextMax e, rowMax]
        · exact r
      · rw [rowMax]; exact bound
    · rcases selFacts with same | ⟨none, guard, flight, sendEq, ent, _⟩
      · subst same
        have aFast : selected.congestion.recovery = .Fast := rowRec.symm.trans rf
        obtain ⟨bFast, notOver⟩ := advFast adv rf (rowRecover.trans aRecover)
        have fa := faA (pRec.trans bFast) (by rw [pRecover]; exact Nat.not_lt.mpr notOver) aFast
        obtain ⟨fa1, fa2, fa3, fa4⟩ := fa.1
        obtain ⟨bNext, _, bBudget, bLost, bFirst⟩ := oldF bFast
        refine fast_of_selected rRes rCold rNext rowCong rowMax ⟨aNextMax bNext, selCredit, ?_, ?_, ?_⟩
        · rw [fa1, pBudget]; exact bBudget
        · intro l
          cases hr : selected.congestion.repair
          · exact absurd l (fa3 hr).2
          · exact (fa4 hr).2.2 l
        · intro f
          cases hr : selected.congestion.repair
          · exact Or.inr ⟨rfl, (fa3 hr).1⟩
          · have bf : before.incarnation.resend = .First := by
              rw [← pRes]; exact (fa4 hr).2.1.mp f
            have bSack : before.congestion.repair = .Sack := by
              rw [← rRepair, rowRepair]; exact hr
            rcases bFirst bf with lt | ⟨bp, _⟩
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
      · subst same
        have aFast : selected.congestion.recovery = .Fast := rowRec.symm.trans rf
        obtain ⟨bFast, notOver⟩ := advFast adv rf (rowRecover.trans aRecover)
        exact ⟨bFast, Or.inr ⟨adv, notOver⟩⟩
      · have np : selected.send_cold.ep_partial = .NotYet := ent.partial_unseen
        rw [rCold, np] at seen; cases seen
    · rw [rIw]
      rcases outcome with same | entryFacts
      · rw [same]
        exact aIw (by rw [pUna]; exact adv) (by rw [pIss]; exact initial)
      · have fast := entryFacts.recovery.fast
        exact (notFast (rowRec.trans fast)).elim
  · -- an ACK of nothing new
    have nadvS := nadvSpec adv
    have dupFacts : acked.send.next = prepared.send.next ∧ LimitedMask acked ∧
        (prepared.congestion.recovery = .Fast → DupFast prepared acked) ∧
        (prepared.congestion.recovery ≠ .Fast → acked.congestion.recovery = .Fast →
          Entered acked) := by
      by_cases test : TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest prepared seg ack = true
      · obtain ⟨ns, drun, _⟩ := (dupRun adv).1 test
        have duplicate := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM prepared
          acked _ _ _ pMss drun
        exact ⟨duplicate.send_next, duplicate.limited pL, duplicate.fast, duplicate.entered⟩
      · have e := (dupRun adv).2 test
        subst e
        exact ⟨rfl, pL, fun _ => DupFast.refl _,
          fun nf f => absurd f nf⟩
    obtain ⟨aNext, aL, aDup, aEnt⟩ := dupFacts
    have aNext' : acked.send.next = before.send.next := aNext.trans pNext
    have selFacts : (selected = acked) ∨
        (acked.congestion.recovery = .None ∧ selected.send = acked.send ∧
          Entered selected ∧ LimitedMask selected) := by
      rcases outcome with same | entryFacts
      · exact Or.inl same
      · have none := entryFacts.recovery.idle
        have fast := entryFacts.recovery.fast
        have sendEq := entryFacts.recovery.send
        rcases sack_branch iR iM eR eM sackRun with same | erun
        · rw [same, none] at fast; cases fast
        · obtain ⟨-, eL, eEnt⟩ := TcpLayerTopAckStageGate.enter_sack_gate iR iM eR eM _ _ _ _ erun
          exact Or.inr ⟨none, sendEq, eEnt (by rw [none]; intro e; cases e) fast aL, eL aL⟩
    have selNext : selected.send.next = before.send.next := by
      rcases selFacts with same | ⟨_, sendEq, _⟩
      · rw [same, aNext']
      · rw [sendEq, aNext']
    have selL : LimitedMask selected := by
      rcases selFacts with same | ⟨_, _, _, l⟩
      · rw [same]; exact aL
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
    refine ⟨⟨fun ne => ?_, rowL selL, fun rf => ?_⟩, fun rf seen => ?_,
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
        have same : selected = acked := by
          rcases selFacts with same | ⟨none, _⟩
          · exact same
          · rw [aRec] at none; cases none
        subst same
        have duplicate := aDup pFast
        obtain ⟨bNext, bCredit, bBudget, bLost, bFirst⟩ := oldF bFast
        have sentLe : selected.send_cold.ep_seg_sent.val ≤ before.send_cold.ep_seg_sent.val := by
          rcases duplicate.count with e | ⟨e, _⟩
          · rw [e]
            rcases pSent.1 with e' | e'
            · rw [e']
            · rw [e']; exact Nat.zero_le _
          · rw [e]; exact Nat.zero_le _
        have budgetEq : selected.send_cold.ep_seg_budget = before.send_cold.ep_seg_budget :=
          duplicate.budget.trans pBudget
        refine fast_of_selected rRes rCold rNext rowCong rowMax ⟨by rw [aNext', bNext], ?_, ?_, ?_, ?_⟩
        · rcases duplicate.credit with ⟨e, -⟩ | e
          · rw [e, pCredit, bCredit]
          · exact e
        · rw [budgetEq]; exact bBudget
        · intro l
          rcases duplicate.lost_owed l with lt | pl
          · exact lt
          · rw [budgetEq]
            exact Nat.lt_of_le_of_lt sentLe (bLost (by rw [← pRes]; exact pl))
        · intro f
          rcases bFirst (by rw [← pRes]; exact duplicate.first_owed.mp f) with lt | ⟨bp, bs⟩
          · left; rw [budgetEq]; exact Nat.lt_of_le_of_lt sentLe lt
          · right
            refine ⟨?_, ?_⟩
            · rw [← rowRepair, rRepair]; exact bp
            · rw [duplicate.partial_ack, pPartial]; exact bs
      · have bnext := enteredNext bFast rf
        have ent : Entered selected := by
          rcases selFacts with same | ⟨_, _, ent, _⟩
          · subst same
            exact aEnt (by rw [pRec]; exact bFast) (rowRec.symm.trans rf)
          · exact ent
        refine fast_of_selected rRes rCold rNext rowCong rowMax (entered_fast ent ?_)
        rw [selNext, bnext]
    · by_cases bFast : before.congestion.recovery = .Fast
      · have pFast : prepared.congestion.recovery = .Fast := pRec.trans bFast
        have noEntry : ¬ TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared seg ack :=
          fun en => en.2.2.2.1 pFast
        have aRec : acked.congestion.recovery = .Fast := (nadvS.2 noEntry).2.trans pFast
        have same : selected = acked := by
          rcases selFacts with same | ⟨none, _⟩
          · exact same
          · rw [aRec] at none; cases none
        subst same
        have duplicate := aDup pFast
        refine ⟨bFast, Or.inl ⟨?_, adv⟩⟩
        rw [← pPartial, ← duplicate.partial_ack, ← rCold]; exact seen
      · have ent : Entered selected := by
          rcases selFacts with same | ⟨_, _, ent, _⟩
          · subst same
            exact aEnt (by rw [pRec]; exact bFast) (rowRec.symm.trans rf)
          · exact ent
        have np : selected.send_cold.ep_partial = .NotYet := ent.partial_unseen
        rw [rCold, np] at seen; cases seen

end Stage

end TcpLayerTopAckStageFastGate
