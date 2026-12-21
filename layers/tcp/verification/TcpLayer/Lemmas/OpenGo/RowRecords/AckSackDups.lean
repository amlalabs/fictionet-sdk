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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem ingest_loop_inspect_false {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (new_una : U64) (limit : Usize) (last : U64) :
    ∀ (n : Nat) (j : Usize) (sending : conn.Sending) (runs : assemble.Runs E) (covered : Bool)
      (sending' : conn.Sending) (runs' : assemble.Runs E) (covered' learned' : Bool),
      limit.val - j.val ≤ n →
      arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack false new_una limit last covered j false =
        ok (sending', runs', covered', learned') →
      learned' = false := by
  intro n
  induction n with
  | zero =>
    intro j sending runs covered sending' runs' covered' learned' hle hrun
    rw [arrive.Conn.ingest_sack_blocks_loop] at hrun
    have hj : ¬ j < limit := by intro h; change j.val < limit.val at h; omega
    simp only [hj, ↓reduceIte] at hrun
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (TcpLayerArrive.ok_inj hrun)).2).2).2.symm
  | succ n ih =>
    intro j sending runs covered sending' runs' covered' learned' hle hrun
    rw [arrive.Conn.ingest_sack_blocks_loop] at hrun
    split at hrun
    · rename_i hlt
      obtain ⟨blk, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
      obtain ⟨left, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
      obtain ⟨right, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
      obtain ⟨⟨runs1, cov1, l1⟩, hstep, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
      have hl1 : l1 = false := by
        split at hstep
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at hstep
          obtain ⟨⟨_, runs2⟩, _, hstep⟩ := TcpLayerArrive.bind_ok_inv hstep
          exact (Prod.mk.inj (Prod.mk.inj (TcpLayerArrive.ok_inj hstep)).2).2.symm
        · exact (Prod.mk.inj (Prod.mk.inj (TcpLayerArrive.ok_inj hstep)).2).2.symm
      subst hl1
      simp only [uncurry_apply_pair] at htail
      obtain ⟨j1, hj1, htail⟩ := TcpLayerArrive.bind_ok_inv htail
      have hj1v : j1.val = j.val + 1 := by
        have e := UScalar.add_equiv j 1#usize
        rw [hj1] at e; simp only [Result.match.ok] at e; exact e.2.1
      change j.val < limit.val at hlt
      exact ih j1 sending runs1 cov1 sending' runs' covered' learned' (by omega) htail
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (TcpLayerArrive.ok_inj hrun)).2).2).2.symm

theorem ingest_sack_blocks_learned_inspect {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inspect : Bool} {new_una : U64}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect new_una = ok (true, c')) :
    inspect = true := by
  cases inspect with
  | true => rfl
  | false =>
    exfalso
    unfold arrive.Conn.ingest_sack_blocks at h
    simp only [lift, bind_ok] at h
    obtain ⟨limit, _, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨sending', runs', cov', learned'⟩, hloop, h⟩ := TcpLayerArrive.bind_ok_inv h
    have hf := ingest_loop_inspect_false sack new_una limit
      c.incarnation.send_cold.ep_last_seq limit.val 0#usize c.incarnation.send c.sacked false
      sending' runs' cov' learned' (by omega) hloop
    subst hf
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, _, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, _, h⟩ := TcpLayerArrive.bind_ok_inv h
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj h)).1

theorem cap_successive_loss_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {a b : conn.Conn B E} {u cw ss : U64}
    (hcp : arrive.Conn.cap_successive_loss iR iM eR eM a u cw ss = ok b) :
    b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
  unfold arrive.Conn.cap_successive_loss at hcp
  split at hcp
  · rw [← TcpLayerArrive.ok_inj hcp]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨⟨_, _⟩, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    obtain ⟨_, _, hcp⟩ := TcpLayerArrive.bind_ok_inv hcp
    rw [← TcpLayerArrive.ok_inj hcp]; exact ⟨rfl, rfl, rfl⟩

theorem clear_limited_transmit_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {a b : conn.Conn B E}
    (hc : conn.Conn.clear_limited_transmit iR iM eR eM a = ok b) :
    b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
  rw [conn.Conn.clear_limited_transmit_eq] at hc
  simp only [lift, bind_ok] at hc
  split at hc <;> (rw [← TcpLayerArrive.ok_inj hc]; exact ⟨rfl, rfl, rfl⟩)

theorem enter_sack_entered_dups_zero {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self self4 self5 out : conn.Conn B E} {flight maxPrev : U64}
    (budgetOk : arrive.Conn.init_recovery_budget iR iM eR eM
      (TcpEffect.enterSackPreBudget self4 flight maxPrev) flight self.incarnation.send.una
      self.incarnation.send.max = ok self5)
    (finalOk : conn.Conn.refresh_cold_mask iR iM eR eM
      (TcpEffect.enterSackPreRefresh self self5) = ok out) :
    out.send_cold.sack_dups = 0#u8 := by
  obtain ⟨_, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
  have h4 := TcpLayerArrive.ok_inj (finalOk.symm.trans hmask)
  obtain ⟨_, hbg⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM _ flight self.incarnation.send.una self.incarnation.send.max
  have h5 := TcpLayerArrive.ok_inj (budgetOk.symm.trans hbg)
  rw [h4]
  change self5.send_cold.sack_dups = 0#u8
  rw [h5]
  rfl

theorem duplicate_sack_dups {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    (d.send_cold.sack_dups = 0#u8 ∨ d.send_cold.sack_dups = x.send_cold.sack_dups) ∧
      (d.congestion.recovery = .None → x.congestion.recovery = .None) ∧
      d.send = x.send := by
  have hep : ∀ {a b : conn.Conn B E}, TcpEffect.DuplicateEpCheck iR iM eR eM a b →
      b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
    intro a b he
    cases he with
    | not_fast _ => exact ⟨rfl, rfl, rfl⟩
    | fast _ ep_ok =>
      obtain ⟨_, heq⟩ := TcpLayerTopCloseArriveAckSpec.ep_round_check_total iR iM eR eM a false
      rw [heq] at ep_ok
      cases TcpLayerArrive.ok_inj ep_ok
      exact ⟨rfl, rfl, rfl⟩
  have htail : ∀ {rec : congestion.Recovery} {a b : conn.Conn B E},
      TcpEffect.DuplicateSackTail iR iM eR eM rec a b →
      b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
      b.send = a.send := by
    intro rec a b ht
    cases ht with
    | keep _ => exact ⟨rfl, rfl, rfl⟩
    | sack _ _ sack_ok =>
      have hsr := (TcpEffect.sack_recovery_effect iR iM eR eM a b).mp sack_ok
      have hsw : ∀ {cg cg' : congestion.Congestion} {fl pi : U64},
          congestion.sack_window cg fl pi = ok cg' → cg'.recovery = cg.recovery := by
        intro cg cg' fl pi hw
        unfold congestion.sack_window at hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        obtain ⟨_, _, hw⟩ := TcpLayerArrive.bind_ok_inv hw
        rw [← TcpLayerArrive.ok_inj hw]
      cases hsr with
      | keep_first _ _ _ hw _ | budget_exhausted _ _ _ hw _ _ | resend_lost _ _ _ hw _ _ _ _
      | window_full _ _ _ hw _ _ _ | no_hole _ _ _ hw _ _ _ _ =>
        exact ⟨rfl, hsw hw, rfl⟩
  match TcpEffect.duplicate_to_run iR iM eR eM h with
  | .window_update ep _ tail =>
    obtain ⟨e1, e2, e3⟩ := hep ep
    obtain ⟨t1, t2, t3⟩ := htail tail
    exact ⟨Or.inr (t1.trans e1), fun h0 => by rw [← e2, ← t2]; exact h0, t3.trans e3⟩
  | .duplicate ep _ _ _ _ cc_step limited resend_step tail =>
    obtain ⟨e1, e2, e3⟩ := hep ep
    obtain ⟨t1, t2, t3⟩ := htail tail
    have hcc : ∀ {self1 : conn.Conn B E} {lf : U64} {c : congestion.Congestion} {cc : conn.Cc}
        {resend : conn.Resend},
        TcpEffect.DuplicateCc self1 lf c cc resend →
        c.recovery = .None → self1.congestion.recovery = .None := by
      intro self1 lf cg cc resend hcs hnone
      cases hcs with
      | reno _ dup_ok =>
        cases hr : self1.congestion.recovery with
        | None => rfl
        | Fast =>
          unfold congestion.duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Fast := hr
          rw [hr'] at dup_ok
          simp only [↓reduceIte, lift, bind_ok] at dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
          simp at hnone
        | Timeout =>
          unfold congestion.duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Timeout := hr
          rw [hr'] at dup_ok
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at dup_ok
          split at dup_ok
          · obtain ⟨b1, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
            split at dup_ok
            · obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              cases hnone
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              simp at hnone
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
            simp at hnone
      | cubic _ dup_ok =>
        cases hr : self1.congestion.recovery with
        | None => rfl
        | Fast =>
          unfold congestion.cubic_duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Fast := hr
          rw [hr'] at dup_ok
          simp only [↓reduceIte, lift, bind_ok] at dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
          obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
          simp at hnone
        | Timeout =>
          unfold congestion.cubic_duplicate_ack at dup_ok
          have hr' : self1.incarnation.congestion.recovery = .Timeout := hr
          rw [hr'] at dup_ok
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at dup_ok
          split at dup_ok
          · obtain ⟨b1, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
            split at dup_ok
            · obtain ⟨⟨_, _⟩, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨_, _, dup_ok⟩ := TcpLayerArrive.bind_ok_inv dup_ok
              obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              cases hnone
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
              simp at hnone
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj dup_ok)
            simp at hnone
    have hlim : ∀ {self1 self2 : conn.Conn B E} {c2 : congestion.Congestion} {cc : conn.Cc},
        TcpEffect.DuplicateLimited iR iM eR eM self1 ece newSack c2 cc self2 →
        self2.send_cold.sack_dups = self1.send_cold.sack_dups ∧
        self2.congestion.recovery = c2.recovery ∧ self2.send = self1.send := by
      intro self1 self2 c2 cc hl
      cases hl with
      | end_credit _ end_ok =>
        unfold conn.Conn.end_limited_credit at end_ok
        rw [← TcpLayerArrive.ok_inj end_ok]; exact ⟨rfl, rfl, rfl⟩
      | grant _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | no_grant _ _ _ => exact ⟨rfl, rfl, rfl⟩
    obtain ⟨l1, l2, l3⟩ := hlim limited
    have hcapRec : ∀ {self1 : conn.Conn B E} {cg : congestion.Congestion},
        (TcpEffect.duplicateCapCongestion self1 ece cg).recovery = cg.recovery := by
      intro self1 cg; unfold TcpEffect.duplicateCapCongestion; split_ifs <;> rfl
    cases resend_step with
    | keep _ =>
      refine ⟨Or.inr (t1.trans (l1.trans e1)), fun h0 => ?_, t3.trans (l3.trans e3)⟩
      rw [t2, l2, hcapRec] at h0
      rw [← e2]
      exact hcc cc_step h0
    | @first _ _ self7 _ _ clear_ok entry ece_cwnd refresh_ok =>
      obtain ⟨_, cl2, cl3⟩ := clear_limited_transmit_sack_dups clear_ok
      have hentry : ∀ {self1 self4 self6 : conn.Conn B E} {fl : U64},
          TcpEffect.DuplicateRecoveryEntry iR iM eR eM self1 self4 fl self6 →
          self6.send_cold.sack_dups = 0#u8 ∧ self6.congestion.recovery = self4.congestion.recovery ∧
          self6.send = self4.send := by
        intro self1 self4 self6 fl he
        cases he with
        | fast _ => exact ⟨rfl, rfl, rfl⟩
        | enter _ budget_ok cap_ok =>
          obtain ⟨_, hbg⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
            iR iM eR eM _ fl self1.incarnation.send.una self1.incarnation.send.max
          have hb_eq := TcpLayerArrive.ok_inj (budget_ok.symm.trans hbg)
          obtain ⟨hc1, hc2, hc3⟩ := cap_successive_loss_sack_dups cap_ok
          rw [hc1, hc2, hc3, hb_eq]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨he1, he2, he3⟩ := hentry entry
      have hece : ∀ {a b : conn.Conn B E}, TcpEffect.DuplicateEceCwnd a ece b →
          b.send_cold.sack_dups = a.send_cold.sack_dups ∧ b.congestion.recovery = a.congestion.recovery ∧
          b.send = a.send := by
        intro a b hew
        cases hew with
        | ece _ _ => exact ⟨rfl, rfl, rfl⟩
        | plain _ => exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hw1, hw2, hw3⟩ := hece ece_cwnd
      obtain ⟨_, hrf⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      have href_eq := TcpLayerArrive.ok_inj (refresh_ok.symm.trans hrf)
      refine ⟨Or.inl (by rw [t1, href_eq]; change self7.send_cold.sack_dups = 0#u8; rw [hw1]; exact he1), fun h0 => ?_,
        by rw [t3, href_eq]; change self7.send = _; rw [hw3, he3, cl3, l3, e3]⟩
      rw [t2, href_eq] at h0
      change self7.congestion.recovery = congestion.Recovery.None at h0
      rw [hw2, he2, cl2, l2, hcapRec] at h0
      rw [← e2]
      exact hcc cc_step h0


end TcpLayerTopOpenGoRowRecords
