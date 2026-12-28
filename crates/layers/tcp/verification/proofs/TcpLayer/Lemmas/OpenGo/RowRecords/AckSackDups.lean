import FictionetLayerTcp
import TcpLayer.Effect.Conn.EndLimitedCredit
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
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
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
import TcpLayer.Lemmas.Arrive.DuplicateSendKept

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

end TcpLayerTopOpenGoRowRecords
