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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Merge.SackLostOfEdge
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # The SACK entry on an advancing ACK: the loss evidence (`TcpLayerTopDataGeneralGoAdvSackStep`)

An advancing ACK whose ACK check moves SND.UNA to SEG.ACK and then enters fast recovery
(`advEntered`, RFC 6675 section 5) is followed in the endpoint log by the loss detection of the
octet at the new SND.UNA (`entryReaction`). This module proves the evidence that loss detection
needs, independent of the congestion record before it:

* `runs_prune_board`: `Runs::prune_below` at the new SND.UNA keeps
  every run that starts above it as it was, drops every run that starts at or below it, and
  raises the dropped marker to the end of a dropped run that ends past it.
* `sackedBlocks_snoc_adv`: the spec's SACK history after a processed advancing ACK (the
  arrival's valid blocks appended, then the blocks ending at or below the new SND.UNA dropped).
* `histOk_prune`: the history clause `HistOk` carried from the old SND.UNA to the new one.
* `adv_entry_sack_lost`: RFC 6675 `IsLost(SND.UNA)` after the receive (with any entries after it
  that are neither arrivals nor timeouts), and SACK agreed, from the scoreboard the ACK check
  leaves (`arrive_ack_with_hold_sack`: the blocks ingested against the old SND.UNA, then pruned
  below the new one) and the entry's lost edge (`adv_entry_row`'s `SackEntryCong`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk)
open TcpLayerTopRowSackMerge (seqOff seqOff_eq seqOff_rebase)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvSackStep

/-! ## `prune_below` keeps what lies at or above the new SND.UNA -/

/-- Membership in a run slice's board, by index. -/
theorem mem_boardOf_iff {rs : Slice assemble.Run} {n : Usize} (hn : n.val ≤ rs.val.length)
    (q : Nat × Nat) :
    q ∈ boardOf rs n ↔ ∃ (i : Nat) (hi : i < n.val),
      q = ((rs.val[i]'(Nat.lt_of_lt_of_le hi hn)).start.val,
        (rs.val[i]'(Nat.lt_of_lt_of_le hi hn)).«end».val) := by
  constructor
  · intro hq
    rw [List.mem_iff_getElem] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    simp only [List.length_map, List.length_take, Nat.min_eq_left hn] at hi
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [Nat.min_eq_left hn, hi], by simp⟩

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **Prune, board level.** `Runs::prune_below` at `ack` (with SND.UNA `U ≤ ack`): the runs it
leaves meet the run invariant from `ack` and are old runs; the dropped marker does not fall,
and each old run is kept, or ends at or below `ack`, or ends at or below the new dropped
marker. -/
theorem runs_prune_board (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E} {ack : U64}
    {U M : Nat} (hinv : RunsInv lw r U M) (hUa : U ≤ ack.val + 1)
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    RunsInv lw r' (ack.val + 1) M ∧ r.dropped.val ≤ r'.dropped.val ∧
    (∀ q ∈ boardOf (lw.view r'.rows) r'.len, ack.val < q.1 →
      q ∈ boardOf (lw.view r.rows) r.len) ∧
    (∀ q ∈ boardOf (lw.view r.rows) r.len, q ∈ boardOf (lw.view r'.rows) r'.len ∨
      q.2 ≤ ack.val ∨ q.2 ≤ r'.dropped.val) := by
  have hinv' := (TcpLayerSackInv.runs_prune_below_inv_above lw r r' ack U M hinv h).1
  rw [Nat.max_eq_right hUa] at hinv'
  obtain ⟨hD, -, hkeep, hfate⟩ := TcpLayerTopRowSackNative.runs_prune_below_board lw hinv h
  exact ⟨hinv', hD, hkeep, hfate⟩

#print axioms runs_prune_board

/-! ## The spec's SACK history across an advancing ACK -/

/-- **The spec's history across a processed ACK that moves SND.UNA to `U'`**: the arrival's
blocks valid against the send state before it (when SACK is agreed) are appended, then the
blocks ending at or below `U'` are dropped (`sackHistStep`). -/
theorem sackedBlocks_snoc_adv (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M U' : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U') :
    sackedBlocksSinceRto a (tr ++ [.received x m]) =
      (sackedBlocksSinceRto a tr ++
        (if sackAgreed (proj tr) then
          x.seg.sackValues.flatten.filter (TcpLayerTopRowSackNative.specValid U M) else [])).filter
        (fun b => lt32 (UInt32.ofNat U') b.right) := by
  rw [sackedBlocksSinceRto_snoc]
  simp only [sackHistStep, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [huna', huna, hnxt]
  rfl

/-- `lt32` from `UInt32.ofNat U` as the offset from `U`. -/
theorem lt32_ofNat_iff (U : Nat) (v : UInt32) :
    lt32 (UInt32.ofNat U) v = true ↔ 0 < seqOff U v ∧ seqOff U v < 2147483648 :=
  TcpProtoSpec.SendStream.lt32_iff _ _

/-- **`HistOk` from the old SND.UNA `U` to the new one `U'`** (`U ≤ U' ≤ M`): the history with
the blocks ending at or below `U'` dropped against the pruned board (`hkeep`, `hold_ge`, as
`runs_prune_board` gives them), with the dropped marker `D'` the prune leaves. -/
theorem histOk_prune {U U' M D D' : Nat} {b b' : List (Nat × Nat)} {H : List SackBlock}
    (hUU : U ≤ U') (hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (hok : TcpLayerTopRowSackNative.HistOk U M D b H)
    (hap : TcpProtoSpec.SackRecovery.Apart b) (hD : D ≤ D')
    (hkeep : ∀ q ∈ b', U' < q.1 → q ∈ b)
    (habove : ∀ q ∈ b', U' < q.1)
    (hfate : ∀ q ∈ b, q ∈ b' ∨ q.2 ≤ U' ∨ q.2 ≤ D') :
    TcpLayerTopRowSackNative.HistOk U' M D' b'
      (H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right)) := by
  have hsub : ∀ blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right),
      blk ∈ H ∧ U' < U + seqOff U blk.right := by
    intro blk hb
    obtain ⟨hb, hlt⟩ := List.mem_filter.mp hb
    refine ⟨hb, ?_⟩
    have hr := hok.right blk hb
    rw [lt32_ofNat_iff] at hlt
    by_contra hle
    have hv : blk.right.toNat < 4294967296 := blk.right.toBitVec.isLt
    have e1 := seqOff_eq U' blk.right
    have e2 := seqOff_eq U blk.right
    omega
  have hH' : ∀ blk ∈ H, U' < U + seqOff U blk.right →
      blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right) := by
    intro blk hb hpast
    refine List.mem_filter.mpr ⟨hb, ?_⟩
    rw [lt32_ofNat_iff, seqOff_rebase blk.right hUU (by omega)]
    have := hok.right blk hb
    omega
  exact ⟨TcpLayerTopRowSack.right_after_prune hUU hU'M hsub hok.right,
    TcpLayerTopRowSack.above_after_prune hUU hkeep hH' hok.above,
    TcpLayerTopRowSack.hist_after_prune hUU hU'M hspan hap hD hfate hsub hok.right
      hok.hist,
    TcpLayerTopRowSack.crossedSackCovered_after_prune hUU hap hD habove hfate hsub
      hok.crossed hok.hist⟩

#print axioms sackedBlocks_snoc_adv
#print axioms histOk_prune

/-! ## `IsLost(SND.UNA)` after an advancing ACK that takes the SACK entry -/

variable {B : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}

private theorem adv_entry_lost_edge (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {step : arrive.Step}
    (hsacked : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (hntw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    ∃ edge, assemble.Runs.lost_edge eR eM c2.sacked c.congestion.mss = ok edge ∧
      ack.val < edge.val := by
  have inside : TcpEffect.AckInside c ack := by
    have : TcpEffect.ackLow c ≤ c.send.una.val := TcpEffect.ackLow_le_una c
    exact ⟨by omega, hle⟩
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩; rw [same] at hiu; exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  cases (TcpEffect.accept_ack_effect iR iM eR eM c seg sack sack_len ack (step, c2)).mp hgo with
  | time_wait _ is_tw => exact False.elim (hntw is_tw)
  | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 _ _ _
      sack_step ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
    have hself1 : self1.congestion = c.congestion ∧ self1.send.una = c.send.una ∧
        self1.send.max = c.send.max ∧ self1.cc = c.cc ∧
        self1.send_cold.loss_flight = c.send_cold.loss_flight ∧
        self1.agreed.ecn = c.agreed.ecn ∧
        (coldRx self1 = true →
          (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) := by
      cases sack_step with
      | ingest _ _ ingest_ok =>
        obtain ⟨_, _, _, _, hrun, _, _, _, sound⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            (TcpEffect.acceptAckStart c offered) sack sack_len _ ack hsacked hlim
        rw [hrun] at ingest_ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ingest_ok)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, sound.2⟩
      | skip _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcms.2⟩
    obtain ⟨s1Cong, s1Una, s1Max, s1Cc, s1Cold, s1Ecn, s1Rx⟩ := hself1
    have hself2 : self2.congestion.recovery = c.congestion.recovery ∧
        self2.congestion.recover = c.congestion.recover ∧
        self2.congestion.mss = c.congestion.mss ∧
        self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
        self2.send_cold.loss_flight = c.send_cold.loss_flight ∧
        (eceBlock = true ∨
          (coldRx self2 = true →
            (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) := by
      cases ece_step with
      | plain _ =>
        exact ⟨by rw [s1Cong], by rw [s1Cong], by rw [s1Cong], s1Una, s1Max, s1Cold, Or.inr s1Rx⟩
      | ece _ _ ece_ok =>
        obtain ⟨frame2, _, cold2, send2, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM)
            ece_ok (by show CongestionWf self1.congestion self1.cc.cubic; rw [s1Cong, s1Cc]; exact hwfc)
        obtain ⟨fm, fr, fy, -⟩ := frame2
        exact ⟨fy.trans (by rw [s1Cong]), fr.trans (by rw [s1Cong]), fm.trans (by rw [s1Cong]),
          (congrArg conn.Sending.una send2).trans s1Una,
          (congrArg conn.Sending.max send2).trans s1Max,
          (congrArg conn.SendCold.loss_flight cold2).trans s1Cold, Or.inl rfl⟩
    obtain ⟨p2rec, p2recover, p2mss, p2una, p2max, p2cold, p2cond⟩ := hself2
    have h3 : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps eceBlock = ok self3 := by
      cases ack_step with
      | advance _ _ adv_ok => exact adv_ok
      | duplicate at_una _ _ _ _ _ =>
        have : ack.val = c.send.una.val := (congrArg UScalar.val at_una).trans (congrArg UScalar.val p2una)
        omega
      | keep not_adv =>
        rcases not_adv with hle0 | hgt0
        · change ack.val ≤ self2.send.una.val at hle0; rw [p2una] at hle0; omega
        · change self2.send.max.val < ack.val at hgt0; rw [p2max] at hgt0; omega
    have hsd3 : self3.send_cold.sack_dups = 0#u8 :=
      TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero h3 p2cond
    have huna3 : self3.send.una = ack :=
      (TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3).2.2
    have hcong3 : self3.congestion.recovery ≠ .Fast ∧ self3.congestion.mss = c.congestion.mss := by
      by_cases hf : c.congestion.recovery = .Fast
      · have hgt : c.congestion.recover.val < ack.val := by
          by_contra h; exact hent.2 ⟨hf, Nat.le_of_not_lt h⟩
        have hfast := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_fast h3
          (p2rec.trans hf) p2cond (fun _ => by rw [p2cold]; exact hsum hf)
        have hfull := hfast.2.1 (by rw [p2recover]; exact hgt)
        exact ⟨(by rw [hfull.1]; intro h; cases h), hfull.2.2.1.trans p2mss⟩
      · have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [p2rec]; exact hf
        cases eceBlock with
        | true =>
          obtain ⟨pass, r, hc, _⟩ := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece h3 hnf2
          refine ⟨(by rw [hc]; intro h; cases h), ?_⟩
          rw [hc]
          exact (TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss self2.congestion ack self2.send.max pass r).trans p2mss
        | false =>
          have hrx2 : coldRx self2 = true →
              (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := p2cond.resolve_left Bool.noConfusion
          obtain ⟨_, pass, r, cg, hstep, hc, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_cc
            h3 (by rw [p2mss]; exact hwfc.1) hnf2 hrx2
          rcases hstep with hoa | ⟨_, hcs⟩
          · have ho := (TcpLayerTopDataGeneralGoAdvCong.open_ack_hyAcked_step hoa).1
            exact ⟨(by rw [hc, ho]; intro h; cases h), (by rw [hc, ho]; exact p2mss)⟩
          · have ho := hcs.of_hyAcked.1
            exact ⟨(by rw [hc, ho]; intro h; cases h), (by rw [hc, ho]; exact p2mss)⟩
    have htail : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked := by
      have e5 : self5.congestion = self4.congestion ∧ self5.sacked = self4.sacked := by
        cases window_step with
        | take _ _ _ take_ok =>
          have h := TcpLayerTopDataGeneralGoReactCong.take_window_cong take_ok
          exact ⟨h.1, h.2.1⟩
        | keep _ => exact ⟨rfl, rfl⟩
      have e6 : self6.congestion = self5.congestion ∧ self6.sacked = self5.sacked := by
        cases zwp_step with
        | acked _ zwp_ok =>
          have h := TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong zwp_ok
          exact ⟨h.1, h.2.1⟩
        | keep _ => exact ⟨rfl, rfl⟩
      have e7 : self7.congestion = self6.congestion ∧ self7.sacked = self6.sacked := by
        cases idle_step with
        | on _ arm_ok =>
          obtain ⟨_, _, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
          rw [hrun] at arm_ok; rw [← TcpLayerArrive.ok_inj arm_ok]; exact ⟨rfl, rfl⟩
        | off _ => exact ⟨rfl, rfl⟩
      have final := TcpLayerTopDataGeneralGoAdvCong.after_ack_cc after_ok
      exact ⟨final.1.1.trans (e7.1.trans (e6.1.trans e5.1)),
        final.2.trans (e7.2.trans (e6.2.trans e5.2))⟩
    cases recovery_step with
    | keep _ =>
      have : c2.congestion.recovery = self3.congestion.recovery := congrArg congestion.Congestion.recovery htail.1
      rw [hent.1] at this
      exact False.elim (hcong3.1 this.symm)
    | enter _ _ _ _ enter_ok =>
      obtain ⟨row1, dupStep, hsk4, -, -, -, kout⟩ :=
        TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong (by rw [hcong3.2]; exact hwfc.1) enter_ok
      obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
      have hdups1Le : row1.send_cold.sack_dups.val ≤ 1 := by
        cases dupStep with
        | keep _ => rw [hsd3]; decide
        | @bump_inc nextDups _ _ _ _ _ _ hadd hrefresh =>
          obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
            (TcpEffect.enterSackDupRow self3 nextDups)
          have hrow1_eq := TcpLayerArrive.ok_inj (hrefresh.symm.trans hm0)
          have hv : nextDups.val = self3.send_cold.sack_dups.val + (1#u8 : U8).val := by
            have e := UScalar.add_equiv self3.send_cold.sack_dups 1#u8
            rw [hadd] at e; simp only [Result.match.ok] at e; exact e.2.1
          have h0 : self3.send_cold.sack_dups.val = 0 := congrArg UScalar.val hsd3
          have h1v : (1#u8 : U8).val = 1 := rfl
          rw [hrow1_eq]; change nextDups.val ≤ 1; omega
        | @bump_cap _ _ _ _ _ _ hrefresh =>
          obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
            (TcpEffect.enterSackDupRow self3 self3.incarnation.send_cold.sack_dups)
          rw [TcpLayerArrive.ok_inj (hrefresh.symm.trans hm0)]
          change self3.send_cold.sack_dups.val ≤ 1
          rw [hsd3]; decide
      rcases kout with rfl | hsec
      · have : c2.congestion.recovery = self3.congestion.recovery := by
          rw [htail.1, hrow1]
        rw [hent.1] at this
        exact False.elim (hcong3.1 this.symm)
      · obtain ⟨-, -, -, htrig, -⟩ := hsec
        have hnot3 : ¬ 3 ≤ row1.send_cold.sack_dups.val := by omega
        obtain ⟨edge, hedge0, hedgeLt⟩ := htrig.resolve_left hnot3
        have hrsk : row1.sacked = self3.sacked := by rw [hrow1]
        have hrmss : row1.congestion.mss = self3.congestion.mss := by rw [hrow1]
        have hruna : row1.send.una = self3.send.una := by rw [hrow1]
        rw [hrsk, hrmss] at hedge0
        rw [hruna, huna3] at hedgeLt
        exact ⟨edge, by rw [htail.2, hsk4, ← hcong3.2]; exact hedge0, hedgeLt⟩

/-- **RFC 6675 `IsLost(SND.UNA)` after an advancing ACK that takes the SACK entry**
(`advEntered`; any of the six open states). The ACK check ingests the arrival's SACK blocks
against the old SND.UNA and prunes the scoreboard below SEG.ACK (`arrive_ack_with_hold_sack`);
the entry fired on that scoreboard above the new SND.UNA (`adv_entry_row`'s `SackEntryCong`:
`lost_edge` past SEG.ACK). The row's history clause (`hsc`) carried through the ingest
(`ingest_sack_blocks_hist`, the blocks read: `sack_read_added`) and the prune (`histOk_prune`)
reads that edge in the spec's history after the receive (`sackedBlocks_snoc_adv`), and entries
after it that are no arrival and no timeout (`hs`, e.g. an RTT sample and an urgent report)
keep it: `sack_lost_of_edge`. `pc` is the congestion record in force there, with the row's
SMSS. -/
theorem adv_entry_sack_lost (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ds : fictionet_proto_tcp.segment.Summary} {ack : U64} {step : arrive.Step}
    {hs : List (Entry Msg)} {pc : CongestionVars}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hsT : ∀ e ∈ hs, ∀ t, e ≠ .timerExpired t)
    (hsR : ∀ e ∈ hs, ∀ x' m', e = .received x' m' → x'.d.action ≠ .process)
    (hprojH : proj hs = [])
    (hcong : congestionNow (entries inc.log ++ Entry.received x m :: hs) = some pc)
    (hsmss : pc.smss = c.congestion.mss.val) :
    sackAgreed (inc.proto ++ [.received x]) = true ∧
      sackIsLost inc.agreed (entries inc.log ++ Entry.received x m :: hs)
        (UInt32.ofNat ack.val) = true := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := env.flight_le; omega
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
    rw [(hm.snd_sync hft hlt).1]; rfl
  -- the row the SACK check ran on, and its lost edge past SEG.ACK
  obtain ⟨-, -, -, -, -, -, hackmax, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived hntw hiu env.next_lim env.send_shift hgo hlift hadv hle
      env.cold hsum hent
  obtain ⟨edge, hedge, hedgeLt⟩ := adv_entry_lost_edge lwE env.sacked hlim env.cong
    notSynReceived hntw hiu hgo hlift hadv hle env.cold hsum hent
  -- the scoreboard the ACK check leaves: ingested against SND.UNA, pruned below SEG.ACK
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    have := env.flight_le
    rcases System.Platform.numBits_eq with hn | hn <;>
      simp only [UScalarTy.numBits, hn] <;> omega
  obtain ⟨-, -, -, -, -, -, row, sk1, hrs, hru, hrm, hing, -, hpr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack iR iM eR eM lwB lwE c seg sack
      sack_len ack hlift (TcpEffect.AckInside.of_una_le hadv.le hle) env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; omega) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) hlim env.next_lim env.send_shift env.cong env.rtt_valid
      env.rtt_bounded hflight hgo
  -- the blocks read, against the spec's history step
  obtain ⟨hlen, hadd0, hnone0⟩ := TcpLayerTopDataGeneralGoReactCong.sack_read_added lwB lwE hm hft
    hnss hntw hiss hrep hsackArg
  set added : List SackBlock := (if sackAgreed inc.proto then
      x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) with hadded
  have hok0 : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
    ⟨hsc.sack_right hft, hsc.sack_above hft, hsc.sack_hist hft, hsc.sack_crossed hft⟩
  have hing1 : RunsInv lwE sk1 (c.send.una.val + 1) c.send.max.val ∧
      TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val sk1.dropped.val
        (boardOf (lwE.view sk1.rows) sk1.len)
        (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added) := by
    rcases hing with ⟨hg, rfl⟩ | ⟨hg, inspect, learned, c1, hrun, rfl⟩
    · have why : ¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off := by
        cases hsk : c.agreed.sack
        · exact Or.inr rfl
        · rw [hsk] at hg
          left
          intro hpos
          simp [hpos] at hg
      rw [hnone0 why, List.append_nil]
      exact ⟨env.sacked, hok0⟩
    · have on : c.agreed.sack = conn.Sack.On := by
        cases hsk : c.agreed.sack
        · rw [hsk] at hg; simp at hg
        · rfl
      have hinvR : RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val := by
        rw [hrs, hru, hrm]; exact env.sacked
      have hokR : TcpLayerTopRowSackNative.HistOk row.send.una.val row.send.max.val
          row.sacked.dropped.val (boardOf (lwE.view row.sacked.rows) row.sacked.len)
          (sackedBlocksSinceRto inc.agreed (entries inc.log)) := by
        rw [hrs, hru, hrm]; exact hok0
      obtain ⟨-, hinv', hok', -⟩ := TcpLayerTopRowSackNative.ingest_sack_blocks_hist iR iM lwE row c1
        sack sack_len inspect ack hrun hlen hinvR (by rw [hru]; exact hU) (by rw [hru]; exact hlim)
        (by rw [hru, hrm]; exact env.una_le_max) (by rw [hru, hrm]; exact hspan) hokR
      rw [hru, hrm] at hinv' hok'
      rw [hadd0 on] at hok'
      exact ⟨hinv', hok'⟩
  obtain ⟨hinv1, hok1⟩ := hing1
  -- the prune below SEG.ACK (or a board already empty)
  have hprune : RunsInv lwE c2.sacked (ack.val + 1) c.send.max.val ∧
      sk1.dropped.val ≤ c2.sacked.dropped.val ∧
      (∀ q ∈ boardOf (lwE.view c2.sacked.rows) c2.sacked.len, ack.val < q.1 →
        q ∈ boardOf (lwE.view sk1.rows) sk1.len) ∧
      (∀ q ∈ boardOf (lwE.view sk1.rows) sk1.len,
        q ∈ boardOf (lwE.view c2.sacked.rows) c2.sacked.len ∨
          q.2 ≤ ack.val ∨ q.2 ≤ c2.sacked.dropped.val) := by
    rcases hpr hadv with hp | ⟨heq, hz⟩
    · exact runs_prune_board lwE hinv1 (by omega) hp
    · have hb0 : boardOf (lwE.view sk1.rows) sk1.len = [] := by
        simp [TcpLayerSackInv.boardOf, hz]
      rw [heq]
      refine ⟨⟨hinv1.len_le, ?_, fun q hq => by rw [hb0] at hq; cases hq⟩, Nat.le_refl _,
        fun q hq _ => hq, fun q hq => Or.inl hq⟩
      have := hinv1.apart
      rw [hb0] at this ⊢
      exact this
  obtain ⟨hinv2, hdrop, hkeep, hfate⟩ := hprune
  have hok2 := histOk_prune (Nat.le_of_lt hadv) hle hspan hok1 hinv1.apart hdrop hkeep
    (fun q member => (hinv2.within q member).1) hfate
  -- the spec's history after the receive and the entries after it
  have hprojRx : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hsplit : entries inc.log ++ Entry.received x m :: hs =
      (entries inc.log ++ [Entry.received x m]) ++ hs := by simp
  have hprojFull : proj (entries inc.log ++ Entry.received x m :: hs) =
      inc.proto ++ [.received x] := by
    rw [hsplit, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil, hprojRx]
  have hhist : sackedBlocksSinceRto inc.agreed (entries inc.log ++ Entry.received x m :: hs) =
      (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added).filter
        (fun b => lt32 (UInt32.ofNat ack.val) b.right) := by
    rw [hsplit, TcpLayerTopRowSack.sackedBlocks_append _ _ _ hsT hsR]
    exact sackedBlocks_snoc_adv inc.agreed (entries inc.log) x m hact hack env.snd_una
      env.snd_nxt huna'
  have hsAfter := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have hol : outstanding (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: hs)))
      (UInt32.ofNat ack.val) = true := by
    rw [hprojFull]
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ (by rw [hsAfter.1]; exact hiss)
      huna' (by rw [hsAfter.2]; exact env.snd_nxt) hackmax (by have := env.flight_le; omega)
  have hnxt : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: hs))).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [hprojFull, hsAfter.2]; exact env.snd_nxt
  obtain ⟨hsa, hsl⟩ := TcpLayerTopRowSackMerge.sack_lost_of_edge lwE c2.sacked hedge inc.agreed
    (entries inc.log ++ Entry.received x m :: hs) hedgeLt (TcpLayerSackInv.runsInv_mono hinv2 (Nat.le_succ _) (Nat.le_refl _)) hol hnxt hcong hsmss hle
    (by omega) (by rw [hhist]; exact hok2.right) (by rw [hhist]; exact hok2.above)
    (by rw [hhist]; exact hok2.hist)
  rw [hprojFull] at hsa
  exact ⟨hsa, hsl⟩

#print axioms adv_entry_sack_lost


/-! ## The loss reaction of the SACK entry on an advancing ACK -/

section Step

open TcpLayerTopDataGeneralGoReact (ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (burstEs)
open TcpLayerTopDataGeneralGoAdvCong (headEs Neutral Quiet3 headEs_quiet3 lossEpisode_append_neutral
  rtoRecoveryPoint_append_neutral lastCall_append_noUser)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

/-- A congestion record keeps the sender's segment size cap: it is not an event, a user call or
a receive. -/
theorem smssCap_snoc_congestion {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (cv : CongestionVars) :
    smssCap lcfg net a (tr ++ [.congestion t cv]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.congestion t cv]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.congestion t cv]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.congestion t cv]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

/-- Reaction entries keep the fast-retransmit reading of a loss notification. -/
theorem fastRetransmitLoss_append_reactions {M : Type} (a : Agreed) (tr es : List (Entry M))
    (t : Nat) (y : UInt32) (h : ∀ e ∈ es, e.isReaction = true) :
    fastRetransmitLoss a (tr ++ es) t y = fastRetransmitLoss a tr t y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, fastRetransmitLoss_snoc_reaction _ _ _ _ _
      (h e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih (fun e' he' => h e' (List.mem_append_left _ he'))

/-- The loss threshold does not grow when octets are taken off the flight. -/
theorem lossThresholdFor_sub_le (b : Bool) (f d mm : Nat) :
    lossThresholdFor b (f - d) mm ≤ lossThresholdFor b f mm := by
  unfold lossThresholdFor lossThreshold
  split
  · exact max_le_max (Nat.div_le_div_right (Nat.mul_le_mul_left 7 (Nat.sub_le f d))) le_rfl
  · exact max_le_max (Nat.div_le_div_right (Nat.sub_le f d)) le_rfl

/-- **The SACK entry on an advancing ACK justifies its loss reaction** (RFC 6675 sections 5 and
5.1, RFC 6582 section 4.2). The ACK check moves SND.UNA to SEG.ACK and then enters fast recovery
(`advEntered`); the receive's burst carries the congestion record of the values just before the
entry (`recovery_exit`), then the record enters `entryReaction`:
the loss of the octet at the new SND.UNA and the entry's congestion values. The loss evidence is
`IsLost(SND.UNA)` (`adv_entry_sack_lost`); the ACK covers any recovery point, so no loss episode
and no post-RTO recovery point remains; the step's bounds are `SackEntryCong` against the row the
entry ran on (`adv_entry_row`), whose values are exactly the record's, with the repeated-loss cap
when SND.UNA lies in the previous loss window (`adv_prev_loss` outside fast recovery,
`adv_prev_loss_finish` after a full ACK). Any open data state; `hfin` places our FIN, if sent,
at the last octet before SND.MAX. -/
theorem adv_sack_entry_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ds : fictionet_proto_tcp.segment.Summary} {ack : U64} {step : arrive.Step}
    {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hfin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val)
    (hc'una : c'.send.una = ack) (hc'cong : c'.congestion = c2.congestion)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ t) (hxt : x.t ≤ t)
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs t optRtt optUrg
        (c2.recovery_exit.map fun r => (⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩ : CongestionVars))
        false)
      (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t reduced) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfl := env.flight_le
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hm.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl
  -- the ACK check keeps the controller
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c3, selected, liftAck, -, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c seg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨-, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  rw [hlift] at liftAck
  have hack' : ack = ack' := TcpLayerArrive.ok_inj liftAck
  subst hack'
  have inRangeFacts := inside (TcpEffect.AckInside.of_una_le hadv.le hle)
  have alg3 := inRangeFacts.algorithm_kept
  have halg2 : c2.settings.algorithm = c.settings.algorithm := by rw [sameRow]; exact alg3
  -- the row the SACK entry ran on: its values are the burst's congestion record
  obtain ⟨-, hmss2, -, -, -, hcov, hackmax, -, -, hFast, hOpen, -, xr, xuna, xmax, -, xmss, sec,
      xps, xpe, xexit, xset⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived hntw hiu env.next_lim env.send_shift hgo hlift hadv hle
      env.cold hsum hent
  obtain ⟨-, -, -, -, -, s6, -, s8, s9, s10⟩ := sec
  have xalg : xr.settings.algorithm = c.settings.algorithm := by rw [← xset]; exact halg2
  set pcX : CongestionVars :=
    ⟨xr.congestion.cwnd.val, xr.congestion.ssthresh.val, xr.congestion.mss.val⟩ with hpcX
  have hexit : (c2.recovery_exit.map fun r =>
      (⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩ : CongestionVars)) = some pcX := by
    rw [xexit]; rfl
  have hburst : burstEs t optRtt optUrg (some pcX) false =
      headEs t optRtt optUrg ++ [Entry.congestion t pcX] := by
    cases optRtt <;> cases optUrg <;> rfl
  have hsplitRs : TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t reduced =
      Entry.lossDetected t (UInt32.ofNat ack.val) ::
        (optEntry (some (⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val,
          c2.congestion.mss.val⟩ : CongestionVars)) (Entry.congestion t) ++ optCwnd reduced t) := by
    unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction
    rw [hc'una, hc'cong]; rfl
  rw [hexit, hburst, hsplitRs]
  intro offer handed cookie htr hnp
  -- the log after the receive and its burst
  have hTneu : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), Neutral e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
    · rw [List.mem_singleton] at he
      exact (show Quiet3 e from Or.inr (Or.inr ⟨t, pcX, he⟩)).neutral
  have hT1 : (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = (entries inc.log ++ [Entry.received x m]) ++ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)) := by simp
  have hT2 : (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t pcX] := by simp
  have hprojT : proj (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)) = [] := by
    cases optRtt <;> cases optUrg <;> rfl
  have hrxProj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hproj : proj (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = inc.proto ++ [.received x] := by
    rw [hT1, TcpLayerTopDataRfc.proj_append, hprojT, List.append_nil, hrxProj]
  have htime' : ∀ y ∈ (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))), y.time ≤ t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxt
    rcases List.mem_append.mp hy with hy | hy
    · have hH : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)), e.time = t := by
        cases optRtt <;> cases optUrg <;> simp [headEs, optEntry, Entry.time]
      exact (hH y hy).le
    · rw [List.mem_singleton] at hy
      subst hy; simp [Entry.time]
  have hended : ended (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  -- our FIN, if sent, is the last octet before SND.MAX: SEG.ACK below SND.MAX leaves it unacked
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold ourFinAcked
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourFinSeq_snoc_received_open, huna']
    cases hf : c.send.fin with
    | None => rw [(hm.fin_sent_iff hft).2 (Or.inl hf)]
    | Queued => rw [(hm.fin_sent_iff hft).2 (Or.inr hf)]
    | Sent at' =>
      rw [(hm.fin_sent_iff hft).1 at' hf]
      have h1 := hfin at' hf
      exact TcpLayerTopDataGeneralGoAdvCongCc.lt32_ofNat_false _ _ (by omega) (by omega)
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := fun _ => hofa
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    simp only [timeWait, hofa, Bool.and_false, Bool.false_and]
  -- SND.UNA after the receive is outstanding and lost
  have hsAfter := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have hs1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true := by
    rw [hsAfter.1]; exact hiss
  have hs2 : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [hsAfter.2]; exact env.snd_nxt
  have hol : outstanding (sndState inc.agreed (inc.proto ++ [.received x]))
      (UInt32.ofNat ack.val) = true :=
    TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs1 huna' hs2 hackmax (by omega)
  have hcongTr : congestionNow (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = some pcX := by
    rw [hT2]; simp [congestionNow]
  have hsT : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), ∀ t', e ≠ .timerExpired t' := by
    intro e he t' h
    subst h
    rcases hTneu _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  have hsR : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), ∀ x' m', e = .received x' m' → x'.d.action ≠ .process := by
    intro e he x' m' h
    subst h
    rcases hTneu _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  obtain ⟨hsa, hsl⟩ := adv_entry_sack_lost lwB lwE env hm hiu hgo hact hack hlift hadv hle hsum
    hent hsc hrep hsackArg huna' hsT hsR hprojT hcongTr
    (by show xr.congestion.mss.val = c.congestion.mss.val; rw [xmss])
  -- the ACK covers the recovery point: no loss episode, no post-RTO recovery point
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv) (by omega),
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  have hepRx := TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_none_after_ack_cover (m := m) env hm
    hft hestL hnew huna' hcov hle
  have hrtoRx := TcpLayerTopDataGeneralGoAdvCongCc.rtoRecoveryPoint_none_after_ack_cover (m := m)
    env hm hft hestL hnew huna' hcov hle
  have hepTr : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) =
      lossEpisode inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rw [hT1, lossEpisode_append_neutral _ _ _ hTneu]
  have hrtoTr : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = none := by
    rw [hT1, rtoRecoveryPoint_append_neutral _ _ _ hTneu]; exact hrtoRx
  -- an advancing ACK is no fast retransmit
  have hne : (UInt32.ofNat ack.val == UInt32.ofNat c.send.una.val) = false := by
    have h1 := TcpLayerTopDataGeneralGoAdvCongCc.ofNat32_beq _ _ (Nat.le_of_lt hadv)
      (show ack.val - c.send.una.val < 4294967296 by omega)
    rw [decide_eq_false (show ¬ c.send.una.val = ack.val by omega)] at h1
    have hneq : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat ack.val := fun h => by
      rw [h, beq_self_eq_true] at h1; cases h1
    exact beq_eq_false_iff_ne.mpr (Ne.symm hneq)
  have hfrRx : fastRetransmitLoss inc.agreed (entries inc.log ++ [Entry.received x m]) t
      (UInt32.ofNat ack.val) = false := by
    have trigger : lastTrigger (entries inc.log ++ [Entry.received x m]) =
        some ((entries inc.log).length, .received x m) := by
      simpa using lastTrigger_of_getLast
        (List.getLast?_concat (l := entries inc.log) (a := Entry.received x m)) rfl
    unfold fastRetransmitLoss
    rw [trigger]
    dsimp only
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      show proj (entries inc.log) = inc.proto from rfl, env.snd_una, hne, Bool.and_false]
  have hfrTr : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) t (UInt32.ofNat ack.val) = false := by
    rw [hT1, fastRetransmitLoss_append_reactions _ _ _ _ _ (fun e he => by
      rcases hTneu e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)]
    exact hfrRx
  -- the controller and the flight the threshold reads
  have hcub : cubicOn (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm := by
    rw [hT2]
    have h1 : cubicOn ((entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
        [Entry.congestion t pcX]) =
        cubicOn (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) := by
      dsimp only [cubicOn, Settings.read]
      rw [lastCall_append_noUser]
      intro e he t' c0 h
      subst h
      rw [List.mem_singleton] at he
      cases he
    rw [h1, TcpLayerTopDataGeneralGoAdvCongCc.cubicOn_head, hm.settings_sync.2.1]
    cases c.settings.algorithm <;> rfl
  have hflightLog : flightSize inc.agreed (inc.proto ++ [.received x]) =
      c.send.max.val - ack.val := by
    unfold flightSize
    simp only [hs1, ite_true, hs2, huna']
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat hle (by omega)
  have hthr : c2.congestion.ssthresh.val ≤
      lossThresholdFor (cubicOn (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))) (flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))))
        c2.congestion.mss.val := by
    have h := Nat.le_trans s8 (lossThresholdFor_sub_le _ _ _ _)
    rw [xalg, xmax, xuna] at h
    rw [hcub, hproj, hflightLog, s6]
    exact h
  -- the previous loss window, read at the row the entry ran on
  have hprevX : rowPreviousLoss xr (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))) := by
    obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
    by_cases hF : c.congestion.recovery = .Fast
    · have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
        rcases o6.mp hF with h | h
        · exact o7 h
        · exact h
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
      obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
      obtain ⟨hps2, hpe2⟩ := hFast hF
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_finish (m := m) hep e1 e2 (hsaved hF)
        e3 (by rw [xuna]; omega) hnew env.snd_nxt (by rw [xuna]; exact hle)
        (by rw [xuna]; exact huna') hfl (by rw [← xps, hps2, xuna])
        (by rw [← xpe, hpe2, xuna]) hTneu (by rw [procInc_entries]; simp) rfl
    · have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rfl
        | some ep => exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hF
      obtain ⟨hps2, hpe2⟩ := hOpen hF
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss (m := m) o12.1 hep hnew env.snd_nxt
        (by rw [xuna]; exact hadv) (by rw [xuna]; exact hle) (by rw [xuna]; exact huna')
        (by omega) (by rw [← xps, hps2]) (by rw [← xpe, hpe2, xuna]) hTneu
        (by rw [procInc_entries]; simp) rfl
  -- the reaction
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact hla) (by rw [hproj]; exact htw)
    ⟨by rw [hproj]; exact hol, Or.inl ⟨by rw [hproj]; exact hsa, Or.inr hsl⟩,
      fun _ => hrtoTr⟩ ?_ (fun _ => ⟨_, rfl, hthr⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pcX, hcongTr, ?_⟩, ?_, fun pc' hpc' => Or.inl ?_⟩
    · simp only [hfrTr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hthr, Or.inr ?_⟩
      show c2.congestion.cwnd.val ≤ c2.congestion.ssthresh.val + 3 * c2.congestion.mss.val
      omega
    · show c2.congestion.mss.val ≤ _
      rw [TcpLayerTopDataGeneralGo.smssCap_snoc_lossDetected, hT2, smssCap_snoc_congestion,
        show entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg =
          (entries inc.log ++ [Entry.received x m]) ++ headEs t optRtt optUrg by simp,
        TcpLayerTopDataGeneralGoReactInputs.smssCap_append_headEs, hmss2]
      exact hsmssCap
    · have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) ++ [Entry.lossDetected t (UInt32.ofNat ack.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) := by
        unfold congestionNow; simp
      rw [hcnLoss, hcongTr] at hpc'
      obtain rfl := Option.some.inj hpc'
      show c2.congestion.mss.val ≤ xr.congestion.mss.val
      rw [s6]
  · dsimp only
    intro hp
    rcases hp with ⟨hactive, -⟩ | ⟨_, w, hw, hstart, _⟩
    · rw [hepTr, hepRx] at hactive; cases hactive
    have hcap : TcpLayerTopCloseArriveUnaSpec.PrevLossCap xr = true := by
      have hp := hprevX
      unfold rowPreviousLoss at hp
      simp only [procInc_entries,
        show (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))).agreed = inc.agreed from rfl] at hp
      rw [hw] at hp
      obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
      have hlt := hlt0 (by rw [hepTr]; exact hepRx)
      have hle0 : xr.send_cold.prev_loss_start.val ≤ xr.send.una.val := by
        by_contra h
        have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
          (Nat.le_of_lt hspan)
        rw [hstartEq, xuna, hstart] at hfalse
        cases hfalse
      simp [TcpLayerTopCloseArriveUnaSpec.PrevLossCap, hnonzero, hle0, hlt]
    obtain ⟨cs, cw⟩ := s10 hcap
    refine ⟨_, pcX, rfl, hcongTr, ?_, ?_, ?_, hthr⟩
    · show c2.congestion.cwnd.val < xr.congestion.cwnd.val ∨
        xr.congestion.cwnd.val ≤ c2.congestion.mss.val
      rw [s6]
      cases halg : xr.settings.algorithm <;> rw [halg] at cw <;> dsimp only at cw
      · by_cases hsmall : xr.congestion.cwnd.val ≤ xr.congestion.mss.val
        · exact Or.inr hsmall
        · left; omega
      · by_cases hsmall : xr.congestion.cwnd.val ≤ xr.congestion.mss.val
        · exact Or.inr hsmall
        · left
          simp only [show xr.congestion.cwnd.val > xr.congestion.mss.val by omega,
            ↓reduceIte] at cw
          omega
    · show c2.congestion.ssthresh.val < xr.congestion.ssthresh.val ∨
        xr.congestion.ssthresh.val ≤ 2 * c2.congestion.mss.val
      rw [s6]; omega
    · show c2.congestion.cwnd.val ≤ (if cubicOn _ then c2.congestion.ssthresh.val
        else max (xr.congestion.cwnd.val / 2) c2.congestion.mss.val)
      rw [hcub, ← xalg, s6]
      cases halg : xr.settings.algorithm
      · rw [halg] at cw; simpa [TcpLayerTopCloseArriveUnaSpec.isCubic] using cw
      · simpa [TcpLayerTopCloseArriveUnaSpec.isCubic] using s9

#print axioms adv_sack_entry_step

end Step

end TcpLayerTopDataGeneralGoAdvSackStep
