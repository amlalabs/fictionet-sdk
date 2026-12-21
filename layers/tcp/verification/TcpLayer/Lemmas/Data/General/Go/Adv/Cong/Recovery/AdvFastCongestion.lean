import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenRecord
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvanceUnaInnerFast
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.NoPend
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.ArriveAckWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section FastInner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopDataGeneralGoReactCong (RoundKeep ep_round_ack_round ingest_sack_blocks_round)

/-- The advancing ACK in fast recovery, ECN-Echo taken or not (`ece`), for
either controller: after the SACK blocks and `handle_ece` (RFC 3168 section
6.1.2, which keeps SMSS, `recover` and fast recovery, raises neither cwnd nor
ssthresh, and keeps `round_end` or moves it to SND.MAX), `advance_una_inner`
leaves the row of a partial or a full ACK (`advance_una_inner_fast`). The SACK
entry check after it either keeps that row or enters recovery from the
scoreboard; window and timer processing keep the congestion and cold send
state. -/
theorem adv_ack_fast_cases (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val) {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64) :
    ∃ (ece : Bool) (beforeEntry afterEntry : conn.Conn B E),
      (ack.val ≤ c.congestion.recover.val →
        PartialAck c beforeEntry (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)) ∧
      (c.congestion.recover.val < ack.val → FullAck c beforeEntry ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c beforeEntry) ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      ((∃ dups mask, afterEntry = { beforeEntry with
          incarnation := { beforeEntry.incarnation with
            cold_mask := mask,
            send_cold := { beforeEntry.send_cold with sack_dups := dups } } }) ∨
        (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry ece true ns = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      beforeEntry.send.fin = c.send.fin ∧
      ((c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val) →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        beforeEntry.congestion.mss.val ≤ beforeEntry.congestion.ssthresh.val) := by
  have inside : TcpEffect.AckInside c ack := by
    have : TcpEffect.ackLow c ≤ c.send.una.val := TcpEffect.ackLow_le_una c
    exact ⟨by omega, (by omega : ack.val ≤ c.send.max.val)⟩
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at hiu
    exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  cases (TcpEffect.accept_ack_effect iR iM eR eM c seg sack sack_len ack (step, c2)).mp hgo with
  | time_wait _ is_tw => exact False.elim (notTimeWait is_tw)
  | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 _ _ _
      sack_step ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
    have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
        self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
        self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
        (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
        self1.send_cold.ep_partial = c.send_cold.ep_partial ∧ RoundKeep c self1 ∧
        self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧ self1.ecn = c.ecn := by
      cases sack_step with
      | ingest _ _ ingest_ok =>
        have rk := ingest_sack_blocks_round ingest_ok
        obtain ⟨learned', sk, segments, mask, hrun, _, _, _, sound⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            (TcpEffect.acceptAckStart c offered) sack sack_len _ ack hsacked hlim
        rw [hrun] at ingest_ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingest_ok)
        exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, sound.2, rfl, rk,
          rfl, rfl, rfl⟩
      | skip _ =>
        exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcms.2, rfl,
          Or.inl rfl, rfl, rfl, rfl⟩
    obtain ⟨s1Cong, s1Cold, s1Una, s1Max, -, s1State, s1Ecn, s1Cc, s1Rx, s1Part, s1Round, s1Iss,
      s1Fin, s1EcnState⟩ := hself1
    have pre : self2.congestion.recovery = .Fast ∧
        self2.congestion.recover = c.congestion.recover ∧
        self2.congestion.mss = c.congestion.mss ∧
        (self2.congestion.round_end = c.congestion.round_end ∨
          self2.congestion.round_end = c.send.max) ∧
        self2.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
        self2.send_cold = self1.send_cold ∧ self2.send = self1.send ∧
        self2.state = c.state ∧
        (eceBlock = true ∨
          (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) ∧
        self2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        self2.congestion.repair = c.congestion.repair ∧
        (self2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
        ((c.agreed.ecn = .On → c.send.una.val < c.ecn.reduced_until.val) →
          self2.congestion.ssthresh = c.congestion.ssthresh) := by
      cases ece_step with
      | plain _ =>
        refine ⟨by rw [s1Cong]; exact hf, by rw [s1Cong], by rw [s1Cong], Or.inl (by rw [s1Cong]),
          by rw [s1Cong], rfl, rfl, s1State,
          Or.inr (fun hcr => s1Rx (by simpa only [coldRx, s1Ecn] using hcr)),
          by rw [s1Cong], by rw [s1Cong], fun active => by rwa [s1Cc] at active,
          fun _ => congrArg congestion.Congestion.ssthresh s1Cong⟩
      | ece ecn_on _ ece_ok =>
        obtain ⟨frame2, round2, cold2, send2, -, state2, -, -, -⟩ :=
          handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) ece_ok
            (by exact (show CongestionWf self1.congestion self1.cc.cubic by
              rw [s1Cong, s1Cc]; exact hwfc))
        obtain ⟨fm, fr, fy, -, fc, fs, frp⟩ := frame2
        refine ⟨fy.trans (by rw [s1Cong]; exact hf), fr.trans (by rw [s1Cong]),
          fm.trans (by rw [s1Cong]), ?_, fs.trans (by rw [s1Cong]), cold2, send2,
          state2.trans s1State, Or.inl rfl, fc.trans (by rw [s1Cong]), frp.trans (by rw [s1Cong]), ?_, ?_⟩
        · rcases round2 with hr | hr
          · exact Or.inl (hr.trans (by rw [s1Cong]))
          · exact Or.inr (hr.trans s1Max)
        · intro active
          rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch ece_ok with stopped | ⟨kept, _⟩
          · rw [stopped] at active
            cases active
          · rwa [kept, s1Cc] at active
        · intro guard
          have on : c.agreed.ecn = .On := s1Ecn.symm.trans ecn_on
          have firstGuard : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val := by
            change self1.send.una.val < self1.ecn.reduced_until.val
            rw [s1Una, s1EcnState]
            exact guard on
          have same := (TcpLayerSackEcn.handle_ece_rfc iR iM eR eM _ _ ece_ok).1 (Or.inl firstGuard)
          have thresholdEq := congrArg (fun row : conn.Conn B E => row.congestion.ssthresh) same
          have oldThreshold := congrArg congestion.Congestion.ssthresh s1Cong
          exact thresholdEq.trans oldThreshold
    obtain ⟨p2rec, p2recover, p2mss, p2round, p2ss, p2cold, p2send, _, p2rx, p2cwnd, p2repair, epoch2,
      threshold2⟩ := pre
    have hfinAt2 : TcpLayerTopDataGeneralGoAckBuf.finAt self2 =
        TcpLayerTopDataGeneralGoAckBuf.finAt c := by
      unfold TcpLayerTopDataGeneralGoAckBuf.finAt
      rw [show self2.send.fin = c.send.fin from (congrArg conn.Sending.fin p2send).trans s1Fin]
    have htext2 : textStart self2 = textStart c := by
      unfold textStart
      rw [show self2.send.una = c.send.una from (congrArg conn.Sending.una p2send).trans s1Una,
        show self2.send.iss = c.send.iss from (congrArg conn.Sending.iss p2send).trans s1Iss]
    have h3 : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps eceBlock = ok self3 := by
      cases ack_step with
      | advance _ _ adv_ok => exact adv_ok
      | duplicate at_una _ _ _ _ _ =>
        have huna2 : self2.send.una.val = c.send.una.val :=
          (congrArg conn.Sending.una p2send).trans s1Una ▸ rfl
        have : ack.val = c.send.una.val := (congrArg UScalar.val at_una).trans huna2
        omega
      | keep not_advancing _ =>
        have huna2 : self2.send.una.val = c.send.una.val :=
          (congrArg conn.Sending.una p2send).trans s1Una ▸ rfl
        have hmax2 : self2.send.max.val = c.send.max.val :=
          (congrArg conn.Sending.max p2send).trans s1Max ▸ rfl
        rcases not_advancing with h | h
        · change ack.val ≤ self2.send.una.val at h; rw [huna2] at h; omega
        · change self2.send.max.val < ack.val at h; rw [hmax2] at h; omega
    have k2 : ColdKeep c self2 := ColdKeep.trans s1Cold (ColdKeep.of_eq p2cold)
    have hmax2 : self2.send.max = c.send.max := (congrArg conn.Sending.max p2send).trans s1Max
    obtain ⟨hp3, hq3, hr3, epoch3, threshold3⟩ := advance_una_inner_fast (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
      p2rec p2rx (fun _ => by rw [k2.1]; exact hsum)
    have round3 : ack.val ≤ c.congestion.recover.val → RoundKeep c self3 := fun hle' =>
      RoundKeep.trans (RoundKeep.trans s1Round (RoundKeep.of_eq (congrArg (·.ep_seg_sent) p2cold)))
        (hr3 (by rw [p2recover]; exact hle'))
    have part3 : ack.val ≤ c.congestion.recover.val →
        PartialAck c self3 (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c) := by
      intro hle'
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hp3 (by rw [p2recover]; exact hle')
      rw [hfinAt2, htext2] at a10
      rw [p2mss] at a9 a10 a11
      unfold PartialAck
      refine ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, ?_, Nat.le_trans a6 p2ss,
        ColdKeep.trans k2 a7,
        fun h => s1Part.symm.trans ((congrArg (·.ep_partial) p2cold).symm.trans (a8 h)),
        by omega, fun hp => ?_, by omega⟩
      · rcases a5 with h | h
        · rw [h]; exact p2round
        · rw [h]; exact Or.inr hmax2
      · have hb := a10 (p2repair.trans hp)
        split_ifs at hb ⊢ <;> omega
    have full3 : c.congestion.recover.val < ack.val → FullAck c self3 ack := by
      intro hgt
      have hq := hq3 (by rw [p2recover]; exact hgt)
      unfold FullAck at hq ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
      rw [hmax2, k2.1] at a9
      exact ⟨a1, a2.trans p2recover, a3.trans p2mss, a4, a5.trans hmax2, a6, Nat.le_trans a7 p2ss,
        a8, a9, a10.trans k2.1⟩
    have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
    have entryMss : self3.congestion.mss.val ≤ 65535 := by
      by_cases hp : ack.val ≤ c.congestion.recover.val
      · rw [(part3 hp).2.2.1]; exact hwfc.1
      · have hq := full3 (by omega)
        unfold FullAck at hq
        rw [hq.2.2.1]; exact hwfc.1
    have hsd3 : self3.send_cold.sack_dups = 0#u8 := by
      refine advance_una_inner_sack_dups_zero h3 ?_
      cases ece_step <;> [exact Or.inl rfl; exact Or.inr s1Rx]
    have entry : self4.state = self3.state ∧ self4.send = self3.send ∧ self4.sacked = self3.sacked ∧
        ((∃ dups mask, self4 = { self3 with
            incarnation := { self3.incarnation with
              cold_mask := mask,
              send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
        (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM self3 eceBlock true ns = ok self4 ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            self3 self3.sacked self4.congestion)) ∧
        (self4.cc.cubic.epoch_active = true → self3.cc.cubic.epoch_active = true) := by
      have keep (same : self4 = self3) : self4.state = self3.state ∧
          self4.send = self3.send ∧ self4.sacked = self3.sacked ∧
          ((∃ dups mask, self4 = { self3 with
              incarnation := { self3.incarnation with
                cold_mask := mask,
                send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
            (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM self3 eceBlock true ns = ok self4 ∧
              TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
                self3 self3.sacked self4.congestion)) ∧
          (self4.cc.cubic.epoch_active = true → self3.cc.cubic.epoch_active = true) := by
        subst same
        exact ⟨rfl, rfl, rfl, Or.inl ⟨self4.send_cold.sack_dups, self4.cold_mask, rfl⟩, id⟩
      cases recovery_step with
      | enter _ _ _ _ enter_ok =>
        have hadv2 : decide (self2.incarnation.send.una < ack) = true := by
          apply decide_eq_true
          show self2.send.una.val < ack.val
          rw [congrArg conn.Sending.una p2send, s1Una]
          exact hadv
        rw [hadv2] at enter_ok
        obtain ⟨row1, dupStep, sacked, send, _, state, outcome⟩ :=
          TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss enter_ok
        obtain ⟨dups1, mask1, hrow1⟩ := dupStep.exists_shape
        have hdups1Le : row1.send_cold.sack_dups.val ≤ 1 := by
          cases dupStep with
          | keep _ => rw [hsd3]; decide
          | @bump_inc nextDups _ _ _ _ _ _ hadd hrefresh =>
            obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
              (TcpEffect.enterSackDupRow self3 nextDups)
            have hrow1_eq := ok_inj (hrefresh.symm.trans hm0)
            have hv : nextDups.val = self3.send_cold.sack_dups.val + (1#u8 : U8).val := by
              have e := UScalar.add_equiv self3.send_cold.sack_dups 1#u8
              rw [hadd] at e
              simp only [Result.match.ok] at e
              exact e.2.1
            have h0 : self3.send_cold.sack_dups.val = 0 := congrArg UScalar.val hsd3
            have h1v : (1#u8 : U8).val = 1 := rfl
            rw [hrow1_eq]; change nextDups.val ≤ 1; omega
          | @bump_cap _ _ _ _ _ _ hrefresh =>
            obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
              (TcpEffect.enterSackDupRow self3 self3.incarnation.send_cold.sack_dups)
            rw [ok_inj (hrefresh.symm.trans hm0)]
            change self3.send_cold.sack_dups.val ≤ 1
            rw [hsd3]; decide
        rcases outcome with same | ⟨sec1, ep1⟩
        · rw [same, hrow1]
          exact ⟨rfl, rfl, rfl, Or.inl ⟨dups1, mask1, rfl⟩, id⟩
        · have secSelf3 : TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked self4.congestion := by
            obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := sec1
            have hnot3 : ¬ 3 ≤ row1.send_cold.sack_dups.val := by omega
            have hedge := s4.resolve_left hnot3
            rw [hrow1] at s1 s2 s3 hedge s6 s7 s8 s10
            exact ⟨s1, s2, s3, Or.inr hedge, s5, s6, s7, s8, s9, s10⟩
          refine ⟨state, send, sacked, Or.inr ⟨newSack, enter_ok, secSelf3⟩, ?_⟩
          intro active
          rcases ep1 with stopped | ⟨_, cc⟩
          · rw [stopped] at active; cases active
          · rwa [cc] at active
      | keep _ => exact keep rfl
    have hrest : CcKeep self4 c2 ∧ c2.sacked = self4.sacked ∧ c2.cc = self4.cc := by
      have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked ∧ self5.cc = self4.cc := by
        cases window_step with
        | take _ _ _ take_ok =>
          have frame := take_window_cc take_ok
          have controller := take_window_cubic take_ok
          exact ⟨frame,
            (TcpLayerTopDataGeneralGoReactCong.take_window_cong take_ok).2.1, controller⟩
        | keep _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      have e6 : CcKeep self5 self6 ∧ self6.sacked = self5.sacked ∧ self6.cc = self5.cc := by
        cases zwp_step with
        | acked _ zwp_ok =>
          exact ⟨zwp_acked_cc zwp_ok, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong zwp_ok).2.1,
            zwp_acked_cubic zwp_ok⟩
        | keep _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      have e7 : CcKeep self6 self7 ∧ self7.state = self6.state ∧ self7.sacked = self6.sacked ∧
          self7.cc = self6.cc := by
        cases idle_step with
        | on _ arm_ok =>
          obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
          rw [hrun] at arm_ok
          rw [← ok_inj arm_ok]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        | off _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      have final := after_ack_cc after_ok
      exact ⟨((e5.1.trans e6.1).trans e7.1).trans final.1,
        final.2.trans (e7.2.2.1.trans (e6.2.1.trans e5.2.1)),
        (after_ack_cubic after_ok).trans (e7.2.2.2.trans (e6.2.2.trans e5.2.2))⟩
    exact ⟨eceBlock, self3, self4, part3, full3, round3, advanceFrame.2.2,
      (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
        hmax2,
      entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1,
      fun active => epoch2 (epoch3 (entry.2.2.2.2 (by simpa only [hrest.2.2] using active))),
      (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.1.trans ((congrArg conn.Sending.fin p2send).trans s1Fin),
      fun guard old => threshold3 (by rw [p2mss, threshold2 guard]; exact old)⟩

#print axioms adv_ack_fast_cases

/-- The advancing ACK in fast recovery, given that the ACK check enters fast
recovery from the SACK scoreboard only on a partial ACK (`quiet`; the SACK
entry after a full ACK is not read here): the row a partial or full ACK
leaves. A partial ACK never takes the SACK entry, since the row is still in
fast recovery. -/
theorem adv_fast_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hf : c.congestion.recovery = .Fast) (hcms : ColdMaskSound c)
    (hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val) :
    (ack.val ≤ c.congestion.recover.val →
        PartialAck c c2 (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)) ∧
      (c.congestion.recover.val < ack.val → FullAck c c2 ack) ∧
      (ack.val ≤ c.congestion.recover.val → RoundKeep c c2) := by
  obtain ⟨ece, before, after, part, full, round, -, -, -, -, tail, branch, _⟩ :=
    adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
      hiu hgo hlift hadv hle hf hcms hsum
  rcases branch with ⟨dups, mask, same⟩ | ⟨_, -, entered⟩
  · exact ⟨fun h => PartialAck.cc_right (by rw [same]; exact part h) tail,
      fun h => FullAck.cc_right (by rw [same]; exact full h) tail,
      fun h => RoundKeep.trans (round h)
        (RoundKeep.of_eq ((congrArg (·.ep_seg_sent) tail.2.1).trans (by rw [same])))⟩
  · have hfast2 : c2.congestion.recovery = .Fast :=
      (congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1
    refine ⟨fun h => ?_, fun h => absurd (quiet hfast2) (by omega), fun h => ?_⟩
    rotate_left
    · have hb := (part h).1
      rw [entered.1] at hb
      cases hb
    have hb := (part h).1
    rw [entered.1] at hb
    cases hb

#print axioms adv_fast_congestion

end FastInner

section FastCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `cong_sync` of the processed row after a partial ACK in fast recovery
(RFC 6582 section 3.2 step 3: "If this ACK does *not* acknowledge all of the
data up to and including recover, then this is a partial ACK"; RFC 6675
section 5): the log keeps the loss episode (the ACK does not reach its
`recover` point), the row stays in fast recovery with `recover`, the loss
flight and the round budget kept. `hround`: the round's send count kept or
the round ended (`ep_round_check` in the SACK blocks or `ep_round_ack`); the
ACK of new data ends every round of the log (`roundEnds`), so either way the
round conjuncts hold. `hprevL`: the final row's previous loss window. -/
theorem adv_cong_sync_partial
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hf : c.congestion.recovery = .Fast)
    {bytes : Nat} (hpart : PartialAck c c' bytes)
    (hround : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      c'.send_cold.ep_seg_sent = 0#u64)
    (huna : c.send.una.val < c'.send.una.val)
    (hunarec : c'.send.una.val ≤ c.congestion.recover.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ := adv_head_observers inc x m t optRtt optUrg
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  obtain ⟨q1, q2, q3, q4, q5, -, q7, -⟩ := hpart
  obtain ⟨hlf, hbud, hlastSeq, -, -, -⟩ := q7
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, o7, o8, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed tr).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
  -- the ACK does not reach `recover`: the episode runs on
  have hcov : le32 ep.recover (sndState inc.agreed (proj tr ++ [.received x])).una = false := by
    rw [e1, show proj tr = inc.proto from rfl, huna']
    exact le32_ofNat_of_lt _ _ (by omega) (by omega)
  have hloss1 : lossEpisode inc.agreed (tr ++ [.received x m]) = lossEpisode inc.agreed tr := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
    dsimp only
    rw [hep]
    dsimp only
    simp only [hcov, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hlossE : lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = lossEpisode inc.agreed tr := hlossE0.trans hloss1
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmss' : c'.congestion.mss = c.congestion.mss := q3
  have hget_old : ∀ {i : Nat} {e : Entry Msg},
      ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[i]? = some e →
      (∀ s n, e ≠ .sent s n) ∨ (i < tr.length ∧ tr[i]? = some e) := by
    intro i e hget
    by_cases hi : i < tr.length
    · right
      rw [List.append_assoc, List.getElem?_append_left hi] at hget
      exact ⟨hi, hget⟩
    · left
      rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
        tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp] at hget
      rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
      · rw [get_at_arrival] at hget
        obtain rfl := Option.some.inj hget.symm
        intro s n h; cases h
      · rw [get_after_arrival] at hget
        rcases hq3 _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          (intro s n h'; rw [h] at h'; cases h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hmss']; exact o2
  · rw [hagreed, hmss', hends]; exact o3
  · rw [hdupE, q4]; exact Iff.rfl
  · intro _; rw [hdupE, q4]; rfl
  · rw [hrecE, hlossE, hep]; simp [q1]
  · rw [hrecE]; intro h; cases h
  · rw [hlossE, hep]
    intro ep' hep'
    obtain rfl := Option.some.inj hep'
    rw [q2, hlf, hmax, hbud, hlastSeq]
    have hrest : ∀ e ∈ hs ++ [Entry.congestion t cv], ∀ s n, e ≠ Entry.sent s n := by
      intro e he s n h
      rcases hq3 e he with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
    have hsent' : c'.send_cold.ep_seg_sent.val = c.send_cold.ep_seg_sent.val ∨
        c'.send_cold.ep_seg_sent.val = 0 := by
      rcases hround with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)
    rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp]
    exact ⟨e1, e2, by omega, e4, e5,
      round_part_at_arrival hrest hact hack (Or.inr hnew) e6 rfl hsent'⟩
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [hrtoE0]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, q2, hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · omega
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hrp'; cases hrp'
      | some rp =>
        rw [hr] at hrp'
        dsimp only at hrp'
        split at hrp'
        · cases hrp'
        · obtain rfl := Option.some.inj hrp'
          exact o9.2 rp hr
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · obtain ⟨-, avoid, -⟩ := o12
    refine ⟨hprevL, ?_, ?_⟩
    · -- the congestion-avoidance history: an ACK in a loss episode grows nothing counted
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) q5 avoid hi' hget' hss (by omega) (by rw [← hmax]; exact hy2) hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history: the ACK repairs nothing, and the episode runs
      refine rowRepairHistory_in_episode (Entry.received x m :: (hs ++ [Entry.congestion t cv]))
        (by rw [hent, htr]; simp) hagr hepS ?_
      intro j x' m' hj
      match j with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [Nat.add_zero, List.take_left' rfl]
        have hep' : (lossEpisode inc.agreed (entries inc.log)).1 = some ep := hep
        have hcov' : le32 ep.recover
            (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = false := hcov
        unfold repairs
        rw [hep']
        dsimp only
        rw [hcov', Bool.false_and]
      | j + 1 =>
        rw [List.getElem?_cons_succ] at hj
        rcases hq3 _ (List.mem_of_getElem? hj) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms adv_cong_sync_partial

end FastCongSync

section FastReaction

open TcpProtoSpec
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`AdvReactionOk` for an ACK that advances SND.UNA to `ack` in fast
recovery**, for any state with a 4-tuple outside SYN-SENT and TIME-WAIT, with
the congestion record of the state `nw` the receive leaves and no window cut.
`hfull`: past `recover` cwnd is ssthresh (RFC 6582 section 3.2 step 3,
`FullAck`); `hpart`: at or below it cwnd grows by at most SMSS and without
SACK is deflated by the octets acknowledged (`PartialAck` with
`ackedText_eq_before_max`). `hrtt` and `honce` are the RTT witness and the
RTT obligation of a once-sent segment, as `AdvReactionRest` has them. -/
theorem adv_reaction_ok_fast {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion} {ack : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hns : c.state ≠ .SynSent) (hnt : c.state ≠ .TimeWait)
    (hestL : established inc.agreed inc.proto = true)
    (hf : c.congestion.recovery = .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (hadv : c.send.una.val < ack) (hack : ack ≤ c.send.max.val)
    (hms : nw.mss = c.congestion.mss) (hss : nw.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hfull : c.congestion.recover.val < ack → nw.cwnd = nw.ssthresh)
    (hpart : ack ≤ c.congestion.recover.val →
      nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.repair = .Partial →
        nw.cwnd.val ≤ c.congestion.cwnd.val - (ack - c.send.una.val) +
          (if c.congestion.mss.val ≤ ack - c.send.una.val then c.congestion.mss.val else 0)))
    (hrtt : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk lcfg net inc.agreed (entries inc.log) x m optRtt optUrg
      (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false (inc.own.any Ev.isRebuilt) := by
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, o6, o7, o8, -⟩ := hm.cong_sync hft hestL
  set tr := entries inc.log with htr
  have hproj : proj tr = inc.proto := rfl
  have hepS : (lossEpisode inc.agreed tr).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, e3, e4, -⟩ := o8 ep hep
  -- the ACK repairs the episode exactly when it passes `recover`
  have hrep : repairs inc.agreed tr x = decide (c.congestion.recover.val < ack) := by
    unfold repairs
    rw [hep]
    dsimp only
    rw [hproj, hnew, e1, huna']
    by_cases hc : c.congestion.recover.val < ack
    · rw [le32_ofNat_of_le (c.congestion.recover.val + 1) ack (by omega) (by omega)]
      simp [hc]
    · rw [le32_ofNat_of_lt (c.congestion.recover.val + 1) ack (by omega) (by omega)]
      simp [hc]
  have hacked : ((sndState inc.agreed (proj tr ++ [.received x])).una -
      (sndState inc.agreed (proj tr)).una).toNat = ack - c.send.una.val := by
    rw [hproj, huna', hU]
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv) (by omega)
  have hnow3 : congestionNow (tr ++ Entry.received x m :: headEs x.t optRtt optUrg) = some pc := by
    rw [congestionNow_head]; exact hpc
  -- the record: `CongestionStepOk`'s loss-episode branch
  have hstep : CongestionStepOk inc.agreed (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)
      (some pc) ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
    refine TcpLayerTopDataProcTail.congestionStepOk_of_fast_ack (headEs_react x.t optRtt optUrg)
      (headEs_noCong x.t optRtt optUrg) (by rw [hproj]; exact hnew) hepS
      (show nw.ssthresh.val ≤ pc.ssthresh by rw [hpss]; exact hss) ?_
    rw [hrep, hacked]
    by_cases hc : c.congestion.recover.val < ack
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
      show nw.cwnd.val ≤ nw.ssthresh.val
      rw [hfull hc]
    · simp only [decide_eq_true_eq, hc, ↓reduceIte]
      obtain ⟨b1, b2⟩ := hpart (by omega)
      split
      · show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
        rw [hpcw, hms]; exact b1
      · rename_i hsack
        have hpartial : c.congestion.repair = .Partial := by
          cases hr : c.congestion.repair with
          | Partial => rfl
          | Sack => exact absurd (hm.sack_agreed_of_repair hft hns hnt hestL hr) hsack
        show nw.cwnd.val ≤ pc.cwnd - (ack - c.send.una.val) +
          (if nw.mss.val ≤ ack - c.send.una.val then nw.mss.val else 0)
        rw [hpcw, hms]; exact b2 hpartial
  have hrecord : CongestionRecordOk lcfg net inc.agreed
      (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
    refine ⟨by rw [hnow3]; exact hstep, by show nw.mss.val ≤ _; rw [hms]; exact hcap, ?_⟩
    intro pc1 hpc1
    rw [hnow3] at hpc1
    obtain rfl := Option.some.inj hpc1
    left
    show nw.mss.val ≤ pc.smss
    rw [hms, hpsm]
  refine ⟨adv_ca_acked hm hft hestL hU hN hle (by omega),
    adv_repair_acked hm hft hestL hU hN hle (by omega), hrtt, fun cv hc => ?_,
    fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨hrecord, adv_record_ca_fast hm hft hestL hepS hU hN hle (by omega), ?_, ?_⟩
    · -- the bound after a repair: no repair of the old log is free of loss since
      intro i x0 m0 hi hgi hrepi hend _ hprem pc0 _
      exfalso
      have hgi' : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i]? =
          some (.received x0 m0) := hgi
      have hrepi' : repairs inc.agreed
          ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg).take i) x0 = true := hrepi
      have hend' : reactionEnd (tr ++ Entry.received x m :: headEs x.t optRtt optUrg) i <
          (tr ++ Entry.received x m :: headEs x.t optRtt optUrg).length := hend
      rcases Nat.lt_trichotomy i tr.length with h | h | h
      · obtain ⟨k, t, y, hik, hkL, hk⟩ := fast_repair_then_loss inc.agreed tr x m _ hepS h hgi'
          hrepi'
        exact (hprem k hik (by simp only [List.length_append, List.length_cons]; omega) _ hk).elim
      · subst h
        rw [TcpLayerTopDataProcNoPend.reactionEnd_at_head_of_all_react
          (headEs_react x.t optRtt optUrg)] at hend'
        simp only [List.length_append, List.length_cons] at hend'
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = tr.length + 1 + k := ⟨i - tr.length - 1, by omega⟩
        rw [get_after_arrival] at hgi'
        rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgi')).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · -- the growth after a repair: the same
      intro i j s n x0 m0 hi hgi hrepi i' hii' hi'j hj hgi_s _ x' m' _ _ _ hprem
      exfalso
      have hgi' : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i]? =
          some (.received x0 m0) := hgi
      have hrepi' : repairs inc.agreed
          ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg).take i) x0 = true := hrepi
      have hgs : (tr ++ Entry.received x m :: headEs x.t optRtt optUrg)[i']? =
          some (.sent s n) := hgi_s
      have hi'L : i' < tr.length := by
        rcases Nat.lt_trichotomy i' tr.length with h | h | h
        · exact h
        · exfalso
          subst h
          rw [get_at_arrival] at hgs
          cases hgs
        · exfalso
          obtain ⟨k, rfl⟩ : ∃ k, i' = tr.length + 1 + k := ⟨i' - tr.length - 1, by omega⟩
          rw [get_after_arrival] at hgs
          rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgs)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      obtain ⟨k, t, y, hik, hkL, hk⟩ := fast_repair_then_loss inc.agreed tr x m _ hepS
        (by omega) hgi' hrepi'
      exact (hprem k hik (by simp only [List.length_append, List.length_cons]; omega) _ hk).elim
  · rw [hrep] at h
    exact ⟨_, rfl, show nw.cwnd.val ≤ nw.ssthresh.val by rw [hfull (of_decide_eq_true h)]⟩

#print axioms adv_reaction_ok_fast

end FastReaction
end TcpLayerTopDataGeneralGoAdvCongCc
