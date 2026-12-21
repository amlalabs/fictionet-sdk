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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedRxCut

open TcpLayerTopStreamClosedRxCutBase (cutCwnd handle_ece_cut_cong)

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopCloseArriveUnaSpec (PrevLossCap isCubic)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`duplicate` under ECN-Echo raises neither cwnd (beyond max(cwnd, SMSS)) nor ssthresh** and
keeps SMSS (`arrive.rs` `duplicate`: under `ece_block` the new cwnd and ssthresh are the minimum
with the old, the successive-loss cap reads the old cwnd, the fast-recovery entry caps cwnd at
ssthresh + 3 SMSS and SACK recovery only lowers cwnd). -/
theorem duplicate_ece_le {c d : conn.Conn B E} {window : U16} {newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM c window true newSack = ok d) :
    d.congestion.mss = c.congestion.mss ∧
      d.congestion.cwnd.val ≤ max c.congestion.cwnd.val c.congestion.mss.val ∧
      d.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨r, fast⟩, hrf, h⟩ := bind_ok_inv h
  have hr : r = c.incarnation.congestion.recovery := by
    cases hk : c.incarnation.congestion.recovery <;> rw [hk] at hrf <;>
      exact (Prod.mk.inj (ok_inj hrf)).1.symm
  subst hr
  simp only [uncurry_apply_pair] at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have s1 : self1.congestion = c.congestion := by
    split at h1
    · obtain ⟨cnt, hd⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ _ _ h1
      rw [hd]
    · rw [← ok_inj h1]
  have hmss1 : self1.congestion.mss.val ≤ 65535 := by rw [s1]; exact hmss
  split at h
  · -- the ACK window moved: SACK recovery in fast recovery lowers cwnd only
    obtain ⟨⟨r1, b⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨hc, hle, -⟩ := TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion h
      refine ⟨by rw [hc]; exact congrArg (·.mss) s1, ?_, by rw [hc]; exact (congrArg (·.ssthresh.val) s1).le⟩
      refine hle.trans ?_
      change self1.congestion.cwnd.val ≤ _
      rw [s1]; exact Nat.le_max_left _ _
    · rw [← ok_inj h]
      exact ⟨congrArg (·.mss) s1, by
        change self1.congestion.cwnd.val ≤ _; rw [s1]; exact Nat.le_max_left _ _,
        (congrArg (·.ssthresh.val) s1).le⟩
  · obtain ⟨flight, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r1, wasFast⟩, hrw, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨sc, lossFlight⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨cg, c1, resend⟩, hcg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    obtain ⟨self2, h2, h⟩ := bind_ok_inv h
    obtain ⟨b, -, h⟩ := bind_ok_inv h
    obtain ⟨self3, h3, hT⟩ := bind_ok_inv h
    have hr1 : r1 = self1.incarnation.congestion.recovery := by
      cases hk : self1.incarnation.congestion.recovery <;> rw [hk] at hrw <;>
        exact (Prod.mk.inj (ok_inj hrw)).1.symm
    subst hr1
    -- the duplicate-ACK step keeps SMSS
    have cgmss : cg.mss = self1.congestion.mss := by
      cases algorithm : self1.settings.algorithm <;> rw [algorithm] at hcg
      · obtain ⟨c', res, run, mss', -⟩ := TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
          { self1.incarnation.congestion with recovery := self1.incarnation.congestion.recovery }
          lossFlight self1.incarnation.send.una self1.incarnation.send.max hmss1
        rw [run, bind_ok] at hcg
        simp only [uncurry_apply_pair] at hcg
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hcg)
        exact mss'
      · obtain ⟨c', cb', res, run, mss', -⟩ := TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
          { self1.incarnation.congestion with recovery := self1.incarnation.congestion.recovery }
          self1.incarnation.cc.cubic lossFlight self1.incarnation.send.una self1.incarnation.send.max hmss1
        rw [run, bind_ok] at hcg
        simp only [uncurry_apply_pair] at hcg
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hcg)
        exact mss'
    -- under ECN-Echo the minimum with the old values
    have c2f : c2.mss = c.congestion.mss ∧ c2.cwnd.val ≤ c.congestion.cwnd.val ∧
        c2.ssthresh.val ≤ c.congestion.ssthresh.val := by
      simp only [↓reduceIte] at hc2
      obtain ⟨i, iRun, hc2⟩ := bind_ok_inv hc2
      obtain ⟨i1, i1Run, hc2⟩ := bind_ok_inv hc2
      obtain rfl := (ok_inj hc2).symm
      refine ⟨cgmss.trans (congrArg (·.mss) s1), ?_, ?_⟩
      · change i.val ≤ _
        rw [TcpEffect.min64_val iRun, ← s1]; exact Nat.min_le_right _ _
      · change i1.val ≤ _
        rw [TcpEffect.min64_val i1Run, ← s1]; exact Nat.min_le_right _ _
    have s2c : self2.congestion = c2 := by
      split at h2
      · rewrite [conn.Conn.end_limited_credit_eq] at h2
        rw [← ok_inj h2]
      · obtain ⟨_, _, h2⟩ := bind_ok_inv h2
        obtain ⟨_, _, h2⟩ := bind_ok_inv h2
        obtain ⟨_, _, h2⟩ := bind_ok_inv h2
        rw [← ok_inj h2]
    have s3 : self3.congestion.mss = c.congestion.mss ∧
        self3.congestion.cwnd.val ≤ max c.congestion.cwnd.val c.congestion.mss.val ∧
        self3.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
      split at h3
      · obtain ⟨self4, h4, h3⟩ := bind_ok_inv h3
        have c4 : self4.congestion = self2.congestion := by
          rewrite [conn.Conn.clear_limited_transmit_eq] at h4
          simp only [lift, bind_ok] at h4
          split at h4 <;> rw [← ok_inj h4]
        obtain ⟨self5, h5, h3⟩ := bind_ok_inv h3
        have c5 : self5.congestion = self4.congestion := by
          split at h5
          · rw [← ok_inj h5]
          · have h5' := TcpLayerTopDataGeneralGoSameAckFields.init_recovery_budget_congestion h5
            exact h5'
        obtain ⟨self6, h6, h3⟩ := bind_ok_inv h3
        have c6 : self6.congestion.mss = self5.congestion.mss ∧
            self6.congestion.ssthresh.val ≤ self5.congestion.ssthresh.val ∧
            self6.congestion.cwnd.val ≤ max self5.congestion.cwnd.val
              (max self1.congestion.cwnd.val self5.congestion.mss.val) := by
          split at h6
          · rw [← ok_inj h6]; exact ⟨rfl, le_rfl, Nat.le_max_left _ _⟩
          · obtain ⟨m6, s6⟩ := cap_successive_loss_le h6
            exact ⟨m6, s6, cap_successive_loss_cwnd h6⟩
        obtain ⟨self7, h7, h3⟩ := bind_ok_inv h3
        have c7 : self7.congestion.mss = self6.congestion.mss ∧
            self7.congestion.ssthresh = self6.congestion.ssthresh ∧
            self7.congestion.cwnd.val ≤ self6.congestion.cwnd.val := by
          simp only [↓reduceIte] at h7
          obtain ⟨_, _, h7⟩ := bind_ok_inv h7
          obtain ⟨_, _, h7⟩ := bind_ok_inv h7
          obtain ⟨i2, i2Run, h7⟩ := bind_ok_inv h7
          rw [← ok_inj h7]
          refine ⟨rfl, rfl, ?_⟩
          change i2.val ≤ _
          rw [TcpEffect.min64_val i2Run]; exact Nat.min_le_left _ _
        obtain ⟨⟨e, b1⟩, -, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair] at h3
        obtain ⟨⟨s', es⟩, -, h3⟩ := bind_ok_inv h3
        simp only [uncurry_apply_pair] at h3
        have c8 : self3.congestion = self7.congestion := by
          have h8 := TcpLayerTopDataGeneralGoSameAckFields.refresh_cold_mask_congestion h3
          exact h8
        rw [s2c] at c4
        rw [c4] at c5
        rw [c5] at c6
        rw [c8]
        have hc1 : self1.congestion.cwnd.val = c.congestion.cwnd.val := by rw [s1]
        obtain ⟨m6, ss6, cw6⟩ := c6
        obtain ⟨m7, ss7, cw7⟩ := c7
        obtain ⟨m2, cw2, ss2⟩ := c2f
        refine ⟨m7.trans (m6.trans m2), ?_, ?_⟩
        · rw [hc1, m2] at cw6
          omega
        · rw [ss7]; omega
      · rw [← ok_inj h3, s2c]
        exact ⟨c2f.1, c2f.2.1.trans (Nat.le_max_left _ _), c2f.2.2⟩
    obtain ⟨⟨r2, b1⟩, -, hT⟩ := bind_ok_inv hT
    obtain ⟨⟨r3, b2⟩, -, hT⟩ := bind_ok_inv hT
    simp only [uncurry_apply_pair] at hT
    split at hT
    · obtain ⟨hc, hle, -⟩ := TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion hT
      refine ⟨by rw [hc]; exact s3.1, hle.trans s3.2.1, by rw [hc]; exact s3.2.2⟩
    · rw [← ok_inj hT]; exact s3

#print axioms duplicate_ece_le

/-- **The ACK check of a same-ACK ECN-Echo cut leaves its congestion record within the cut**
(RFC 3168 section 6.1.2): `handle_ece` cuts (`handle_ece_cut_cong`); `duplicate` under
ECN-Echo (`duplicate_ece_le`) and the SACK entry under ECN-Echo (`enter_sack_recovery_ece_le`)
take the minimum with the values before them. Read from the translated `arrive_ack_with`
(`same_ack_ecn_walk`). -/
theorem same_ack_cut_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c seg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.cwnd.val ≤ cutCwnd c.settings.algorithm c.congestion.cwnd.val
        (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
      c2.congestion.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
        (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, -, e1cong, e1una, e1max, e1fin, -, -, ⟨-, e1iss⟩,
      hecev, hcall, -, -, -, -, -, -, -, hdup0, hnodup0, -, -, -, e1cc, e1set, hcc⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE hsacked hlim hwf hopen hgo hlift hle
  have hece : ece = true := hecev.symm.trans hcut.1
  subst hece
  have hmss : c.congestion.mss.val ≤ 65535 := hwf.1
  -- the cut
  have hguard := hcut.2
  unfold TcpLayerTopDataGeneralGoSameAckFields.eceGuard at hguard
  simp only [not_or, Nat.not_lt] at hguard
  obtain ⟨hne, hru, hend⟩ := hguard
  have hwf1 : TcpLayerTopInv.CongestionWf s1.congestion s1.cc.cubic := by
    rw [e1cong, e1cc]; exact hwf
  obtain ⟨m2, cw2, ss2⟩ := handle_ece_cut_cong hwf1 (hcall rfl)
    (by rw [e1una, e1iss]; exact hne) (by rw [e1ecn, e1una]; exact hru)
    (by rw [e1ecn, TcpLayerTier1.eceDataEnd_congr e1fin e1max]; omega)
  rw [e1set, e1cong, e1una, e1max] at cw2 ss2
  rw [e1cong] at m2
  -- `duplicate`, when it runs
  have s3f : s3.congestion.mss = c.congestion.mss ∧
      s3.congestion.cwnd.val ≤ max s2.congestion.cwnd.val c.congestion.mss.val ∧
      s3.congestion.ssthresh.val ≤ s2.congestion.ssthresh.val := by
    by_cases hd : a = c.send.una ∧ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)
    · obtain ⟨d1, d2, d3⟩ := duplicate_ece_le (by rw [m2]; exact hmss) (hdup0 hd.1 hd.2)
      exact ⟨d1.trans m2, by rw [← m2]; exact d2, d3⟩
    · rw [hnodup0 (fun ha hb => hd ⟨ha, hb⟩)]
      exact ⟨m2, Nat.le_max_left _ _, le_rfl⟩
  have hcut_ge : c.congestion.mss.val ≤ cutCwnd c.settings.algorithm c.congestion.cwnd.val
      (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
    unfold cutCwnd; split <;> exact Nat.le_max_right _ _
  -- the SACK entry, when it runs
  rcases hcc with hk | ⟨e, ended, ns, d, hrun, he, hc2⟩
  · rw [hk]
    exact ⟨s3f.1, by have := s3f.2.1; omega, s3f.2.2.trans ss2⟩
  · subst he
    obtain ⟨n1, n2, n3⟩ := enter_sack_recovery_ece_le (by rw [s3f.1]; exact hmss) hrun
    rw [hc2]
    exact ⟨n1.trans s3f.1, by have := s3f.2.1; omega, n3.trans (s3f.2.2.trans ss2)⟩

#print axioms same_ack_cut_cong

/-- **A same ACK without a cut lowers cwnd only in SACK fast recovery** (RFC 5681 section 3.2
step 5 inflates; RFC 6675 section 5 step C lets SACK recovery lower it; `handle_ece` inside its
guard changes nothing): outside the third duplicate ACK and with the recovery state kept, cwnd
after the ACK check is at least cwnd before, or the row was in SACK fast recovery. Read from the
translated `arrive_ack_with` (`same_ack_ecn_walk`, `duplicate_window_changed_frame`,
`duplicate_quiet_same_window`). -/
theorem same_ack_quiet_cwnd_ge (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c seg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnofirst : a = c.send.una → seg.text = 0#usize → ((seg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c seg.window)
    (hlw : c.congestion.cwnd.val ≤ 1073725440) :
    c.congestion.cwnd.val ≤ c2.congestion.cwnd.val ∨
      (c.congestion.repair = .Sack ∧ c.congestion.recovery = .Fast) := by
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, -, e1cong, e1una, e1max, e1fin, -, -, ⟨-, e1iss⟩,
      hecev, hcall, hskip, -, s2una, -, s2has, s2last, -, hdup0, hnodup0, -, -, -, -, -, hcc⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE hsacked hlim hwf hopen hgo hlift hle
  have hmss : c.congestion.mss.val ≤ 65535 := hwf.1
  have s2c : s2.congestion = c.congestion :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece_cong e1ecn e1cong e1una e1max e1fin
      e1iss hecev hcall hskip hnc
  -- `duplicate`, when it runs, lowers cwnd only in SACK fast recovery
  have s3f : c.congestion.cwnd.val ≤ s3.congestion.cwnd.val ∨
      (c.congestion.repair = .Sack ∧ c.congestion.recovery = .Fast) := by
    by_cases hd : a = c.send.una ∧ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)
    · have run := hdup0 hd.1 hd.2
      have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [s2c]; exact hmss
      by_cases heard : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = seg.window
      · have hguard : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una := by
          intro g
          rw [s2c, s2una] at g
          exact hnofirst hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
            ⟨(s2has.symm.trans heard.1 :), (s2last.symm.trans heard.2 :), g⟩
        obtain ⟨-, -, -, -, low, -⟩ :=
          TcpLayerTopDataGeneralGoReactCong.duplicate_quiet_same_window hmss2 heard.1 heard.2 hguard
            run
        rw [s2c] at low
        by_cases hlt : s3.congestion.cwnd.val < c.congestion.cwnd.val
        · obtain ⟨hf, hs⟩ := low (by omega)
          exact Or.inr ⟨hs, hf⟩
        · exact Or.inl (Nat.le_of_not_lt hlt)
      · have moved : s2.incarnation.has_rx_ack_window = false ∨
            s2.incarnation.last_rx_ack_window ≠ seg.window := by
          cases hh : s2.incarnation.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => heard ⟨hh, hl⟩)
        obtain ⟨keep, -, ⟨-, low⟩, -⟩ :=
          TcpLayerTopDataGeneralGoReactCong.duplicate_window_changed_frame moved run
        rw [s2c] at low
        by_cases hlt : s3.congestion.cwnd.val < c.congestion.cwnd.val
        · have hs := low hlt
          by_cases hf : c.congestion.recovery = .Fast
          · exact Or.inr ⟨hs, hf⟩
          · have hf2 : s2.incarnation.congestion.recovery ≠ .Fast := by
              change s2.congestion.recovery ≠ .Fast; rw [s2c]; exact hf
            rw [keep hf2, s2c] at hlt; omega
        · exact Or.inl (Nat.le_of_not_lt hlt)
    · rw [hnodup0 (fun ha hb => hd ⟨ha, hb⟩), s2c]
      exact Or.inl le_rfl
  -- the SACK entry: the recovery state is kept, so a run of it kept the row
  rcases hcc with hk | ⟨e, ended, ns, d, hrun, -, hc2⟩
  · rw [hk]; exact s3f
  · obtain ⟨same | entry, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.enter_sack_recovery_ecn hrun
    · rw [hc2, same.2]; exact s3f
    · -- an entry into fast recovery would change the recovery state the ACK check kept
      exfalso
      obtain ⟨-, -, -, hnone, hfast⟩ := entry
      have hcf : c.congestion.recovery = .Fast := by rw [← hkept, hc2, hfast]
      by_cases hd : a = c.send.una ∧ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)
      · have r := (TcpLayerTopDataGeneralGoReactCong.duplicate_fast_round
          (by rw [s2c]; exact hmss) (by rw [s2c]; exact hcf) (hdup0 hd.1 hd.2)).1
        rw [hnone] at r; cases r
      · rw [hnodup0 (fun ha hb => hd ⟨ha, hb⟩), s2c, hcf] at hnone; cases hnone

#print axioms same_ack_quiet_cwnd_ge

/-- **The advancing ECN-Echo cut's row within the cut, SACK entry or not** (RFC 3168 section
6.1.2): `handle_ece`'s cut values (`adv_ack_congestion_cases_ece`'s last clause), kept by the
cold path of `advance_una_inner` and, on a SACK entry, not raised by `enter_sack_recovery` under
ECN-Echo (`enter_sack_recovery_ece_le`). -/
theorem adv_cut_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c seg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.cwnd.val ≤ cutCwnd c.settings.algorithm c.congestion.cwnd.val
        (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
      c2.congestion.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
        (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
  have hon := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true := by
    have hb := hcut.1
    unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at hb
    rw [← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]
    exact ((Bool.and_eq_true _ _).mp hb).2
  obtain ⟨ce, bE, aE, -, -, -, beforeCong, -, -, -, -, -, tail, branch, -, -, cut, _⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece lwE hsacked hlim hwf
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hnf hon hece
  have hg := hcut.2
  unfold TcpLayerTopDataGeneralGoSameAckFields.eceGuard at hg
  simp only [not_or] at hg
  obtain ⟨hne, hg1, hg2⟩ := hg
  obtain ⟨cm, cw, css⟩ := cut (fun h => h.elim hg1 hg2) hne
  have hmssB : bE.congestion.mss.val ≤ 65535 := by rw [beforeCong]; show ce.mss.val ≤ _; rw [cm]; exact hwf.1
  rw [tail.1]
  rcases branch with ⟨_, _, same⟩ | ⟨_, run, -⟩
  · rw [same, beforeCong]
    exact ⟨cm, cw, css⟩
  · obtain ⟨n1, n2, n3⟩ := enter_sack_recovery_ece_le hmssB run
    rw [beforeCong] at n1 n2 n3
    exact ⟨n1.trans cm, n2.trans cw, n3.trans css⟩

#print axioms adv_cut_cong

section Row

open TcpLayerTopInv
open TcpLayerTopStreamClosed (RxClosed)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {rR : core.convert.AsRef Rn (Slice assemble.Run)} {rM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwR : PoolProofs.Lawful rR rM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- **A same-ACK arrival that cuts, with its loss reaction, keeps `StreamClosed`**: the ACK check
leaves cwnd and ssthresh within the cut (`same_ack_cut_cong`), the row after the arrival carries
the ACK check's congestion state (`hcong`), and `sc_rx_lossSuffix_cut` closes the arrival. -/
theorem sc_same_ack_cut {rs : ReceiveState} (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR
      row inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hest : established inc.agreed inc.proto = true)
    {sg : arrive.Seg} {s : Segment} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s)
    (hnoadv : lt32 (UInt32.ofNat row.send.una.val) s.header.ack = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hcong : c'.congestion = c2.congestion)
    (hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut row sg)
    {x : Rx} {m : RecvMore} {t : Nat} (u : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix row c' t (ecnOn row))) := by
  obtain ⟨pos, lifted, unadv, -⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwR env hseg hnoadv
  obtain ⟨m2, cw2, ss2⟩ := same_ack_cut_cong lwR env.sacked
    (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong env.state hgo lifted unadv hcut
  have hon : ecnOn row = true := by
    have h1 := hcut.1
    unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at h1
    rw [Bool.and_eq_true] at h1
    exact h1.1
  rw [← hcong] at m2 cw2 ss2
  have hiss : row.send.iss.val < row.send.una.val :=
    Nat.lt_of_le_of_ne env.iss_le_una
      (fun e => TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss hcut e.symm)
  exact sc_rx_lossSuffix_cut hm hft hne hest hiss env.una_le_max env.flight_le hon u m2 cw2 ss2

#print axioms sc_same_ack_cut

/-- **A same ACK with its quiet reaction keeps `StreamClosed`**, cut or not: with a cut the
reaction is the record within the cut then `.cwndReduced` (`sc_rx_pair_cut`: the cut moves
`reduced_until`, `hruE`, so `quietReaction` is not empty); without one the arrival opens no
closure (`rxClosed_noCut`) and the record, if any, is no reduction or SACK deflation
(`same_ack_quiet_cwnd_ge`, `sc_rx_quiet_nocut`). -/
theorem sc_same_ack_quiet {rs : ReceiveState} (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR
      row inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait) (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (hiss : row.send.iss.val < row.send.una.val)
    (hlw : row.congestion.cwnd.val ≤ 1073725440)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnoadv : lt32 (UInt32.ofNat row.send.una.val) x.seg.header.ack = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hcong : c'.congestion = c2.congestion)
    (hkept : c2.congestion.recovery = row.congestion.recovery)
    (hnofirst : x.seg.header.ack = UInt32.ofNat row.send.una.val → sg.text = 0#usize →
      ((sg.flags &&& arrive.FIN) != 0#u8) = false → row.send.una.val < row.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard row sg.window)
    (hruE : TcpLayerTopDataGeneralGoSameAckFields.eceCut row sg →
      (TcpLayerTier1.eceDataEnd row.send).val ≤ c'.ecn.reduced_until.val)
    {t1 t2 : Nat} (u : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t1 (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t2
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut row sg)))) := by
  obtain ⟨pos, lifted, unadv, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwR env hseg hnoadv
  have hlim : row.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut row sg
  · obtain ⟨bm, bcw, bss⟩ := same_ack_cut_cong lwR env.sacked hlim env.cong env.state hgo lifted
      unadv hcut
    rw [← hcong] at bm bcw bss
    have hru : c'.ecn.reduced_until ≠ row.ecn.reduced_until := by
      have h1 := hruE hcut
      have hg := hcut.2
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceGuard at hg
      simp only [not_or, Nat.not_lt, Nat.not_le] at hg
      intro he
      rw [he] at h1
      omega
    have hqr : TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t2
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut row sg)) =
        [Entry.congestion t2
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
         Entry.wire (.cwndReduced t2)] := by
      rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru]
      rfl
    rw [hqr]
    exact sc_rx_pair_cut hm hft hne hest hiss env.una_le_max env.flight_le u bm bcw bss
  · rw [decide_eq_false hcut]
    have hge := same_ack_quiet_cwnd_ge lwR env.sacked hlim env.cong env.state hgo lifted unadv hcut
      hkept (fun ha ht hf hl => hnofirst (same.mpr ha) ht hf hl) hlw
    rw [← hcong] at hge
    exact sc_rx_quiet_nocut hm hft hne hsent hest u
      (TcpLayerTopStreamClosedRx.rxClosed_noCut hm hft hest rfl rfl rfl hseg hiss hcut rfl _) hge

#print axioms sc_same_ack_quiet

end Row
end TcpLayerTopStreamClosedRxCut
