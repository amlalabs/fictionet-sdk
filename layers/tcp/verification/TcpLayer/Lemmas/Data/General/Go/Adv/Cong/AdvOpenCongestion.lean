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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenRecord
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveAckWith

import TcpLayer.Lemmas.Congestion.HyStartOnly
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

theorem zwp_acked_cc {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : CcKeep x d := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem take_window_cc {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : CcKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have k := zwp_acked_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h; exact a1.trans k
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem zwp_acked_cubic {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : d.cc = x.cc := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]

theorem take_window_cubic {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : d.cc = x.cc := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cubic (iR := iR) (iM := iM) (eR := eR) (eM := eM) hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact (zwp_acked_cubic (iR := iR) (iM := iM) (eR := eR) (eM := eM) h).trans a1
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

/-- The advancing Reno ACK first applies `open_ack` to the acknowledged
octets. The subsequent SACK check either keeps that row or enters recovery
from the scoreboard. Window and timer processing preserve the selected
congestion state and cold send fields. -/
theorem adv_ack_congestion_cases (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64) :
    ∃ (bytes : U64) (pass : Bool) (r : Option U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      congestion.open_ack (TcpEffect.hyAcked c.congestion ack c.send.max pass r) bytes c.send.una
        c.send.max = ok cg ∧
      beforeEntry.congestion = cg ∧ ColdKeep c beforeEntry ∧ beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      ((afterEntry.congestion = beforeEntry.congestion ∧ ColdKeep beforeEntry afterEntry ∧ afterEntry.ecn = beforeEntry.ecn) ∨
        (∃ (row1 : conn.Conn B E) (ns : Bool),
          TcpEffect.EnterSackDupStep iR iM eR eM beforeEntry ns row1 ∧
          arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false true ns = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            row1 row1.sacked afterEntry.congestion)) := by
  have inside : TcpEffect.AckInside c ack := by
    have : TcpEffect.ackLow c ≤ c.send.una.val := TcpEffect.ackLow_le_una c
    exact ⟨by omega, (by omega : ack.val ≤ c.send.max.val)⟩
  have notSynReceived : c.state ≠ .SynReceived := by rw [hest]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at hiu
    exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [show c.incarnation.state = .Established from hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
      self1.state = .Established ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.ecn = c.ecn := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.state := conn.State.Established,
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw },
            incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
            recovery_exit := none } : conn.Conn B E)
          sack sack_len _ ack hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Echo⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .Off ∧ b2 = false := by
    rw [show self1.incarnation.agreed.ecn = .Off from s1Ecn.trans hecn] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
  have hs2 := ok_inj h2
  subst hs2
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) = true := by
    rw [show self1.incarnation.send.una = c.send.una from s1Una,
      show self1.incarnation.send.max = c.send.max from s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.false_and] at h3
  obtain ⟨bytes, pass, sampled, cg, hcg, hc3, hk3, he3⟩ := advance_una_inner_open (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [s1Settings]; exact hreno) (by rw [s1Cong]; exact hnf)
    (s1Cold.2.2.2.2.2.trans hprev)
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = .Established := advanceFrame.2.1.trans s1State
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    have keep : (TcpEffect.hyAcked self1.congestion ack self1.send.max pass sampled).mss =
        c.congestion.mss := by
      rw [TcpLayerCongestionHyStartOnly.hyAcked self1.congestion ack self1.send.max pass sampled, s1Cong]
    rw [hc3, (open_ack_step hcg).1]
    show (TcpEffect.hyAcked self1.congestion ack self1.send.max pass sampled).mss.val ≤ 65535
    rw [keep]
    exact hmss
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      ((entered.congestion = self3.congestion ∧ ColdKeep self3 entered ∧ entered.ecn = self3.ecn) ∨
      (∃ (row1 : conn.Conn B E) (ns : Bool),
        TcpEffect.EnterSackDupStep iR iM eR eM self3 ns row1 ∧
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true ns = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          row1 row1.sacked entered.congestion)) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
        ((entered.congestion = self3.congestion ∧ ColdKeep self3 entered ∧ entered.ecn = self3.ecn) ∨
          (∃ (row1 : conn.Conn B E) (ns : Bool),
            TcpEffect.EnterSackDupStep iR iM eR eM self3 ns row1 ∧
            arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true ns = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              row1 row1.sacked entered.congestion)) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same,
        Or.inl ⟨congrArg conn.Conn.congestion same, ColdKeep.of_eq (congrArg conn.Conn.send_cold same), congrArg conn.Conn.ecn same⟩⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨row1, dupStep, sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong entryMss entryRun
          rcases outcome with eq1 | taken
          · obtain ⟨_, _, hrow1⟩ := dupStep.exists_shape
            rw [eq1, hrow1]
            exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
          · exact ⟨state, send, sacked, Or.inr ⟨row1, newSack, dupStep, entryRun, taken⟩⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have enteredState : entered.state = .Established := entry.1.trans hst3
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← ok_inj h4]; exact enteredState
    have e4 : CcKeep entered self4 ∧ self4.sacked = entered.sacked := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have frame := take_window_cc h4
        exact ⟨⟨frame.1, frame.2.1, frame.2.2⟩,
          (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).2.1⟩
      · rw [← ok_inj h4]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked := by
      split at h5
      · exact ⟨zwp_acked_cc h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).2.1⟩
      · rw [← ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.sacked = self5.sacked := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_est hgo (by rw [e6.2.1]; exact s5)]
    exact ⟨(e4.1.trans e5.1).trans e6.1, e6.2.2.trans (e5.2.trans e4.2)⟩
  refine ⟨bytes, pass, sampled, cg, self3, entered, ?_, hc3, s1Cold.trans hk3, he3.trans s1Echo,
    advanceFrame.2.2, entry.2.1, hrest.2.trans entry.2.2.1, hrest.1, entry.2.2.2⟩
  rw [s1Cong, s1Una, s1Max] at hcg
  exact hcg

#print axioms adv_ack_congestion_cases

/-- The ordinary advancing Reno ACK with explicit evidence that the final row did not enter fast recovery. -/
theorem adv_open_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ bytes pass r cg, congestion.open_ack (TcpEffect.hyAcked c.congestion ack c.send.max pass r) bytes
        c.send.una c.send.max = ok cg ∧
      c2.congestion = cg ∧ ColdKeep c c2 ∧ c2.ecn = c.ecn := by
  obtain ⟨bytes, pass, sampled, cg, beforeEntry, afterEntry, openAck, beforeCong, beforeCold, beforeEcn, _, _, _, tail,
    ⟨sameCong, sameCold, sameEcn⟩ | ⟨_, _, _, _, entered⟩⟩ :=
    adv_ack_congestion_cases lwE hsacked hlim hmss hest hiu hgo hlift hadv hle hreno hnf hecn hprev
  · exact ⟨bytes, pass, sampled, cg, openAck, tail.1.trans (sameCong.trans beforeCong),
      (beforeCold.trans sameCold).trans (ColdKeep.of_eq tail.2.1), tail.2.2.1.trans (sameEcn.trans beforeEcn)⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms adv_open_congestion

end Inner

section CaAcked

open TcpProtoSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The first clause of `AdvReactionOk`, in its words. -/
def CaAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))

/-- The first clause of `AdvReactionOk`: for every segment the ACK newly
acknowledges, the congestion-avoidance growth recorded since its send is at
most the largest SMSS recorded since (RFC 5681 section 3.1, "cwnd MUST NOT be
increased by more than SMSS bytes per RTT"). From the row's
`rowAvoidanceHistory`. -/
theorem adv_ca_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    CaAckedClause inc.agreed (entries inc.log) x := by
  unfold CaAckedClause
  intro i s n hi hget hss hy
  set tr := entries inc.log with htr
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ := hm.cong_sync hft hestL
  have hw := avoid i s n hi hget hss yN h1 h2 hocc hstay
  dsimp only at hw
  obtain ⟨hz, hb⟩ := hw
  by_cases hr : c.congestion.round_end.val ≤ yN
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_)
      (Nat.le_trans (Nat.le_of_eq (hz hr)) (Nat.zero_le _))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_) (hb (by omega))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _

#print axioms adv_ca_acked

end CaAcked

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowAvoidanceHistory` across an advancing ACK outside fast recovery, for a
send of the old log occupying a position `y` that was outstanding before the
ACK: the congestion-avoidance sum over the new log (the receive, its RTT
sample and urgent report, and the congestion record of the state `nw` that
`congestion.open_ack` leaves) is zero at or past the new `round_end`, and at
most the largest SMSS recorded since the send before it. Either `round_end`
is kept and the record grows nothing in congestion avoidance, or `round_end`
moved to SND.MAX past SND.UNA, where the old sum was zero, and the record
grows cwnd by at most SMSS. -/
theorem adv_avoid_old {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val) (hpss : pc.ssthresh = c.congestion.ssthresh.val)
    (hopen : AdvShape c.congestion nw c.send.una.val c.send.max.val)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true)
    (hstay : ∀ k, i < k → k ≤ (entries inc.log).length →
      outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩]
    let caSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
             caGrowth inc.agreed (tr4.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (nw.round_end.val ≤ y → caSum = 0) ∧
      (y < nw.round_end.val → caSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowAvoidanceHistory at avoid
  dsimp only at avoid
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have old := avoid i s n hi hget hss y hy1 hy2 hocc hstay
  obtain ⟨hms', -, hgrow, hround⟩ := hopen
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  -- the record's term
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · -- the record's term at index `(tr ++ .received x m :: hs).length`
    have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    rcases hround with ⟨hre, hca⟩ | ⟨hre, hcw⟩ | ⟨hre, hre0⟩
    · left
      refine ⟨congrArg UScalar.val hre, ?_⟩
      split_ifs with hc
      · rw [hpss, hpcw] at hc
        rw [hpcw, show cv.cwnd = nw.cwnd.val from rfl]
        exact Nat.sub_eq_zero_of_le (hca hc.2.1)
      · rfl
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      split_ifs with hc
      · rw [hpcw, show cv.cwnd = nw.cwnd.val from rfl]
        exact Nat.sub_eq_zero_of_le hcw
      · rfl
    · refine Or.inr (Or.inl ?_)
      refine ⟨by omega, by omega, ?_⟩
      refine Nat.le_trans ?_ (smss_le_maxSmss_last _ t cv i (by rw [hlen0]; omega))
      split_ifs with hc
      · show nw.cwnd.val - pc.cwnd ≤ nw.mss.val
        rw [hpcw, hms']; omega
      · exact Nat.zero_le _

#print axioms adv_avoid_old

end CongSync

section ReactionOk

open TcpProtoSpec
open TcpLayerTopDataProcBurst (optEntry ReceiveRttWitness)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)

/-! ## `AdvReactionOk` on the slice outside fast recovery -/

/-- The growth budget after a repair of the segments the ACK acknowledges
(the third clause of `AdvReactionOk`), in its words. -/
def RepairAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
    repairs a (tr.take i) rx0 = true →
    ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)

/-- The congestion-avoidance budget of the record `c` itself, in the words of
`AdvReactionOk`'s fourth clause. -/
def RecordCaClause {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (optRtt optUrg : Option Nat) (c : CongestionVars) : Prop :=
  let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
  ∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) →
      tr3[j]? = some (.received x0 m0) →
      reactionEnd tr3 j = tr3.length →
      streamSend a (proj (tr3.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
             caGrowth a ((tr3 ++ [Entry.congestion x.t c]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i tr3.length

/-- The clauses of `AdvReactionOk` for the record `c` that the slice outside
fast recovery does not yet prove, in `AdvReactionOk`'s words: the RTT
witness, the growth budget of the record after a repair, and the RTT
obligation of a once-sent segment. -/
def AdvReactionRest {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (optRtt optUrg : Option Nat) (c : CongestionVars) (cookie : Bool) : Prop :=
  (∀ r, optRtt = some r → ReceiveRttWitness a tr x r) ∧
  (let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)));
    (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) →
      repairs a (tr3.take i) x0 = true →
      ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
      streamSend a (proj (tr3.take i')) s.seg = true →
      ∀ x' m', tr3[j]? = some (.received x' m') →
      reactionEnd tr3 j = tr3.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr3 i ≤ k →
             ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
        match (tr3 ++ [Entry.congestion x.t c])[k]?,
          congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i' tr3.length)) ∧
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
    (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion-avoidance budget of the record itself (the fourth clause of
`AdvReactionOk`, its first part): for a segment the advancing ACK newly
acknowledges, the growth recorded since its send, the new record's included,
is at most the largest SMSS recorded since (RFC 5681 section 3.1). The only
receive whose reaction burst ends at the new record is this ACK, so the
segment was outstanding before it, and `adv_avoid_old` bounds the sum. -/
theorem adv_record_ca {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hopen : AdvShape c.congestion nw c.send.una.val c.send.max.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordCaClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  -- the receive whose burst ends at the record is this ACK
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, hpss, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_old c inc nw x m x.t optRtt optUrg pc hpc hpcw hpss hopen avoid hi hget hss
    h1 h2 hocc hstay
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

#print axioms adv_record_ca

/-- The third clause of `AdvReactionOk`: for a segment sent after a repair with
no loss, timeout or cwnd cut after the repair's reaction since, which the ACK
newly acknowledges, the cwnd growth recorded since its send is at most the
largest SMSS recorded since (RFC 5681 section 4.3: congestion avoidance after
the repair). From the row's `rowRepairHistory`. -/
theorem adv_repair_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RepairAckedClause inc.agreed (entries inc.log) x := by
  unfold RepairAckedClause
  intro i s n rx0 m0 hi hget hrep i' hii' hi' hget' hss hy hprem
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi' (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ := hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i rx0 m0 hi hget hrep (fun k h1 h2 e' he => by
    have := hprem k h1 h2 e' he
    cases e' <;> exact this)
  have hw := hsum i' s n hii' hi' hget' hss yN h1 h2 hocc hstay
  refine Nat.le_trans (sum_filter_le (entries inc.log).length i' _ _ ?_) (le_of_round_cases hw)
  intro k
  generalize congestionNow ((entries inc.log).take k) = q
  generalize (entries inc.log)[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> rcases q with _ | pc <;> exact Nat.le_refl _

#print axioms adv_repair_acked

/-- `AdvReactionOk` for the advancing ACK outside fast recovery with the
congestion record `cv` of the state `congestion.open_ack` leaves and no
window cut: the congestion-avoidance budget of the acknowledged segments
(`adv_ca_acked`), the congestion step, SMSS and the bound after a repair
(`adv_open_record`), the record's own congestion-avoidance budget
(`adv_record_ca`), no `cwndReduced`, and no repair (no loss episode); the
other clauses are `AdvReactionRest`. -/
theorem adv_reaction_ok_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : AdvShape c.congestion nw c.send.una.val c.send.max.val)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrest : AdvReactionRest inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ (inc.own.any Ev.isRebuilt)) :
    AdvReactionOk lcfg net inc.agreed (entries inc.log) x m optRtt optUrg
      (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false (inc.own.any Ev.isRebuilt) := by
  obtain ⟨r4, r5, r8⟩ := hrest
  obtain ⟨record, hl4, -, hep⟩ := adv_open_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) lcfg net hm hft hestL hnf hnew hcubic_off hopen hcap
  refine ⟨adv_ca_acked hm hft hestL hU hN hle hspan,
    adv_repair_acked hm hft hestL hU hN hle hspan, r4, fun cv hc => ?_,
    fun h => absurd h (by simp), fun h => ?_, r8⟩
  · obtain rfl := (Option.some.inj hc).symm
    have hca := adv_record_ca (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg)
      hm hft hestL hopen hU hN hle hspan
    exact ⟨record, hca, fun _ _ _ _ _ _ _ _ _ pc hpc => hl4 pc hpc, r5⟩
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_reaction_ok_open

end ReactionOk
end TcpLayerTopDataGeneralGoAdvCong
