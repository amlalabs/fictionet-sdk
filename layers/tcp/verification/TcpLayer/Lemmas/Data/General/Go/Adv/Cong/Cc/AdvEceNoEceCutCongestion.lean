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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenRecord
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOpenCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveAckWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-- When the first advancing ACK arrives outside SYN-RECEIVED, it seeds the
send window before the ordinary congestion walk. The seed keeps the send
cursors and congestion fields that walk reads. -/
theorem initial_adv_ack_accept
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    {step : arrive.Step}
    (notSynReceived : c.state ≠ .SynReceived)
    (initial : c.send.una = c.send.iss)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (liftAck : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, c2)) :
    ∃ (wnd pos : U64) (mask : U8),
      let send := { c.send with
        window := wnd
        wl1 := pos
        wl2 := ack
        max_window := if wnd > c.send.max_window then wnd else c.send.max_window }
      let seed := { c with incarnation.cold_mask := mask, incarnation.send := send }
      ColdMaskSound seed ∧
        arrive.Conn.accept_ack iR iM eR eM seed seg sack sackLen ack = ok (step, c2) := by
  have inside := adv_ack_in_range (c := c) advances within
  have limitValue : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨pos, liftPos, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq (by rwa [limitValue] at recvLimit))
  obtain ⟨wnd, windowRun, _⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift shift
  obtain ⟨_, seedRun⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sackLen ack liftAck inside notSynReceived
  obtain ⟨mask, _, _, sound, accept⟩ := seedRun ⟨initial, advances⟩ wnd pos liftPos windowRun
  exact ⟨wnd, pos, mask, sound, accept.symm.trans run⟩

/-- The advancing ACK, for either controller, first applies `open_ack` (or
CUBIC's new ACK) to the acknowledged octets. The subsequent SACK check either
keeps that row or enters recovery from the scoreboard. Window and timer
processing preserve the selected congestion state and cold send fields. -/
theorem accept_ack_congestion_cases_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notTimeWait : c.state ≠ .TimeWait) {step : arrive.Step}
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c) :
    ∃ (bytes : U64) (pass : Bool) (r : Option U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      (congestion.open_ack (TcpEffect.hyAcked c.congestion ack c.send.max pass r) bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked c.congestion ack c.send.max pass r) cg)) ∧
      beforeEntry.congestion = cg ∧ LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      (afterEntry = beforeEntry ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false true = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      c2.cc = afterEntry.cc ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall (TcpEffect.hyAcked c.congestion ack c.send.max pass r) c.cc.cubic bytes cg beforeEntry.cc.cubic) ∧
      (c.settings.algorithm = .Reno → beforeEntry.cc.cubic = c.cc.cubic) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → afterEntry = beforeEntry) ∧
      beforeEntry.send.fin = c.send.fin := by
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first | exact False.elim (notTimeWait read) | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = c.congestion ∧ ColdKeep c self1 ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.settings = c.settings ∧
      self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.ecn = c.ecn ∧
      (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
      self1.cc = c.cc ∧ self1.send.fin = c.send.fin := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, hrun, _, _, _, sound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, sound.2, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcms.2, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, _, s1Ecn, s1Echo, s1Rx, s1Cc, s1Fin⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = c.agreed.ecn ∧
      b2 = (match c.agreed.ecn with | .Off => false | .On => true) := by
    rw [show self1.incarnation.agreed.ecn = c.agreed.ecn from s1Ecn] at he
    revert he
    cases c.agreed.ecn <;> intro he <;>
      exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, hb2v⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  -- no ECN-Echo is taken: ECN is off or the segment carries none (RFC 3168 section 6.1.2)
  have hblock : (b2 && b3) = false := by
    rcases hnoece with hoff | hnoe
    · rw [hb2v, hoff]; rfl
    · have hb3' : b3 = (TcpProtoSpec.Flags.ofNat seg.flags.val).ece := by
        rw [TcpLayerHas.has_eq seg.flags arrive.ECE] at hb3
        rw [← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]
        exact (ok_inj hb3).symm
      rw [hb3', hnoe, Bool.and_false]
  rw [hblock] at hgo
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
  obtain ⟨bytes, pass, r, cg, hcg, hc3, hk3, he3, hbytes3, -, hcall3, reno3, -⟩ := advance_una_inner_cc (iR := iR)
    (iM := iM) (eR := eR) (eM := eM) h3 (by rw [s1Cong]; exact hmss) (by rw [s1Cong]; exact hnf)
    (fun hcr => s1Rx (by simpa only [coldRx, s1Ecn] using hcr))
  have hcall : c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
      CubicCall (TcpEffect.hyAcked c.congestion ack c.send.max pass r) c.cc.cubic bytes cg self3.cc.cubic := by
    intro hcub
    have hcub1 : self1.settings.algorithm = .Cubic := by rw [s1Settings]; exact hcub
    have k : CubicCall (TcpEffect.hyAcked self1.congestion ack self1.send.max pass r) self1.cc.cubic bytes cg self3.cc.cubic := hcall3 hcub1
    rw [s1Cong, s1Max, s1Cc] at k
    refine ⟨?_, k⟩
    have hb : bytes.val ≤ ack.val - max self1.send.una.val (self1.send.iss.val + 1) := hbytes3
    have hu : self1.send.una.val = c.send.una.val := congrArg UScalar.val s1Una
    omega
  have hk3c : LossKeep c self3 ack c.send.max := by
    have k := LossKeep.cold_left s1Cold hk3
    rwa [s1Max] at k
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3, cc_step_mss hcg, hyAcked_mss]
    exact s1Cong ▸ hmss
  have self3Settings : self3.settings = c.settings :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps _ _ _ _ _ _ _ _ false
      h3).2.2.2.2.2.2.2.1.trans s1Settings
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      (entered = self3 ∨
        (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true = ok entered ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            self3 self3.sacked entered.congestion)) ∧
      (entered.cc.cubic.epoch_active = true →
        entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) := by
    have keep (same : entered = self3) :
        entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
        (entered = self3 ∨
          (arrive.Conn.enter_sack_recovery iR iM eR eM self3 false true = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) ∧
        (entered.cc.cubic.epoch_active = true →
          entered = self3 ∨ (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) :=
      ⟨congrArg conn.Conn.state same, congrArg conn.Conn.send same, congrArg conn.Conn.sacked same,
        Or.inl same, fun _ => Or.inl same⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss entryRun
          refine ⟨state, send, sacked, outcome.imp id (fun taken => ⟨entryRun, taken.1⟩), ?_⟩
          intro active
          rcases outcome with same | ⟨_, stopped | ⟨reno, cc⟩⟩
          · exact Or.inl same
          · rw [stopped] at active
            cases active
          · exact Or.inr ⟨reno, cc⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked ∧ c2.cc = entered.cc := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : CcKeep entered self4 ∧ self4.sacked = entered.sacked ∧ self4.cc = entered.cc := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have frame := take_window_cc h4
        have keepCc := take_window_cubic h4
        exact ⟨frame,
          (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).2.1, keepCc⟩
      · rw [← ok_inj h4]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : CcKeep self4 self5 ∧ self5.sacked = self4.sacked ∧ self5.cc = self4.cc := by
      split at h5
      · have keepCc := zwp_acked_cubic h5
        exact ⟨zwp_acked_cc h5, (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).2.1, keepCc⟩
      · rw [← ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.sacked = self5.sacked ∧
        self6.cc = self5.cc := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have final := after_ack_cc hgo
    exact ⟨((e4.1.trans e5.1).trans e6.1).trans final.1,
      final.2.trans (e6.2.2.1.trans (e5.2.1.trans e4.2.1)),
      (after_ack_cubic hgo).trans (e6.2.2.2.trans (e5.2.2.trans e4.2.2))⟩
  refine ⟨bytes, pass, r, cg, self3, entered, ?_, hc3, hk3c, he3.trans s1Echo,
    advanceFrame.2.2,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      s1Max,
    entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1, hrest.2.2, hcall, ?_, ?_,
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.1.trans s1Fin⟩
  · rwa [s1Cong, s1Una, s1Max, s1Settings] at hcg
  · intro reno
    simpa only [s1Cc] using reno3 (by rw [s1Settings]; exact reno)
  · intro oldController active
    rw [hrest.2.2] at active
    rcases entry.2.2.2.2 active with same | ⟨reno, cc⟩
    · exact same
    · have beforeAlg : self1.settings.algorithm = .Reno := by
        rw [s1Settings, ← self3Settings]
        exact reno
      rw [cc, reno3 beforeAlg, s1Cc] at active
      have cubic := oldController active
      rw [self3Settings, cubic] at reno
      cases reno

open TcpLayerTopCloseArriveAckSpec (EceAckFrame)

/-! ### An ACK whose ECN-Echo is taken (RFC 3168 section 6.1.2) -/

/-- `handle_ece` (RFC 3168 section 6.1.2): SMSS, `recover`, the recovery flag
and the duplicate count kept, cwnd and ssthresh not raised, `round_end` kept
or at SND.MAX, and the rest of the row but the ECN state, the timers, the
cold mask and CUBIC's state kept. -/
theorem handle_ece_cc {c d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    EceAckFrame c.congestion d.congestion ∧
      (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
      d.send_cold = c.send_cold ∧ d.send = c.send ∧ d.settings = c.settings ∧
      d.state = c.state ∧ d.agreed = c.agreed ∧ d.sacked = c.sacked ∧
      CongestionWf d.congestion d.cc.cubic := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf', -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
    TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM c hwf
  have hround := (TcpLayerTopDataGeneralGoReactCong.handle_ece_round_cold hwf.1 hrun).1
  rw [hrun] at h
  obtain rfl := ok_inj h
  exact ⟨hframe, hround, rfl, rfl, rfl, rfl, rfl, rfl, hwf'⟩

#print axioms handle_ece_cc

open TcpLayerTopDataGeneralGoTextRecv (ecnOn) in
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit) in
/-- `accept_ack` in any state but TIME-WAIT, with `c.agreed.ecn = .On`, `ECE = true`,
`¬ eceCut c seg`, outside fast recovery (`c.congestion.recovery ≠ .Fast`,
`c2.congestion.recovery ≠ .Fast`): `handle_ece` is a no-op (`self2 = self1`) and
`advance_una_inner_ece` leaves `c2.congestion = { c.congestion with duplicate_acks := 0#u64,
recovery := .None }`; the SACK check keeps that row, and window, timer and finish-state
processing keep its congestion state and CUBIC epoch. -/
theorem accept_ack_ece_no_eceCut_congestion {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {step : arrive.Step}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notTimeWait : c.state ≠ .TimeWait)
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (hnc : ¬ eceCut c seg)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ pass r, c2.congestion = { TcpEffect.hyAcked c.congestion ack c.send.max pass r with duplicate_acks := 0#u64, recovery := .None } ∧
      c2.cc.cubic = c.cc.cubic := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first | exact False.elim (notTimeWait read) | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.fin = c.send.fin ∧
      self1.agreed.ecn = c.agreed.ecn ∧ self1.cc.cubic = c.cc.cubic ∧
      self1.send.iss = c.send.iss := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1EcnField, s1Cong, s1Una, s1Max, s1Fin, s1Ecn, s1Cubic, s1Iss⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .On ∧ b2 = true := by
    rw [show self1.incarnation.agreed.ecn = .On from s1Ecn.trans hon] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  have hb3t : b3 = true := by
    rw [TcpLayerHas.has_eq seg.flags arrive.ECE] at hb3
    rw [← (ok_inj hb3), ece_bit]
    exact hece
  subst hb3t
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.and_self, eq_self_iff_true, ite_true, ↓reduceIte] at h2
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := .On } } :
      conn.Conn B E) = self1 := by
    have : self1.agreed.ecn = .On := s1Ecn.trans hon
    rw [← this]
  rw [hs1eta] at h2
  have hbc : eceBlock c seg = true := by
    unfold eceBlock ecnOn
    rw [hon, ece_bit, hece]; rfl
  have hg : eceGuard c := by
    by_contra hng; exact hnc ⟨hbc, hng⟩
  have hg1 : self1.incarnation.send.una.val = self1.incarnation.send.iss.val ∨
      self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd self1.incarnation.send).val ≤ self1.incarnation.ecn.reduced_until.val := by
    change self1.send.una.val = self1.send.iss.val ∨ self1.send.una.val < self1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val
    rw [s1Una, s1Iss, s1EcnField, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]
    exact hg
  have hs2eq : self1 = self2 := by
    obtain ⟨rg, -, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2
    exact (hg1.elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg).symm
  subst hs2eq
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) =
      true := by
    rw [show self1.incarnation.send.una = c.send.una from s1Una,
      show self1.incarnation.send.max = c.send.max from s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.and_self] at h3
  obtain ⟨pass, r, hc3, -, cubic3⟩ := advance_una_inner_ece_with_epoch (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [s1Cong]; exact hnf)
  rw [s1Cong, s1Max] at hc3
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3]
    show (TcpEffect.hyAcked c.congestion ack c.send.max pass r).mss.val ≤ 65535
    rw [hyAcked_mss]
    exact hmss
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered = self3 ∨
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        self3 self3.sacked entered.congestion := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · exact (TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong entryMss
            entryRun).2.2.2.2
        · exact Or.inl (ok_inj entryRun).symm
      · exact Or.inl (ok_inj entryRun).symm
    · exact Or.inl (ok_inj entryRun).symm
  have hrest : c2.congestion = entered.congestion ∧ c2.cc.cubic = entered.cc.cubic := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have e4 : self4.congestion = entered.congestion ∧ self4.cc.cubic = entered.cc.cubic := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact ⟨(take_window_cc h4).1, congrArg (·.cubic) (take_window_cubic h4)⟩
      · rw [← ok_inj h4]
        exact ⟨rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion ∧ self5.cc.cubic = self4.cc.cubic := by
      split at h5
      · exact ⟨(zwp_acked_cc h5).1, congrArg (·.cubic) (zwp_acked_cubic h5)⟩
      · rw [← ok_inj h5]
        exact ⟨rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.cc.cubic = self5.cc.cubic := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]
        exact ⟨rfl, rfl⟩
      · rw [← ok_inj h6]
        exact ⟨rfl, rfl⟩
    exact ⟨(after_ack_cc hgo).1.1.trans (e6.1.trans (e5.1.trans e4.1)),
      (congrArg (·.cubic) (after_ack_cubic hgo)).trans (e6.2.trans (e5.2.trans e4.2))⟩
  rcases entry with rfl | hsec
  · exact ⟨pass, r, hrest.1.trans hc3, hrest.2.trans (cubic3.trans s1Cubic)⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery hrest.1).trans hsec.2.2.2.2.1)).elim

open TcpLayerTopDataGeneralGoSameAckFields (eceCut) in
/-- On an advancing ACK in any state but SYN-RECEIVED and TIME-WAIT with
`c.agreed.ecn = .On`, `ECE = true`, `¬ eceCut c seg`, outside fast recovery
(`c.congestion.recovery ≠ .Fast`, `c2.congestion.recovery ≠ .Fast`), whether or not the SYN was
acknowledged earlier (`initial_adv_ack_accept` seeds the send window first when SND.UNA is still
ISS): `c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None }`
and the CUBIC epoch is kept. -/
theorem adv_ece_no_eceCut_congestion {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (hnc : ¬ eceCut c seg)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ pass r, c2.congestion = { TcpEffect.hyAcked c.congestion ack c.send.max pass r with duplicate_acks := 0#u64, recovery := .None } ∧
      c2.cc.cubic = c.cc.cubic := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, -, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR)
        (eM := eM) notSynReceived initial hadv hle recvLimit shift hlift hgo
    exact accept_ack_ece_no_eceCut_congestion
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.send := { c.send with
          window := wnd
          wl1 := pos
          wl2 := ack
          max_window := if wnd > c.send.max_window then wnd else c.send.max_window } })
      lwE hsacked hlim hwfc notTimeWait accept hadv hle hnf hon hece hnc quiet
  have inside : TcpEffect.AckInside c ack := by
    have : TcpEffect.ackLow c ≤ c.send.una.val := TcpEffect.ackLow_le_una c
    exact ⟨by omega, (by omega : ack.val ≤ c.send.max.val)⟩
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  exact accept_ack_ece_no_eceCut_congestion lwE hsacked hlim hwfc notTimeWait hgo hadv hle hnf
    hon hece hnc quiet

#print axioms accept_ack_ece_no_eceCut_congestion
#print axioms adv_ece_no_eceCut_congestion

end Inner
end TcpLayerTopDataGeneralGoAdvCongCc
