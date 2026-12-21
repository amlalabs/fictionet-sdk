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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.CongFloor.Ece
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOpenCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # The ACK stage and the row's congestion floor (`TcpLayerTopRowIwAck`)

`TcpLayerTopRowReads.CwndFloor` after the ACK that acknowledges our SYN,ACK in SYN-RECEIVED
(`synRecv_go_floor`): `accept_ack` on the row it opens keeps SMSS, and keeps cwnd and ssthresh
at least SMSS when they were. The steps: `ingest_sack_blocks` leaves the congestion state;
`handle_ece` keeps both at least SMSS (`handle_ece_floor`); `advance_una_inner` acknowledges no
text (the ACK is at most ISS + 1), so cwnd and ssthresh are kept, with ECE taken or not; the SACK
entry is not taken (`accept_ack_opened_cong`: no recovery after the stage); the window, probe,
idle and state steps keep the congestion state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopRowIwAck

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step take_window_cc zwp_acked_cc)
open TcpLayerTopDataGeneralGoAdvCongCc (CubicShape cc_step_mss advance_una_inner_cc)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **The floor across `accept_ack` on the row the SYN-RECEIVED ACK opens**, for an ACK at
most ISS + 1: SMSS kept, and cwnd and ssthresh at least SMSS when they were. -/
theorem accept_ack_opened_floor (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {x c2 : conn.Conn Bf Rn} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {st : arrive.Step}
    (hgo : arrive.Conn.accept_ack bR bM eR eM x seg sack sack_len ack = ok (st, c2))
    (hsacked : TcpLayerSackInv.RunsInv lwE x.sacked (x.send.una.val + 1) x.send.max.val)
    (hlim : x.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf x.congestion x.cc.cubic)
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .Closing)
    (hcms : ColdMaskSound x)
    (hring : RingWf lwB x.send_buffer) (hflightWf : RowFlightWf lwE x)
    (hiss_lo : seq.CYCLE.val ≤ x.send.iss.val) (hiss_hi : x.send.iss.val < seq.LIMIT.val)
    (huna_ge : x.send.iss.val ≤ x.send.una.val) (hmax_lim : x.send.max.val ≤ seq.LIMIT.val)
    (hvalid : (RttProofs.config x.rtt_config).Valid) (hbound : (RttProofs.tcp x.rtt).Bounded)
    (hflight : x.send.max.val - x.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hadv : x.send.una.val < ack.val) (hle : ack.val ≤ x.send.max.val)
    (hone : x.send.max.val ≤ ack.val + 1)
    (hnf : x.congestion.recovery ≠ .Fast) (hprev : x.send_cold.prev_loss_end = 0#u64)
    (hai : ack.val ≤ x.send.iss.val + 1)
    (hcw : x.congestion.mss.val ≤ x.congestion.cwnd.val)
    (hss : x.congestion.mss.val ≤ x.congestion.ssthresh.val) :
    c2.congestion.mss = x.congestion.mss ∧ x.congestion.mss.val ≤ c2.congestion.cwnd.val ∧
      x.congestion.mss.val ≤ c2.congestion.ssthresh.val := by
  have hmss : x.congestion.mss.val ≤ 65535 := hwfc.1
  obtain ⟨-, -, -, -, -, -, n2none, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.accept_ack_opened_cong lwB lwE hgo hsacked hlim hwfc hst
      hcms hring hflightWf hiss_lo hiss_hi huna_ge hmax_lim hvalid hbound hflight hadv hle hone hnf hprev
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨s0, b0⟩, hsb, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hsb' : s0 = x.incarnation.state ∧ b0 = false := by
    rcases hst with h | h
    · rw [show x.incarnation.state = .Established from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
    · rcases h with h | h
      · rw [show x.incarnation.state = .FinWait1 from h] at hsb ⊢
        exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
          (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
      · rw [show x.incarnation.state = .Closing from h] at hsb ⊢
        exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
          (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
  obtain ⟨hs0, rfl⟩ := hsb'
  subst hs0
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1e : s1 = x.agreed.sack := by
    cases hk : x.agreed.sack <;> rw [hk] at hs1 <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = x.congestion ∧ self1.send = { x.send with max_window := mw } ∧
      self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧ ColdMaskSound self1 ∧
      self1.state = x.state := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      have hr0e : r0 = x.congestion.recovery := by
        cases hk : x.congestion.recovery <;> rw [hk] at hr0 <;>
          exact (Prod.mk.inj (TcpLayerArrive.ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨e1, -, e3, -, e5, e6, e7, sound, -⟩ :=
        TcpLayerTopHandshakeSynRecvGoCong.ingest_sack_blocks_cc lwE ingested hsacked hlim
      exact ⟨e1, e3, congrArg conn.Agreed.ecn e6, e7, sound, e5⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, hcms, rfl⟩
  obtain ⟨s1Cong, s1Send, s1Ecn, s1Cc, s1Sound, s1State⟩ := hself1
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    revert he
    cases self1.incarnation.agreed.ecn <;> intro he <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee
  obtain ⟨b3, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  -- what the ECN-Echo stage leaves
  have hself2 : self2.congestion.mss = x.congestion.mss ∧
      self2.congestion.recovery = x.congestion.recovery ∧
      x.congestion.mss.val ≤ self2.congestion.cwnd.val ∧
      x.congestion.mss.val ≤ self2.congestion.ssthresh.val ∧
      self2.send = { x.send with max_window := mw } ∧ self2.state = x.state ∧
      ((b2 && b3) = false → self2.congestion = x.congestion ∧
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      refine ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong, by rw [s1Cong]; exact hcw,
        by rw [s1Cong]; exact hss, s1Send, s1State, fun _ => ⟨s1Cong, s1Sound.2⟩⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      obtain ⟨fm, fr, fcw, fss⟩ := TcpLayerTopCongFloor.handle_ece_floor bR bM eR eM h2 s1Wf
        (by change self1.congestion.mss.val ≤ self1.congestion.cwnd.val; rw [s1Cong]; exact hcw)
        (by change self1.congestion.mss.val ≤ self1.congestion.ssthresh.val; rw [s1Cong]; exact hss)
      obtain ⟨-, -, -, send2, -, state2, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM)
          h2 s1Wf
      have m1 : self1.congestion.mss = x.congestion.mss := congrArg congestion.Congestion.mss s1Cong
      refine ⟨fm.trans m1, fr.trans (congrArg congestion.Congestion.recovery s1Cong),
        by rw [← m1]; exact fcw, by rw [← m1]; exact fss,
        send2.trans s1Send, state2.trans s1State, fun h => by cases h⟩
  obtain ⟨s2Mss, s2Rec, s2Cw, s2Ss, s2Send, s2State, s2Quiet⟩ := hself2
  have s2Iss : self2.send.iss = x.send.iss := by rw [s2Send]
  have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [s2Rec]; exact hnf
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = x.send.una by rw [show self2.incarnation.send = self2.send from rfl, s2Send],
      show self2.incarnation.send.max = x.send.max by rw [show self2.incarnation.send = self2.send from rfl, s2Send]]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  -- `advance_una_inner` acknowledges no text: cwnd and ssthresh kept
  have hself3 : self3.congestion.mss = x.congestion.mss ∧
      x.congestion.mss.val ≤ self3.congestion.cwnd.val ∧
      x.congestion.mss.val ≤ self3.congestion.ssthresh.val := by
    cases hb : (b2 && b3)
    · rw [hb] at h3
      obtain ⟨cong2, rx2⟩ := s2Quiet hb
      obtain ⟨bytes, pass, r, cg, hcg, hc3, -, -, hacked, hzero, hcall, -, -⟩ :=
        advance_una_inner_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
          (by rw [cong2]; exact hmss) hnf2 rx2
      have hb0 : bytes = 0#u64 := by
        apply UScalar.eq_of_val_eq
        have hi : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
        have hz : (0#u64 : U64).val = 0 := rfl
        omega
      have hss3 : cg.ssthresh = (TcpEffect.hyAcked self2.congestion ack self2.send.max pass r).ssthresh := by
        rcases hcg with h | ⟨alg, _⟩
        · rw [TcpEffect.Congestion.open_ack_eq] at h
          obtain rfl := TcpLayerArrive.ok_inj h
          rw [TcpEffect.Congestion.openAcked_frame]
        · obtain ⟨_, _, _, _, run⟩ := hcall alg
          have hmsHy : (TcpEffect.hyAcked self2.congestion ack self2.send.max pass r).mss.val ≤ 65535 := by
            rw [TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss, cong2]; exact hmss
          obtain ⟨c1, cb1, h1, -, -, -, hss, -, -⟩ :=
            TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec _ _ _ _ _ _ _ hmsHy
          rw [run] at h1
          exact (congrArg (·.1.ssthresh) (TcpLayerArrive.ok_inj h1)).trans hss
      have hssFloor : x.congestion.mss.val ≤ (TcpEffect.hyAcked self2.congestion ack self2.send.max pass r).ssthresh.val := by
        rcases (TcpEffect.hyAcked_frame self2.congestion ack self2.send.max pass r).2 with same | ⟨lowered, _⟩
        · rw [same]; exact s2Ss
        · rw [lowered]; exact s2Cw
      refine ⟨by rw [hc3, cc_step_mss hcg, TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss]; exact s2Mss, ?_, ?_⟩
      · rw [hc3, (hzero hb0).1]; exact s2Cw
      · rw [hc3, hss3]; exact hssFloor
    · rw [hb] at h3
      obtain ⟨pass, r, hc3, -, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece_with_epoch (iR := bR) (iM := bM)
          (eR := eR) (eM := eM) h3 hnf2
      have hhy := TcpLayerCongestionHyStartOnly.hyAcked self2.congestion ack self2.send.max pass r
      have hssFloor : x.congestion.mss.val ≤ (TcpEffect.hyAcked self2.congestion ack self2.send.max pass r).ssthresh.val := by
        rcases (TcpEffect.hyAcked_frame self2.congestion ack self2.send.max pass r).2 with same | ⟨lowered, _⟩
        · rw [same]; exact s2Ss
        · rw [lowered]; exact s2Cw
      rw [hc3]
      exact ⟨by rw [hhy]; exact s2Mss, by rw [hhy]; exact s2Cw, hssFloor⟩
  obtain ⟨s3Mss, s3Cw, s3Ss⟩ := hself3
  have s3State : self3.state = x.state :=
    (TcpLayerArrive.advance_una_inner_frame bR bM eR eM _ _ _ _ _ h3).2.1.trans s2State
  obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  -- the SACK entry would leave fast recovery, which `accept_ack_opened_cong` excludes
  have e4 : (self4.congestion = self3.congestion ∨ self4.congestion.recovery = .Fast) ∧ self4.state = self3.state := by
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨row1, dupStep, -, -, -, st4, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong
              (by rw [s3Mss]; exact hmss) h4
          rcases outcome with same | entry
          · obtain ⟨_, _, hs⟩ := dupStep.exists_shape
            rw [same, hs]; exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr entry.2.2.2.2.1, st4⟩
        · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨Or.inl rfl, rfl⟩
      · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨Or.inl rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨Or.inl rfl, rfl⟩
  -- the window, the zero-window probe, the idle timers and the state's own steps
  obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e5 : CcKeep self4 self5 ∧ self5.state = self4.state := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      have t1 := take_window_cc h5
      have t2 := (TcpLayerArrive.take_window_frame bR bM eR eM _ _ _ _ _ _ h5).2.1
      exact ⟨t1, t2⟩
    · rw [← TcpLayerArrive.ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e6 : CcKeep self5 self6 ∧ self6.state = self5.state := by
    split at h6
    · exact ⟨zwp_acked_cc h6, (TcpLayerArrive.zwp_acked_frame bR bM eR eM _ _ h6).2.1⟩
    · rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨b4, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self7, h7, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e7 : CcKeep self6 self7 ∧ self7.state = self6.state := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have s7State : self7.state = .Established ∨ self7.state = .FinWait1 ∨ self7.state = .Closing := by
    rw [e7.2, e6.2, e5.2, e4.2, s3State]; exact hst
  have e8 := TcpLayerTopHandshakeSynRecvGoCong.after_ack_opened_cc hgo s7State
  have keep : self4.congestion = c2.congestion :=
    (((e5.1.trans e6.1).trans e7.1).trans e8.1).1.symm
  rcases e4.1 with same | fast
  · rw [← keep, same]; exact ⟨s3Mss, s3Cw, s3Ss⟩
  · rw [← keep] at n2none; rw [fast] at n2none; cases n2none

#print axioms accept_ack_opened_floor

theorem synRecv_go_floor {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hcw : c.congestion.mss.val ≤ c.congestion.cwnd.val)
    (hss : c.congestion.mss.val ≤ c.congestion.ssthresh.val) :
    c'.congestion.mss = c.congestion.mss ∧ c.congestion.mss.val ≤ c'.congestion.cwnd.val ∧
      c.congestion.mss.val ≤ c'.congestion.ssthresh.val := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack, -, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
    ackInside.window_low
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  -- SND.UNA = ISS and SND.MAX <= ISS + 1: the ACK is at SND.MAX
  have hfull : ack.val = opened.send.max.val := by
    have := congrArg UScalar.val hui
    change ack.val = c.send.max.val
    change c.send.una.val < ack.val at advancing
    change ack.val ≤ c.send.max.val at hin2
    omega
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hack1 : ack.val ≤ c.send.iss.val + 1 := by
    have h := hfull
    change ack.val = c.send.max.val at h
    omega
  obtain ⟨n2mss, n2cw, n2ss⟩ :=
    accept_ack_opened_floor (bufLaw laws) (runsLaw laws) (x := opened) hgo' board unaLimit
      congestion (openedState.imp_right Or.inl) mask sendRing wf0.flight.planning.bounds issCycle (issUna.trans_lt unaLimit) issUna
      (Nat.le_of_lt maxLimit) rttConfig rtt flight advancing hin2
      (Nat.le_succ_of_le (Nat.le_of_eq hfull.symm)) hnf hprev hack1 hcw hss
  -- `c2`'s state and receive side, for the tail.
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  have afterAck := core
  have hrecv2 := (core).recv_kept
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    have inRangeFacts := afterAck
    have aa := inRangeFacts.fin_transition
    dsimp only at aa
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := aa.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (aa.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (aa.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  have k2recv : c2.recv = c.recv := by rw [sameNext]; exact hrecv2
  have cms2 : ColdMaskSound c2 := by rw [sameNext]; exact afterAck.1
  -- The receive tail, with or without <FIN>, keeps the congestion and cold send state
  -- (`open_tail_frame`: it changes only `TailFrame`'s fields).
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 k2recv (fun _ => cms2)
      (TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf0 hgo)
  have keep := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame
  have e_final : c'.congestion = c6.congestion ∧ c'.send_cold = c6.send_cold ∧
      c'.cc.cubic = c6.cc.cubic := by
    rw [TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [k2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have e_cong : c'.congestion = c2.congestion := by
    rw [e_final.1, keep.cong, hc5s]
  rw [e_cong]
  exact ⟨n2mss, n2cw, n2ss⟩

#print axioms synRecv_go_floor

end TcpLayerTopRowIwAck
