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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOpenCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Row.Sack.DupAcks
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.AckPrepareFlightKept
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveAckWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvGoCong

open TcpLayerTopFrame (Fld rowMatchesInc_field)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3 headEs_quiet3)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

section AckStage

open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step take_window_cc zwp_acked_cc)
open TcpLayerTopDataGeneralGoAdvCongCc (CubicShape cc_step_mss advance_una_inner_cc
  advance_una_inner_ece handle_ece_cc prevAfter_zero)

/-- After `advance_una_inner` to `ack` the scoreboard lies within
[SEG.ACK, SND.MAX] (`advance_una_inner_total_spec`). -/
private theorem advance_una_inner_board (lwB : PoolProofs.Lawful bR bM)
    (lwE : PoolProofs.Lawful eR eM)
    {c d : conn.Conn Bf Rn} {ack : U64} {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_inner bR bM eR eM c ack stamps ece = ok d)
    (hcms : ColdMaskSound c) (hring : RingWf lwB c.send_buffer)
    (hflightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_lt : c.send.una.val < ack.val)
    (hack_le : ack.val ≤ c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hspan : ack.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    TcpLayerSackInv.RunsInv lwE d.sacked (ack.val + 1) c.send.max.val := by
  obtain ⟨d', hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bR bM eR eM lwB lwE c ack stamps
      ece hcms hring hflightWf hsacked hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_left _ _) _)
        (Nat.sub_le_sub_left (Nat.le_max_left _ _) _)) hspan)
  rw [hrun] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact hR

/-- **`accept_ack` on the row the SYN-RECEIVED ACK opens** (ESTABLISHED or
FIN-WAIT-1), for an ACK `ack` past SND.UNA with at most one octet left
outstanding after it (SND.MAX <= SEG.ACK + 1), outside fast recovery
and with no previous loss window: SMSS kept, no duplicate ACK counted, no
fast recovery and no previous loss window after it, for Reno and CUBIC, with
ECE taken or not, on the hot and the cold path of `advance_una_inner`. The
SACK entry is not taken: the scoreboard after the ACK lies within
[SEG.ACK, SND.MAX], so a run starts at SEG.ACK if at all, and the lost edge,
a run start (`lost_edge_suffix`), is not past SND.UNA. An ACK at most
ISS + 1 covers no text (`advance_una_inner_cc`: the octets acknowledged start
at ISS + 1), nor does one past our FIN sent at ISS + 1 (they end at the FIN), so
cwnd does not grow (RFC 5681 section 3.1); `handle_ece` only lowers it. -/
theorem accept_ack_opened_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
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
    (hnf : x.congestion.recovery ≠ .Fast) (hprev : x.send_cold.prev_loss_end = 0#u64) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      ((ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
        c2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
        (c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true)) ∧
      c2.congestion.recover = x.congestion.recover ∧ c2.congestion.recovery = .None ∧
      c2.congestion.ssthresh.val ≤ x.congestion.ssthresh.val := by
  have hmss : x.congestion.mss.val ≤ 65535 := hwfc.1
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
  have s1Fin : self1.send.fin = x.send.fin := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      have hr0e : r0 = x.congestion.recovery := by
        cases hk : x.congestion.recovery <;> rw [hk] at hr0 <;>
          exact (Prod.mk.inj (TcpLayerArrive.ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨-, -, e3, -⟩ := ingest_sack_blocks_cc lwE ingested hsacked hlim
      rw [e3]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      rfl
  have hself1 : self1.congestion = x.congestion ∧
      self1.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      self1.send.una = x.send.una ∧ self1.send.max = x.send.max ∧
      self1.settings = x.settings ∧ self1.state = x.state ∧
      self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧
      ColdMaskSound self1 ∧
      self1.send.iss = x.send.iss ∧ self1.send_buffer = x.send_buffer ∧
      self1.rtt_config = x.rtt_config ∧ self1.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      have hr0e : r0 = x.congestion.recovery := by
        cases hk : x.congestion.recovery <;> rw [hk] at hr0 <;>
          exact (Prod.mk.inj (TcpLayerArrive.ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, sound, e8, e9, e10, board, -⟩ :=
        ingest_sack_blocks_cc lwE ingested hsacked hlim
      have e3u := congrArg conn.Sending.una e3
      have e3m := congrArg conn.Sending.max e3
      have e3i := congrArg conn.Sending.iss e3
      have e6e := congrArg conn.Agreed.ecn e6
      have p2 := congrArg conn.SendCold.prev_loss_end e2
      exact ⟨e1, p2, e3u, e3m, e4, e5, e6e, e7, sound, e3i, e8, e9, e10, board⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, rfl, rfl, rfl, rfl, hsacked⟩
  obtain ⟨s1Cong, s1Prev, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Cc, s1Sound, s1Iss,
    s1Buf, s1Rttc, s1Rtt, s1Board⟩ := hself1
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee : e = x.agreed.ecn := by
    rw [show self1.incarnation.agreed.ecn = x.agreed.ecn from s1Ecn] at he
    revert he
    cases x.agreed.ecn <;> intro he <;> exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee
  obtain ⟨b3, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have eceEpoch : self2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      rwa [s1Cc] at active
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with reset | ⟨kept, _⟩
      · rw [reset] at active
        cases active
      · rwa [kept, s1Cc] at active
  -- what the ECN-Echo stage leaves
  have hself2 : self2.congestion.mss = x.congestion.mss ∧
      self2.congestion.recovery = x.congestion.recovery ∧
      self2.congestion.recover = x.congestion.recover ∧
      self2.congestion.ssthresh.val ≤ x.congestion.ssthresh.val ∧
      self2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      self2.send.una = x.send.una ∧ self2.send.max = x.send.max ∧ self2.state = x.state ∧
      ((b2 && b3) = false → self2.congestion = x.congestion ∧ self2.settings = x.settings ∧
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) ∧
      self2.send.iss = x.send.iss ∧ self2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      ColdMaskSound self2 ∧ self2.send_buffer = x.send_buffer ∧
      self2.rtt_config = x.rtt_config ∧ self2.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked (self2.send.una.val + 1) self2.send.max.val ∧
      CongestionWf self2.congestion self2.cc.cubic := by
    have sound1 := coldMaskSound_ecn_same s1Sound s1Ecn
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      refine ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong,
        congrArg congestion.Congestion.recover s1Cong, Nat.le_of_eq (by rw [s1Cong]), s1Prev, s1Una, s1Max, s1State,
        fun _ => ⟨s1Cong, s1Settings, sound1.2⟩,
        s1Iss, Nat.le_of_eq (by rw [s1Cong]), sound1, s1Buf, s1Rttc, s1Rtt, s1Board, s1Wf⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      obtain ⟨frame2, -, cold2, send2, -, state2, -, sacked2, wf2⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      obtain ⟨sound2, buf2, rttc2, rtt2⟩ := handle_ece_keeps h2 s1Wf sound1
      refine ⟨frame2.mss_kept.trans (congrArg congestion.Congestion.mss s1Cong),
        frame2.recovery_kept.trans (congrArg congestion.Congestion.recovery s1Cong),
        frame2.recover_kept.trans (congrArg congestion.Congestion.recover s1Cong),
        (by rw [← s1Cong]; exact frame2.ssthresh_le),
        (congrArg conn.SendCold.prev_loss_end cold2).trans s1Prev,
        (congrArg conn.Sending.una send2).trans s1Una,
        (congrArg conn.Sending.max send2).trans s1Max, state2.trans s1State,
        (fun h => by cases h), (congrArg conn.Sending.iss send2).trans s1Iss,
        (by rw [← s1Cong]; exact frame2.cwnd_le), sound2, buf2.trans s1Buf,
        rttc2.trans s1Rttc, rtt2.trans s1Rtt, (by rw [sacked2, send2]; exact s1Board), wf2⟩
  obtain ⟨s2Mss, s2Rec, s2Recover, s2Ss, s2Prev, s2Una, s2Max, s2State, s2Quiet, s2Iss, s2Cwnd, s2Sound,
    s2Buf, s2Rttc, s2Rtt, s2Board, s2Wf⟩ := hself2
  -- the SACK and ECN-Echo stages keep the flight table
  have s1Flight : self1.flight = x.flight := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      have hr0e : r0 = x.congestion.recovery := by
        cases hk : x.congestion.recovery <;> rw [hk] at hr0 <;>
          exact (Prod.mk.inj (TcpLayerArrive.ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      have kept := TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_flight lwE ingested hsacked hlim
      exact kept
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      rfl
  have s2Flight : self2.flight = x.flight := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact s1Flight
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      exact (TcpLayerTopCloseArriveAckSpec.handle_ece_flight h2 s1Wf).trans s1Flight
  have s2Fin : self2.send.fin = x.send.fin := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact s1Fin
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      obtain ⟨-, -, -, send2, -⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      exact (congrArg conn.Sending.fin send2).trans s1Fin
  have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [s2Rec]; exact hnf
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = x.send.una from s2Una,
      show self2.incarnation.send.max = x.send.max from s2Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  -- `advance_una_inner`: hot or cold path, Reno or CUBIC, ECE taken or not
  have hself3 : self3.congestion.mss = x.congestion.mss ∧
      self3.congestion.duplicate_acks = 0#u64 ∧ self3.congestion.recovery = .None ∧
      self3.send_cold.prev_loss_end = 0#u64 ∧
      ((ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
        self3.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
          (self3.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true)) ∧
      self3.congestion.recover = x.congestion.recover ∧
      self3.congestion.ssthresh.val ≤ x.congestion.ssthresh.val := by
    cases hb : (b2 && b3)
    · rw [hb] at h3
      obtain ⟨cong2, -, rx2⟩ := s2Quiet hb
      obtain ⟨bytes, _, r, cg, hcg, hc3, hk3, -, hacked, hzero, -, -, hfinB⟩ :=
        advance_una_inner_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
          (by rw [cong2]; exact hmss) hnf2 rx2
      -- an ACK at most ISS + 1, or one past a FIN at most at ISS + 1, acknowledges no text
      have hb0 : (ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
          bytes = 0#u64 := by
        intro hai
        apply UScalar.eq_of_val_eq
        have hi : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
        have hz : (0#u64 : U64).val = 0 := rfl
        rcases hai with hai | ⟨at', hs, hat⟩
        · omega
        · have hb := hfinB at' (s2Fin.trans hs)
          omega
      have hdr : cg.duplicate_acks = 0#u64 ∧ cg.recovery = .None ∧
          cg.recover = self2.congestion.recover ∧ cg.ssthresh.val ≤ self2.congestion.ssthresh.val := by
        rcases hcg with h | ⟨-, h⟩
        · obtain ⟨e, hss, -⟩ := TcpLayerTopDataGeneralGoAdvCong.open_ack_hyAcked_step h
          exact ⟨congrArg congestion.Congestion.duplicate_acks e,
            congrArg congestion.Congestion.recovery e, by rw [e], hss⟩
        · have hs := h.of_hyAcked
          exact ⟨congrArg congestion.Congestion.duplicate_acks hs.1,
            congrArg congestion.Congestion.recovery hs.1, by rw [hs.1], hs.2.1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc3, cc_step_mss hcg, TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss]; exact s2Mss
      · rw [hc3]; exact hdr.1
      · rw [hc3]; exact hdr.2.1
      · rw [hk3.2.2.2.2, s2Prev, hprev, prevAfter_zero]
      · intro hai
        obtain ⟨cwnd, epoch⟩ := hzero (hb0 hai)
        exact ⟨Nat.le_of_eq (by rw [hc3, cwnd, cong2]), fun active => eceEpoch (by rwa [← epoch])⟩
      · rw [hc3, hdr.2.2.1, s2Recover]
      · rw [hc3]; exact hdr.2.2.2.trans s2Ss
    · rw [hb] at h3
      obtain ⟨pass, r, hc3, hk3, epoch⟩ := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece_with_epoch (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
        hnf2
      have hhy := TcpLayerCongestionHyStartOnly.hyAcked self2.congestion ack self2.send.max pass r
      refine ⟨(by rw [hc3, hhy] : self3.congestion.mss = self2.congestion.mss).trans s2Mss,
        congrArg congestion.Congestion.duplicate_acks hc3,
        congrArg congestion.Congestion.recovery hc3, ?_, ?_, ?_, ?_⟩
      · rw [hk3.2.2.2.2, s2Prev, hprev, prevAfter_zero]
      · exact fun _ => ⟨by rw [hc3, hhy]; exact s2Cwnd, fun active => eceEpoch (by rwa [← epoch])⟩
      · exact (by rw [hc3, hhy] : self3.congestion.recover = self2.congestion.recover).trans s2Recover
      · rw [hc3]
        exact (TcpLayerTopDataGeneralGoAdvCong.hyAcked_ssthresh_le _ _ _ _ _).trans s2Ss
  obtain ⟨s3Mss, s3Dup, s3Rec, s3Prev, s3Cwnd, s3Recover, s3Ss⟩ := hself3
  -- the scoreboard after the ACK lies within [SEG.ACK, SND.MAX]
  have hboard3 : TcpLayerSackInv.RunsInv lwE self3.sacked ack.val x.send.max.val := by
    have hu2 : self2.send.una.val = x.send.una.val := congrArg UScalar.val s2Una
    have hm2 : self2.send.max.val = x.send.max.val := congrArg UScalar.val s2Max
    have hi2 : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
    have hb := advance_una_inner_board lwB lwE h3 s2Sound (by rw [s2Buf]; exact hring)
      (RowFlightWf.of_frame hflightWf s2Flight s2Iss s2Una s2Max (by rw [s2Buf])) s2Board
      (by rw [hi2]; exact hiss_lo) (by rw [hi2]; exact hiss_hi) (by rw [hi2, hu2]; exact huna_ge)
      (by rw [hu2]; exact hadv) (by rw [hm2]; exact hle) (by rw [hm2]; exact hmax_lim) s2Wf
      (by rw [s2Rttc]; exact hvalid) (by rw [s2Rtt]; exact hbound)
      (by rw [hu2]; exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hle _) hflight)
    rw [hm2] at hb
    exact TcpLayerSackInv.runsInv_mono hb (Nat.le_succ _) (Nat.le_refl _)
  have advanceFrame :=
    TcpLayerArrive.advance_una_inner_frame bR bM eR eM _ _ _ _ _ h3
  have s3State : self3.state = x.state := advanceFrame.2.1.trans s2State
  have s3Una : self3.send.una = ack := advanceFrame.2.2
  have s3Max : self3.send.max = x.send.max :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      s2Max
  -- `enter_sack_recovery` returns: at most one octet is outstanding after the ACK, so no
  -- scoreboard run starts past SND.UNA and the lost edge is not past it
  have hsd3 : self3.send_cold.sack_dups = 0#u8 :=
    TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero h3 (Or.inr s2Sound.2)
  obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨dups4, mask4, e4⟩ : ∃ dups mask, self4 = { self3 with
      incarnation := { self3.incarnation with
        cold_mask := mask,
        send_cold := { self3.send_cold with sack_dups := dups } } } := by
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨row1, dupStep, -, -, -, -, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong
              (by rw [s3Mss]; exact hmss) h4
          obtain ⟨dups1, mask1, hrow1⟩ := dupStep.exists_shape
          rcases outcome with same | entry
          · rw [same, hrow1]; exact ⟨dups1, mask1, rfl⟩
          · exfalso
            have hdups1Le : row1.send_cold.sack_dups.val ≤ 1 := by
              cases dupStep with
              | keep _ => rw [hsd3]; decide
              | @bump_inc nextDups _ _ _ _ _ _ hadd hrefresh =>
                obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
                  (TcpEffect.enterSackDupRow self3 nextDups)
                have hrow1_eq := TcpLayerArrive.ok_inj (hrefresh.symm.trans hm0)
                have hv : nextDups.val = self3.send_cold.sack_dups.val + (1#u8 : U8).val := by
                  have e := UScalar.add_equiv self3.send_cold.sack_dups 1#u8
                  rw [hadd] at e
                  simp only [Result.match.ok] at e
                  exact e.2.1
                have h0 : self3.send_cold.sack_dups.val = 0 := congrArg UScalar.val hsd3
                have h1v : (1#u8 : U8).val = 1 := rfl
                rw [hrow1_eq]; change nextDups.val ≤ 1; omega
              | @bump_cap _ _ _ _ _ _ hrefresh =>
                obtain ⟨m0, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
                  (TcpEffect.enterSackDupRow self3 self3.incarnation.send_cold.sack_dups)
                rw [TcpLayerArrive.ok_inj (hrefresh.symm.trans hm0)]
                change self3.send_cold.sack_dups.val ≤ 1
                rw [hsd3]; decide
            obtain ⟨edge, hedge, hlt⟩ := entry.2.2.2.1.resolve_left (by omega)
            rw [hrow1] at hedge hlt
            change assemble.Runs.lost_edge eR eM self3.sacked self3.congestion.mss = ok edge at hedge
            change self3.send.una.val < edge.val at hlt
            rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at hedge
            have hu3 : self3.send.una.val = ack.val := congrArg UScalar.val s3Una
            obtain ⟨k, hk, hek, -⟩ :=
              TcpLayerScoreboard.lost_edge_suffix _ _ _ _ _ hedge (by omega)
            have hmem := List.getElem_mem hk
            have hw := hboard3.within _ hmem
            have hp := ((TcpLayerScoreboard.apart_iff _).mp hboard3.apart).1 _ hmem
            omega
        · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨self3.send_cold.sack_dups, self3.cold_mask, rfl⟩
      · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨self3.send_cold.sack_dups, self3.cold_mask, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h4]; exact ⟨self3.send_cold.sack_dups, self3.cold_mask, rfl⟩
  subst e4
  -- the window, the zero-window probe, the idle timers and the state's own steps
  obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e5 : CcKeep { self3 with incarnation := { self3.incarnation with cold_mask := mask4, send_cold := { self3.send_cold with sack_dups := dups4 } } } self5 ∧ self5.state = self3.state ∧ self5.cc.cubic = self3.cc.cubic := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      have frame := take_window_cc h5
      exact ⟨frame,
        (TcpLayerArrive.take_window_frame bR bM eR eM _ _ _ _ _ _ h5).2.1,
        congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.take_window_cong_with_epoch h5).2.2.2⟩
    · rw [← TcpLayerArrive.ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.cc.cubic = self5.cc.cubic := by
    split at h6
    · exact ⟨zwp_acked_cc h6, (TcpLayerArrive.zwp_acked_frame bR bM eR eM _ _ h6).2.1,
        congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong_with_epoch h6).2.2.2⟩
    · rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨b4, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self7, h7, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e7 : CcKeep self6 self7 ∧ self7.state = self6.state ∧ self7.cc.cubic = self6.cc.cubic := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have s7State : self7.state = .Established ∨ self7.state = .FinWait1 ∨ self7.state = .Closing := by
    rw [e7.2.1, e6.2.1, e5.2.1, s3State]; exact hst
  have e8 := after_ack_opened_cc hgo s7State
  have keep : CcKeep { self3 with incarnation := { self3.incarnation with cold_mask := mask4, send_cold := { self3.send_cold with sack_dups := dups4 } } } c2 :=
    ((e5.1.trans e6.1).trans e7.1).trans e8.1
  have epoch := e8.2.trans (e7.2.2.trans (e6.2.2.trans e5.2.2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep.1]; exact s3Mss
  · rw [keep.1]; exact s3Dup
  · rw [keep.1, s3Rec]; intro h; cases h
  · rw [keep.2.1]; exact s3Prev
  · intro hai; rw [keep.1, epoch]; exact s3Cwnd hai
  · rw [keep.1]; exact s3Recover
  · rw [keep.1]; exact s3Rec
  · rw [keep.1]; exact s3Ss

#print axioms accept_ack_opened_cong

/-- **`accept_ack` on an ESTABLISHED or FIN-WAIT-1 row at SND.UNA = ISS for an
ACK at most SND.UNA** (SND.MAX <= SND.UNA + 2): `ingest_sack_blocks` keeps the
congestion state, `handle_ece` lowers cwnd at most (`EceAckFrame`), no
duplicate ACK is counted (SND.UNA = ISS), `enter_sack_recovery` returns
(`lost_edge_le_una`), and the window, probe, idle and state steps keep the
congestion and cold send state (`CcKeep`): so the previous loss window's end and
Limited Transmit's octets (`limited_sent`) are kept. -/
theorem accept_ack_iss_dup_cong (lwE : PoolProofs.Lawful eR eM)
    {x c2 : conn.Conn Bf Rn} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {st : arrive.Step}
    (hgo : arrive.Conn.accept_ack bR bM eR eM x seg sack sack_len ack = ok (st, c2))
    (hsacked : TcpLayerSackInv.RunsInv lwE x.sacked (x.send.una.val + 1) x.send.max.val)
    (hlim : x.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf x.congestion x.cc.cubic)
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .Closing)
    (hui : x.send.una = x.send.iss) (hmax2 : x.send.max.val ≤ x.send.una.val + 2)
    (hnadv : ack.val ≤ x.send.una.val) (hsd : x.send_cold.sack_dups.val < 3) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.recovery = x.congestion.recovery ∧
      c2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      c2.send_cold.limited_sent = x.send_cold.limited_sent ∧
      (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        c2.ecn.timer_hold = false ∧
          (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ c2.ecn.reduced_until.val)) ∧
      (c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      c2.congestion = x.congestion ∧ c2.ecn = x.ecn := by
  have hmss : x.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨s0, b0⟩, hsb, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hsb' : s0 = x.incarnation.state ∧ b0 = false := by
    rcases hst with h | h | h
    · rw [show x.incarnation.state = .Established from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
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
  have hself1 : self1.congestion = x.congestion ∧
      self1.send_cold = { x.send_cold with ep_seg_sent := self1.send_cold.ep_seg_sent } ∧
      self1.send.una = x.send.una ∧ self1.send.max = x.send.max ∧
      self1.state = x.state ∧ self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧
      self1.send.iss = x.send.iss ∧ self1.ecn = x.ecn ∧ self1.send.fin = x.send.fin ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      have hr0e : r0 = x.congestion.recovery := by
        cases hk : x.congestion.recovery <;> rw [hk] at hr0 <;>
          exact (Prod.mk.inj (TcpLayerArrive.ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨e1, e2, e3, -, e5, e6, e7, -, -, -, -, board, eEcn⟩ :=
        ingest_sack_blocks_cc lwE ingested hsacked hlim
      have e3u := congrArg conn.Sending.una e3
      have e3m := congrArg conn.Sending.max e3
      have e3i := congrArg conn.Sending.iss e3
      have e6e := congrArg conn.Agreed.ecn e6
      exact ⟨e1, e2, e3u, e3m, e5, e6e, e7, e3i, eEcn, (by have h := congrArg conn.Sending.fin e3; exact h), board⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsacked⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1State, s1Ecn, s1Cc, s1Iss, s1EcnS, -, s1Board⟩ :=
    hself1
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee : e = x.agreed.ecn := by
    rw [show self1.incarnation.agreed.ecn = x.agreed.ecn from s1Ecn] at he
    revert he
    cases x.agreed.ecn <;> intro he <;> exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee
  obtain ⟨b3, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have eceEpoch : self2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      rwa [s1Cc] at active
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with reset | ⟨kept, _⟩
      · rw [reset] at active
        cases active
      · rwa [kept, s1Cc] at active
  -- what the ECN-Echo stage leaves
  have hself2 : self2.congestion.mss = x.congestion.mss ∧
      self2.congestion.recovery = x.congestion.recovery ∧
      self2.send_cold = { x.send_cold with ep_seg_sent := self2.send_cold.ep_seg_sent } ∧
      self2.send.una = x.send.una ∧ self2.send.max = x.send.max ∧ self2.state = x.state ∧
      self2.send.iss = x.send.iss ∧ self2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        self2.ecn.timer_hold = false ∧
          (self2.congestion.cwnd.val ≤ self2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ self2.ecn.reduced_until.val)) ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked (self2.send.una.val + 1) self2.send.max.val := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong, s1Cold, s1Una, s1Max, s1State,
        s1Iss, Nat.le_of_eq (by rw [s1Cong]),
        fun h0 g => by rw [s1EcnS, s1Cong]; exact ⟨h0, g⟩, s1Board⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      -- RFC 3168 section 6.1.2: a cut records the data end; the hold only at one SMSS
      have guard2 : (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        self2.ecn.timer_hold = false ∧
          (self2.congestion.cwnd.val ≤ self2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ self2.ecn.reduced_until.val)) := by
        intro h0 g
        -- SND.UNA = ISS: the ECN-Echo stage keeps the row (`handle_ece_syn_unacked`)
        rw [TcpLayerTopCloseArriveAckSpec.handle_ece_syn_unacked h2
          (s1Una.trans (hui.trans s1Iss.symm)), s1EcnS, s1Cong]
        exact ⟨h0, g⟩
      obtain ⟨frame2, -, cold2, send2, -, state2, -, sacked2, -⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      exact ⟨frame2.mss_kept.trans (congrArg congestion.Congestion.mss s1Cong),
        frame2.recovery_kept.trans (congrArg congestion.Congestion.recovery s1Cong),
        (by rw [cold2]; exact s1Cold),
        (congrArg conn.Sending.una send2).trans s1Una,
        (congrArg conn.Sending.max send2).trans s1Max, state2.trans s1State,
        (congrArg conn.Sending.iss send2).trans s1Iss,
        (by rw [← s1Cong]; exact frame2.cwnd_le), guard2, (by rw [sacked2, send2]; exact s1Board)⟩
  obtain ⟨s2Mss, s2Rec, s2Cold, s2Una, s2Max, s2State, s2Iss, s2Cwnd, s2Guard, s2Board⟩ := hself2
  -- SND.UNA = ISS: the ECN-Echo stage keeps the congestion and ECN state (`handle_ece_syn_unacked`)
  have s2Keep : self2.congestion = x.congestion ∧ self2.ecn = x.ecn := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      rw [← TcpLayerArrive.ok_inj h2]
      exact ⟨s1Cong, s1EcnS⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      rw [TcpLayerTopCloseArriveAckSpec.handle_ece_syn_unacked h2
        (s1Una.trans (hui.trans s1Iss.symm))]
      exact ⟨s1Cong, s1EcnS⟩
  have hu2 : self2.send.una.val = x.send.una.val := congrArg UScalar.val s2Una
  have hm2 : self2.send.max.val = x.send.max.val := congrArg UScalar.val s2Max
  have hi2 : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
  have huiv : x.send.una.val = x.send.iss.val := congrArg UScalar.val hui
  -- no advance, and no duplicate ACK counted: SND.UNA = ISS
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hnadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      false := by
    have hn : ¬ self2.incarnation.send.una < ack := by
      change ¬ self2.send.una.val < ack.val
      omega
    simp [hn]
  simp only [hnadv3, Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨b4, -, h3⟩ := TcpLayerArrive.bind_ok_inv h3
  have e3 : self3 = self2 := by
    split at h3
    · rename_i hcond
      exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hgt := hcond.2
      change self2.send.iss.val < self2.send.una.val at hgt
      omega
    · exact (TcpLayerArrive.ok_inj h3).symm
  rw [e3] at hgo
  -- `enter_sack_recovery` returns: the loss edge is not past SND.UNA
  obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e4 : self4 = self2 := by
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨row1, dupStep, -, -, -, -, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong
              (by rw [s2Mss]; exact hmss) h4
          have hrow1Eq : row1 = self2 := by
            cases dupStep with
            | keep _ => rfl
            | bump_inc _ hsync _ _ _ _ _ =>
              change self2.send.iss.val < self2.send.una.val at hsync; omega
            | bump_cap _ hsync _ _ _ _ =>
              change self2.send.iss.val < self2.send.una.val at hsync; omega
          cases hrow1Eq
          rcases outcome with same | entry
          · exact same
          · exfalso
            have hsd2 : self2.send_cold.sack_dups.val < 3 := by
              have := congrArg (·.sack_dups) s2Cold
              change self2.send_cold.sack_dups = x.send_cold.sack_dups at this
              rw [this]; exact hsd
            obtain ⟨edge, hedge, hlt⟩ := entry.2.2.2.1.resolve_left (by omega)
            have hle := lost_edge_le_una lwE
              (TcpLayerSackInv.runsInv_mono s2Board (Nat.le_succ _) (Nat.le_refl _)) (by omega) hedge
            omega
        · exact (TcpLayerArrive.ok_inj h4).symm
      · exact (TcpLayerArrive.ok_inj h4).symm
    · exact (TcpLayerArrive.ok_inj h4).symm
  rw [e4] at hgo
  -- the window, the zero-window probe, the idle timers and the state's own steps
  obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e5 : CcKeep self2 self5 ∧ self5.state = self2.state := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      have frame := take_window_cc h5
      exact ⟨frame,
        (TcpLayerArrive.take_window_frame bR bM eR eM _ _ _ _ _ _ h5).2.1⟩
    · rw [← TcpLayerArrive.ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e6 : CcKeep self5 self6 ∧ self6.state = self5.state := by
    split at h6
    · exact ⟨zwp_acked_cc h6, (TcpLayerArrive.zwp_acked_frame bR bM eR eM _ _ h6).2.1⟩
    · rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨b5, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self7, h7, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e7 : CcKeep self6 self7 ∧ self7.state = self6.state := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have s7State : self7.state = .Established ∨ self7.state = .FinWait1 ∨ self7.state = .Closing := by
    rw [e7.2, e6.2, e5.2, s2State]; exact hst
  have e8 := after_ack_opened_cc hgo s7State
  have keep : CcKeep self2 c2 := ((e5.1.trans e6.1).trans e7.1).trans e8.1
  have ep5 : self5.cc.cubic = self2.cc.cubic := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      exact congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.take_window_cong_with_epoch h5).2.2.2
    · rw [← TcpLayerArrive.ok_inj h5]
  have ep6 : self6.cc.cubic = self5.cc.cubic := by
    split at h6
    · exact congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong_with_epoch h6).2.2.2
    · rw [← TcpLayerArrive.ok_inj h6]
  have ep7 : self7.cc.cubic = self6.cc.cubic := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]
    · rw [← TcpLayerArrive.ok_inj h7]
  have epochFinal : c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    apply eceEpoch
    rw [← ep5, ← ep6, ← ep7, ← e8.2]
    exact active
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h0 g => ?_, epochFinal, by rw [keep.1]; exact s2Keep.1,
    by rw [keep.2.2.1]; exact s2Keep.2⟩
  · rw [keep.1]; exact s2Mss
  · rw [keep.1]; exact s2Rec
  · rw [keep.1]; exact s2Cwnd
  · rw [keep.2.1, s2Cold]
  · rw [keep.2.1, s2Cold]
  · obtain ⟨a, b⟩ := s2Guard h0 g
    refine ⟨by rw [keep.2.2.1]; exact a, fun cw => by rw [keep.2.2.1]; exact b (by rw [keep.1] at cw; exact cw)⟩

#print axioms accept_ack_iss_dup_cong

/-- **The ACK that does not acknowledge our SYN on the FIN-WAIT-1 row a CLOSE in
SYN-RECEIVED left** (SND.UNA = ISS, SND.MAX <= ISS + 2, SEG.ACK <= SND.UNA):
`arrive_ack_with` runs `accept_ack` alone (no `ack_of_syn`), which keeps SMSS,
the recovery flag, the previous loss window's end and Limited Transmit's octets
and does not raise cwnd (`accept_ack_iss_dup_cong`). The non-advancing twin of `fw1_iss_ack_cong`. -/
theorem fw1_iss_dup_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .FinWait1 ∨ c.state = .Closing) (hui : c.send.una = c.send.iss)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hmax_lt : c.send.max.val < seq.LIMIT.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hmax2 : c.send.max.val ≤ c.send.iss.val + 2)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val)
    (hnadv : ack.val ≤ c.send.una.val)
    (hsd : c.send_cold.sack_dups.val < 3) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      c2.send_cold.limited_sent = c.send_cold.limited_sent ∧
      (c.ecn.timer_hold = false →
        (c.congestion.cwnd.val ≤ c.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c2.ecn.timer_hold = false ∧
          (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val)) ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      c2.congestion = c.congestion ∧ c2.ecn = c.ecn := by
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_window_unacked hui hin1 (Nat.le_trans hnadv hle)
  have hns : c.incarnation.state ≠ .SynReceived := by
    intro e
    rcases hst with h | h <;> rw [show c.incarnation.state = _ from h] at e <;> cases e
  obtain ⟨wrapper, -⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack hlift inside hns
  rw [wrapper (fun h => absurd h.2 (by change ¬ c.send.una.val < ack.val; omega))] at hgo
  exact accept_ack_iss_dup_cong lwE hgo hsacked (by omega) hwfc (Or.inr hst) hui (by omega) hnadv hsd

#print axioms fw1_iss_dup_cong

/-- While our SYN is unacknowledged (`synAcked = false`), no receipt satisfies `isSackDupAck`,
so `sackDupAcks` is zero. -/
theorem sackDupAcks_zero_of_not_synAcked {Message : Type} (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Message))
    (h : (TcpProtoSpec.sndState a (TcpProtoSpec.proj tr)).synAcked = false) :
    TcpProtoSpec.sackDupAcks a tr = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    have hpre : (TcpProtoSpec.sndState a (TcpProtoSpec.proj tr)).synAcked = false := by
      cases h0 : (TcpProtoSpec.sndState a (TcpProtoSpec.proj tr)).synAcked
      · rfl
      · exfalso
        have hstep : (TcpProtoSpec.sndState a (TcpProtoSpec.proj (tr ++ [e]))).synAcked = true := by
          have hprojApp : TcpProtoSpec.proj (tr ++ [e]) = TcpProtoSpec.proj tr ++ TcpProtoSpec.proj [e] := by
            unfold TcpProtoSpec.proj; exact List.filterMap_append
          rw [hprojApp]
          cases hev : TcpProtoSpec.Entry.event? e with
          | none =>
            have hnil : TcpProtoSpec.proj [e] = [] := by
              unfold TcpProtoSpec.proj; simp [hev]
            rw [hnil, List.append_nil]; exact h0
          | some ev =>
            have hsing : TcpProtoSpec.proj [e] = [ev] := by
              unfold TcpProtoSpec.proj; simp [hev]
            rw [hsing, TcpLayerTopDataUserHelpers.sndState_snoc]
            cases ev with
            | sent z =>
              unfold TcpProtoSpec.sndStep; dsimp only
              cases (TcpProtoSpec.sndState a (TcpProtoSpec.proj tr)).iss <;> split_ifs <;> simp [h0]
            | received x =>
              unfold TcpProtoSpec.sndStep; dsimp only
              split_ifs <;> simp [h0]
            | _ => exact h0
        rw [hstep] at h; cases h
    rw [TcpLayerTopRowSackDup.sackDupAcks_snoc]
    cases e with
    | received x m =>
      have his : TcpProtoSpec.isSackDupAck a tr x = false := by
        unfold TcpProtoSpec.isSackDupAck; simp [hpre]
      simp [his, ih hpre]
    | timerExpired t => rfl
    | _ => exact ih hpre

end AckStage
end TcpLayerTopHandshakeSynRecvGoCong
