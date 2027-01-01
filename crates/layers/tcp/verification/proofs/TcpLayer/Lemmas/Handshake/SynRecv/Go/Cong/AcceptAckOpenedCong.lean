import TcpLayer.Lemmas.Arrive.AcceptedAck
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.SackStep
import TcpLayer.Effect.Arrive.EceHoldStart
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

open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step)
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
  obtain ⟨_, _, ece, self1, self2, advanced, self4, last, sackStep, eceStep, h3, entryStep, tail, after⟩ :=
    TcpLayerArrive.accept_ack_advanced hgo (by rcases hst with h | h | h <;> rw [h] <;> nofun) hadv hle
  have hself1 : self1.congestion = x.congestion ∧
      self1.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      self1.send.una = x.send.una ∧ self1.send.max = x.send.max ∧
      self1.settings = x.settings ∧ self1.state = x.state ∧
      self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧
      ColdMaskSound self1 ∧
      self1.send.iss = x.send.iss ∧ self1.send_buffer = x.send_buffer ∧
      self1.rtt_config = x.rtt_config ∧ self1.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val ∧
      self1.send.fin = x.send.fin ∧ self1.flight = x.flight := by
    obtain ⟨_, _, _, _, rfl, board, sound⟩ :=
      TcpLayerTopCloseArriveAckSpec.sack_step_row lwE sackStep hsacked hlim
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sound hcms, rfl, rfl, rfl, rfl, board, rfl, rfl⟩
  obtain ⟨s1Cong, s1Prev, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Cc, s1Sound, s1Iss,
    s1Buf, s1Rttc, s1Rtt, s1Board, s1Fin, s1Flight⟩ := hself1
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  have eceEpoch : self2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    cases eceStep with
    | plain => rwa [s1Cc] at active
    | ece _ _ h2 =>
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
      (ece = false → self2.congestion = x.congestion ∧ self2.settings = x.settings ∧
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) ∧
      self2.send.iss = x.send.iss ∧ self2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      ColdMaskSound self2 ∧ self2.send_buffer = x.send_buffer ∧
      self2.rtt_config = x.rtt_config ∧ self2.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked (self2.send.una.val + 1) self2.send.max.val ∧
      CongestionWf self2.congestion self2.cc.cubic := by
    cases eceStep with
    | plain =>
      refine ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong,
        congrArg congestion.Congestion.recover s1Cong, Nat.le_of_eq (by rw [s1Cong]), s1Prev, s1Una, s1Max, s1State,
        fun _ => ⟨s1Cong, s1Settings, s1Sound.2⟩,
        s1Iss, Nat.le_of_eq (by rw [s1Cong]), s1Sound, s1Buf, s1Rttc, s1Rtt, s1Board, s1Wf⟩
    | ece _ _ h2 =>
      obtain ⟨frame2, -, cold2, send2, -, state2, -, sacked2, wf2⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      obtain ⟨sound2, buf2, rttc2, rtt2⟩ := handle_ece_keeps h2 s1Wf s1Sound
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
  have s2Flight : self2.flight = x.flight := by
    cases eceStep with
    | plain => exact s1Flight
    | ece _ _ h2 => exact (TcpLayerTopCloseArriveAckSpec.handle_ece_flight h2 s1Wf).trans s1Flight
  have s2Fin : self2.send.fin = x.send.fin := by
    cases eceStep with
    | plain => exact s1Fin
    | ece _ _ h2 =>
      exact (congrArg conn.Sending.fin (handle_ece_cc h2 s1Wf).2.2.2.1).trans s1Fin
  have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [s2Rec]; exact hnf
  obtain ⟨self3, stepped⟩ : ∃ held, held = TcpEffect.startEceHold self1.ecn ece advanced := ⟨_, rfl⟩
  rw [← stepped] at entryStep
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
    rw [stepped]
    change advanced.congestion.mss = x.congestion.mss ∧
      advanced.congestion.duplicate_acks = 0#u64 ∧ advanced.congestion.recovery = .None ∧
      advanced.send_cold.prev_loss_end = 0#u64 ∧
      ((ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
        advanced.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
          (advanced.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true)) ∧
      advanced.congestion.recover = x.congestion.recover ∧
      advanced.congestion.ssthresh.val ≤ x.congestion.ssthresh.val
    cases ece
    case false =>
      obtain ⟨cong2, -, rx2⟩ := s2Quiet rfl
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
    case true =>
      obtain ⟨pass, r, hc3, hk3, began, epoch⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece_with_epoch
          (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
        hnf2
      have hhy := TcpLayerCongestionHyStartOnly.hyAcked self2.congestion ack self2.send.max pass r
      refine ⟨(by rw [hc3, hhy] : advanced.congestion.mss = self2.congestion.mss).trans s2Mss,
        congrArg congestion.Congestion.duplicate_acks hc3,
        congrArg congestion.Congestion.recovery hc3, ?_, ?_, ?_, ?_⟩
      · rw [hk3.2.2.2.2, s2Prev, hprev, prevAfter_zero]
      · exact fun _ => ⟨by rw [hc3, hhy]; exact s2Cwnd, fun active => eceEpoch (by rwa [epoch] at active)⟩
      · exact (by rw [hc3, hhy] : advanced.congestion.recover = self2.congestion.recover).trans s2Recover
      · rw [hc3]
        exact (TcpLayerTopDataGeneralGoAdvCong.hyAcked_ssthresh_le _ _ _ _ _).trans s2Ss
  obtain ⟨s3Mss, s3Dup, s3Rec, s3Prev, s3Cwnd, s3Recover, s3Ss⟩ := hself3
  -- the scoreboard after the ACK lies within [SEG.ACK, SND.MAX]
  have hboard3 : TcpLayerSackInv.RunsInv lwE self3.sacked ack.val x.send.max.val := by
    rw [stepped]
    change TcpLayerSackInv.RunsInv lwE advanced.sacked ack.val x.send.max.val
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
  have s3State : self3.state = x.state := by
    rw [stepped]; exact advanceFrame.2.1.trans s2State
  have s3Una : self3.send.una = ack := by rw [stepped]; exact advanceFrame.2.2
  have s3Max : self3.send.max = x.send.max := by
    rw [stepped]
    exact (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _
      h3).2.2.2.2.2.2.trans s2Max
  -- `enter_sack_recovery` returns: at most one octet is outstanding after the ACK, so no
  -- scoreboard run starts past SND.UNA and the lost edge is not past it
  have hsd3 : self3.send_cold.sack_dups = 0#u8 := by
    rw [stepped]
    change advanced.send_cold.sack_dups = 0#u8
    exact TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero h3 (Or.inr s2Sound.2)
  obtain ⟨dups4, mask4, e4⟩ : ∃ dups mask, self4 = { self3 with
      incarnation := { self3.incarnation with
        cold_mask := mask,
        send_cold := { self3.send_cold with sack_dups := dups } } } := by
    rcases entryStep with rfl | h4
    · exact ⟨self4.send_cold.sack_dups, self4.cold_mask, rfl⟩
    · refine (TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_fresh
        (by rw [s3Mss]; exact hmss) hsd3 h4).2.2.2.resolve_right fun entry => ?_
      obtain ⟨edge, hedge, hlt⟩ := entry.1.2.2.2.1.resolve_left (by
        have none : self3.send_cold.sack_dups.val = 0 := congrArg UScalar.val hsd3
        omega)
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
  subst e4
  -- the window, the zero-window probe, the idle timers and the state's own steps
  have e8 := after_ack_opened_cc after
    (by rw [show last.state = self3.state from congrArg (·.state) tail.1, s3State]; exact hst)
  have keep : CcKeep { self3 with incarnation := { self3.incarnation with cold_mask := mask4, send_cold := { self3.send_cold with sack_dups := dups4 } } } c2 :=
    (CcKeep.of_tail tail).trans e8.1
  have epoch : c2.cc.cubic = self3.cc.cubic := e8.2.trans (congrArg (·.cc.cubic) tail.1)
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

end AckStage
end TcpLayerTopHandshakeSynRecvGoCong
