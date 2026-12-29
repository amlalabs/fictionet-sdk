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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.CongFloor.Ece
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenRecord
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOpenCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.Has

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

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-- The advancing ACK's congestion readback in every state but SYN-RECEIVED and TIME-WAIT,
whether or not the SYN was acknowledged earlier: when SND.UNA is still ISS the ACK check first
seeds the send window and `ssthresh` (`initial_adv_ack_accept`), then runs the same
`accept_ack`. The walk starts from `TcpEffect.ackCongestion c ack`. -/
theorem adv_ack_congestion_cases_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c) :
    ∃ (bytes : U64) (pass : Bool) (r : Option U64) (cg : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      (congestion.open_ack (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) cg)) ∧
      beforeEntry.congestion = cg ∧ LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.ecn = c.ecn ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      ((afterEntry.congestion = beforeEntry.congestion ∧ ColdKeep beforeEntry afterEntry ∧
          afterEntry.ecn = beforeEntry.ecn ∧ afterEntry.cc = beforeEntry.cc) ∨
        (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry false true ns = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      c2.cc = afterEntry.cc ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) c.cc.cubic bytes cg beforeEntry.cc.cubic) ∧
      (c.settings.algorithm = .Reno → beforeEntry.cc.cubic = c.cc.cubic) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
        afterEntry.congestion = beforeEntry.congestion ∧ ColdKeep beforeEntry afterEntry ∧
        afterEntry.ecn = beforeEntry.ecn ∧ afterEntry.cc = beforeEntry.cc) ∧
      beforeEntry.send.fin = c.send.fin := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, sound, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR) (eM := eM) notSynReceived initial
        hadv hle recvLimit shift hlift hgo
    rw [TcpEffect.ackCongestion_of_syn ⟨initial, hadv⟩]
    exact accept_ack_congestion_cases_cc
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.send wnd pos ack })
      lwE hsacked hlim hmss notTimeWait accept hadv hle hnf hnoece sound
  have inside := adv_ack_in_range (c := c) hissued hadv hle
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  rw [TcpEffect.ackCongestion_of_not_syn notInitial]
  exact accept_ack_congestion_cases_cc lwE hsacked hlim hmss notTimeWait hgo hadv hle hnf hnoece hcms

#print axioms adv_ack_congestion_cases_cc

/-- The ordinary advancing ACK, for either controller, with explicit evidence
that the final row did not enter fast recovery. -/
theorem adv_open_congestion_cc (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false)
    (hcms : ColdMaskSound c)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ bytes pass r cg, (congestion.open_ack (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) bytes c.send.una c.send.max = ok cg ∨
        (c.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) cg)) ∧
      c2.congestion = cg ∧ LossKeep c c2 ack c.send.max ∧ c2.ecn = c.ecn ∧
      (c.settings.algorithm = .Cubic → bytes.val ≤ ack.val - c.send.una.val ∧
        CubicCall (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) c.cc.cubic bytes cg c2.cc.cubic) ∧
      (c.settings.algorithm = .Reno → c2.cc.cubic = c.cc.cubic) := by
  obtain ⟨bytes, pass, r, cg, beforeEntry, afterEntry, openAck, beforeCong, beforeCold, beforeEcn, _, _, _, _,
    tail, hentry, tailCc, call, reno, _⟩ :=
    adv_ack_congestion_cases_cc lwE hissued hsacked hlim hmss
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hnf hnoece hcms
  rcases hentry with ⟨hcong, hcold, hecn, hcc⟩ | ⟨_, _, entered⟩
  · exact ⟨bytes, pass, r, cg, openAck, (tail.1.trans hcong).trans beforeCong,
      LossKeep.cold_right beforeCold (hcold.trans (ColdKeep.of_eq tail.2.1)),
      (tail.2.2.1.trans hecn).trans beforeEcn,
      (fun hcub => ⟨(call hcub).1, by rw [tailCc, hcc]; exact (call hcub).2⟩),
      fun hreno => by rw [tailCc, hcc]; exact reno hreno⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms adv_open_congestion_cc

open TcpLayerTopCloseArriveAckSpec (EceAckFrame)

open TcpLayerTopDataGeneralGoSameAckFields (eceCut) in
/-- Read the CUBIC state of an advancing ACK without a cut or a recovery entry. -/
theorem adv_open_epoch (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (nonFast : c.congestion.recovery ≠ .Fast) (quiet : c2.congestion.recovery ≠ .Fast)
    (cold : ColdMaskSound c) (noCut : ¬ eceCut c seg) :
    (TcpLayerCubic.EpochKept c.cc.cubic c2.cc.cubic ∧
      c2.congestion.cwnd = c.congestion.cwnd) ∨
    (c.settings.algorithm = .Reno ∧ c2.cc.cubic = c.cc.cubic) ∨
    (c2.cc.cubic.epoch_active = false ∧ c.congestion.cwnd.val ≤ (TcpEffect.ackCongestion c ack).ssthresh.val ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val) ∨
    ∃ acked, c.settings.algorithm = .Cubic ∧ acked.val ≤ ack.val - c.send.una.val ∧
      CubicCall (TcpEffect.ackCongestion c ack) c.cc.cubic acked c2.congestion c2.cc.cubic := by
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨pass, r, kept, began, epoch⟩ := adv_ece_no_eceCut_congestion lwE hissued hsacked hlim hwfc
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast echo.1 echo.2 noCut quiet
    have window : c2.congestion.cwnd = c.congestion.cwnd := by
      rw [kept]; exact hyAcked_cwnd (TcpEffect.ackCongestion c ack) ack c.send.max pass r
    exact Or.inl ⟨.of_pause epoch, window⟩
  · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases enabled : c.agreed.ecn
      · exact Or.inl rfl
      · cases ece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · exact Or.inr rfl
        · exact (echo ⟨enabled, ece⟩).elim
    obtain ⟨acked, pass, r, cg, _, actual, _, _, cubic, reno⟩ := adv_open_congestion_cc lwE hissued hsacked
      hlim hwfc.1 notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast noEcho cold quiet
    by_cases isReno : c.settings.algorithm = .Reno
    · exact Or.inr (Or.inl ⟨isReno, reno isReno⟩)
    · have isCubic : c.settings.algorithm = .Cubic := by
        cases value : c.settings.algorithm
        · exact (isReno value).elim
        · rfl
      obtain ⟨count, ack', rtt', now', app', run⟩ := cubic isCubic
      rw [← actual] at run
      by_cases hss : c.congestion.cwnd.val ≤ (TcpEffect.ackCongestion c ack).ssthresh.val
      · have hnfHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).recovery ≠ .Fast := by
          rw [hyAcked_recovery]; exact nonFast
        have hssHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).cwnd.val ≤
            (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).ssthresh.val := by
          rw [hyAcked_cwnd]
          rcases (TcpEffect.hyAcked_frame (TcpEffect.ackCongestion c ack) ack c.send.max pass r).2 with same | ⟨lowered, _⟩
          · rw [same]; exact hss
          · rw [lowered]
        obtain ⟨h0, happ, hslow, -, -, -⟩ :=
          TcpLayerCubic.cubic_new_ack_other_arms _ _ _ _ _ _ _ _ _ run hnfHy
        by_cases hz : acked.val = 0
        · obtain ⟨hcw, hcb⟩ := h0 hz
          rw [hyAcked_cwnd] at hcw
          exact Or.inl ⟨.of_eq hcb, hcw⟩
        · have hpos : 0 < acked.val := Nat.pos_of_ne_zero hz
          cases app' with
          | true =>
            obtain ⟨hcw, kept⟩ := happ hpos rfl
            rw [hyAcked_cwnd] at hcw
            exact Or.inl ⟨kept, hcw⟩
          | false =>
            obtain ⟨hle', hoff⟩ := hslow hpos hssHy
            rw [hyAcked_cwnd, hyAcked_mss] at hle'
            exact Or.inr (Or.inr (Or.inl ⟨hoff rfl, hss, hle'⟩))
      · have hoff := hyAcked_of_le (TcpEffect.ackCongestion c ack) ack c.send.max pass r (Nat.le_of_not_le hss)
        rw [hoff] at run
        exact Or.inr (Or.inr (Or.inr ⟨acked, isCubic, count, ack', rtt', now', app', run⟩))

/-- The advancing ACK whose ECN-Echo is taken (ECN agreed, ECE set): first
`handle_ece` (RFC 3168 section 6.1.2), whose congestion state `ce` keeps SMSS
and `recover` and raises neither cwnd nor ssthresh, then the cold path of
`advance_una_inner`, which clears the duplicate count and fast recovery and
holds cwnd. The SACK check either keeps that row or enters recovery from the
scoreboard; window and timer processing keep the congestion and cold send
state. -/
theorem accept_ack_congestion_cases_ece (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notTimeWait : c.state ≠ .TimeWait) {step : arrive.Step}
    (hgo : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c2))
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true) :
    ∃ (ce : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      EceAckFrame c.congestion ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce.cwnd = c.congestion.cwnd) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      beforeEntry.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      ((∃ dups mask, afterEntry = { beforeEntry with
          incarnation := { beforeEntry.incarnation with
            cold_mask := mask,
            send_cold := { beforeEntry.send_cold with sack_dups := dups } } }) ∨
        (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry true true ns = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
          (∃ began, c2.cc.cubic = { c.cc.cubic with limited_since := began }) ∧
          c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.recovery ≠ .Fast) ∧
      beforeEntry.send.fin = c.send.fin ∧
      (¬ (c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c.send.una.val ≠ c.send.iss.val →
        ce.mss = c.congestion.mss ∧
        ce.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
          c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        ce.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val) ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        ce.mss.val ≤ ce.cwnd.val ∧ ce.mss.val ≤ ce.ssthresh.val) := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  simp only [TcpEffect.start_ece_hold_eq] at hgo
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
      self1.state = c.state ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.cc = c.cc ∧ self1.send.fin = c.send.fin ∧
      self1.ecn.reduced_until = c.ecn.reduced_until ∧ self1.send.iss = c.send.iss := by
    split at h1
    · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
      have hr0e : r0 = c.congestion.recovery := by
        cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
      subst hr0e
      simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨learned', sk, segments, mask, _, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw },
            incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
            recovery_exit := none } : conn.Conn B E)
          sack sack_len _ ack hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Cc, s1Fin, s1Ru, s1Iss⟩ :=
    hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .On ∧ b2 = true := by
    rw [show self1.incarnation.agreed.ecn = .On from s1Ecn.trans hon] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  have hb3t : b3 = true := by
    rw [TcpLayerHas.has_eq seg.flags arrive.ECE] at hb3
    rw [← (ok_inj hb3), TcpLayerTopDataGeneralGoSameAckFields.ece_bit]
    exact hece
  subst hb3t
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.and_self, eq_self_iff_true, ite_true, ↓reduceIte] at h2
  -- `handle_ece` on the row with ECN agreed
  let prepared : conn.Conn B E := { self1 with incarnation.agreed.ecn := .On }
  change arrive.Conn.handle_ece iR iM eR eM prepared = ok self2 at h2
  have sourceWf : CongestionWf prepared.congestion prepared.cc.cubic := by
    change CongestionWf self1.congestion self1.cc.cubic
    rw [s1Cong, s1Cc]
    exact hwfc
  obtain ⟨frame2, round2, cold2, send2, settings2, state2, -, -, -⟩ :=
    handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h2 sourceWf
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.send.una from
        (congrArg conn.Sending.una send2).trans s1Una,
      show self2.incarnation.send.max = c.send.max from
        (congrArg conn.Sending.max send2).trans s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.and_self] at h3
  obtain ⟨advanced, h3, step⟩ := bind_ok_inv h3
  have stepped := (ok_inj step).symm
  obtain ⟨pass, r, hc3, hk3, began, epoch3⟩ :=
    advance_una_inner_ece_with_epoch (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [frame2.recovery_kept]; exact (show self1.congestion.recovery ≠ .Fast by rw [s1Cong]; exact hnf))
  replace hc3 := (congrArg (fun row : conn.Conn _ _ => row.congestion) stepped).trans hc3
  replace epoch3 := (congrArg (fun row : conn.Conn _ _ => row.cc.cubic) stepped).trans epoch3
  replace hk3 : LossKeep self2 self3 ack self2.send.max := by rw [stepped]; exact hk3
  let ceHy : congestion.Congestion := TcpEffect.hyAcked self2.congestion ack self2.send.max pass r
  have hhy := TcpLayerCongestionHyStartOnly.hyAcked self2.congestion ack self2.send.max pass r
  have hhySs := hyAcked_ssthresh_le self2.congestion ack self2.send.max pass r
  have hk3c : LossKeep c self3 ack c.send.max := by
    have k := LossKeep.cold_left
      (s1Cold.trans (ColdKeep.of_eq (show self2.send_cold = self1.send_cold from cold2))) hk3
    rwa [show self2.send.max = c.send.max from
      (congrArg conn.Sending.max send2).trans s1Max] at k
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have una3 : self3.send.una = ack := by rw [stepped]; exact advanceFrame.2.2
  obtain ⟨fin3, max3⟩ : self3.send.fin = self2.send.fin ∧ self3.send.max = self2.send.max := by
    have kept := TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3
    rw [stepped]; exact ⟨kept.2.1, kept.2.2.2.2.2.2⟩
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3]
    show ceHy.mss.val ≤ 65535
    have hms : ceHy.mss = self2.congestion.mss := by dsimp only [ceHy]; rw [hhy]
    rw [hms, frame2.mss_kept]
    exact (show self1.congestion.mss.val ≤ 65535 by rw [s1Cong]; exact hmss)
  have self3Settings : self3.settings = c.settings := by
    rw [stepped]
    exact (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps _ _ _ _ _ _ _ _ true
      h3).2.2.2.2.2.2.2.1.trans (settings2.trans s1Settings)
  have hsd3 : self3.send_cold.sack_dups = 0#u8 := by
    rw [stepped]
    change advanced.send_cold.sack_dups = 0#u8
    exact advance_una_inner_sack_dups_zero h3 (Or.inl rfl)
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  rw [((Bool.and_eq_true _ _).mp hadv3).1] at entryRun
  have entry : entered.state = self3.state ∧ entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
      ((∃ dups mask, entered = { self3 with
          incarnation := { self3.incarnation with
            cold_mask := mask,
            send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
      (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM self3 true true ns = ok entered ∧
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion)) ∧
      (entered.cc.cubic.epoch_active = true →
        (∃ dups mask, entered = { self3 with
          incarnation := { self3.incarnation with
            cold_mask := mask,
            send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
        (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        entered.send = self3.send ∧ entered.sacked = self3.sacked ∧
        ((∃ dups mask, entered = { self3 with
            incarnation := { self3.incarnation with
              cold_mask := mask,
              send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
          (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM self3 true true ns = ok entered ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              self3 self3.sacked entered.congestion)) ∧
        (entered.cc.cubic.epoch_active = true →
          (∃ dups mask, entered = { self3 with
            incarnation := { self3.incarnation with
              cold_mask := mask,
              send_cold := { self3.send_cold with sack_dups := dups } } }) ∨
          (self3.settings.algorithm = .Reno ∧ entered.cc.cubic = self3.cc.cubic)) := by
      subst same
      exact ⟨rfl, rfl, rfl, Or.inl ⟨entered.send_cold.sack_dups, entered.cold_mask, rfl⟩,
        fun _ => Or.inl ⟨entered.send_cold.sack_dups, entered.cold_mask, rfl⟩⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨row1, dupStep, sacked, send, _, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch entryMss entryRun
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
            exact ⟨rfl, rfl, rfl, Or.inl ⟨dups1, mask1, rfl⟩, fun _ => Or.inl ⟨dups1, mask1, rfl⟩⟩
          · have secSelf3 : TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
                self3 self3.sacked entered.congestion := by
              obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := sec1
              have hnot3 : ¬ 3 ≤ row1.send_cold.sack_dups.val := by omega
              have hedge := s4.resolve_left hnot3
              rw [hrow1] at s1 s2 s3 hedge s6 s7 s8 s10
              exact ⟨s1, s2, s3, Or.inr hedge, s5, s6, s7, s8, s9, s10⟩
            refine ⟨state, send, sacked, Or.inr ⟨newSack, entryRun, secSelf3⟩, ?_⟩
            intro active
            rcases ep1 with stopped | ⟨reno, cc⟩
            · rw [stopped] at active; cases active
            · exact Or.inr ⟨reno, cc⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have hrest : CcKeep entered c2 ∧ c2.sacked = entered.sacked ∧ c2.cc = entered.cc := by
    obtain ⟨last, tail, hgo⟩ := TcpEffect.accept_ack_tail hgo
    have final := after_ack_cc hgo
    exact ⟨(CcKeep.of_tail tail).trans final.1, final.2.trans (congrArg (·.sacked) tail.1),
      (after_ack_cubic hgo).trans (congrArg (·.cc) tail.1)⟩
  refine ⟨ceHy, self3, entered, ?_, ?_, ?_, hc3, hk3c,
    una3,
    max3.trans ((congrArg conn.Sending.max send2).trans s1Max),
    entry.2.1, hrest.2.1.trans entry.2.2.1, hrest.1, entry.2.2.2.1, ?_,
    fin3.trans ((congrArg conn.Sending.fin send2).trans s1Fin), ?_, ?_⟩
  · refine {
      mss_kept := by dsimp only [ceHy]; rw [hhy, frame2.mss_kept, s1Cong]
      recover_kept := by dsimp only [ceHy]; rw [hhy, frame2.recover_kept, s1Cong]
      recovery_kept := by dsimp only [ceHy]; rw [hhy, frame2.recovery_kept, s1Cong]
      duplicate_acks_kept := by dsimp only [ceHy]; rw [hhy, frame2.duplicate_acks_kept, s1Cong]
      cwnd_le := by
        show ceHy.cwnd.val ≤ c.congestion.cwnd.val
        have hcw : ceHy.cwnd = self2.congestion.cwnd := by dsimp only [ceHy]; rw [hhy]
        rw [hcw, ← s1Cong]; exact frame2.cwnd_le
      ssthresh_le := by
        show ceHy.ssthresh.val ≤ c.congestion.ssthresh.val
        exact hhySs.trans (by rw [← s1Cong]; exact frame2.ssthresh_le)
      repair_kept := by dsimp only [ceHy]; rw [hhy, frame2.repair_kept, s1Cong] }
  · -- inside the reduced window `handle_ece` returns at its guard
    intro hg
    have hg1 : self1.send.una.val < self1.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val := by
      rw [s1Una, s1Ru, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]
      exact hg
    have hcw : ceHy.cwnd = self2.congestion.cwnd := by dsimp only [ceHy]; rw [hhy]
    rw [hcw, TcpLayerTopCloseArriveAckSpec.handle_ece_guard_same h2 hg1, s1Cong]
  · have hre : ceHy.round_end = self2.congestion.round_end := by dsimp only [ceHy]; rw [hhy]
    rw [hre, ← s1Cong, ← s1Max]
    exact round2
  · intro oldController active
    rw [hrest.2.2] at active
    have beforeEntry : self3.cc.cubic.epoch_active = true := by
      rcases entry.2.2.2.2 active with ⟨_, _, same⟩ | ⟨_, cc⟩
      · rwa [same] at active
      · rwa [cc] at active
    rw [epoch3] at beforeEntry
    rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with stopped | ⟨epoch2, kept⟩
    · rw [stopped] at beforeEntry
      cases beforeEntry
    · rw [epoch2, s1Cc] at beforeEntry
      have cubic := oldController beforeEntry
      obtain ⟨_, _, same⟩ : ∃ dups mask, entered = { self3 with
          incarnation := { self3.incarnation with
            cold_mask := mask,
            send_cold := { self3.send_cold with sack_dups := dups } } } := by
        rcases entry.2.2.2.2 active with same | ⟨reno, _⟩
        · exact same
        · rw [self3Settings, cubic] at reno
          cases reno
      have window := kept (by rw [s1Settings]; exact cubic)
      rw [s1Cong] at window
      have hcw : ceHy.cwnd = self2.congestion.cwnd := by dsimp only [ceHy]; rw [hhy]
      rw [hrest.2.2, hrest.1.1, same]
      change (∃ start, self3.cc.cubic = { c.cc.cubic with limited_since := start }) ∧
        self3.congestion.cwnd = c.congestion.cwnd ∧
        self3.congestion.recovery ≠ .Fast
      rw [epoch3, epoch2, s1Cc, hc3]
      exact ⟨⟨began, rfl⟩, hcw.trans window, nofun⟩
  · -- past the guard `handle_ece` cuts (RFC 3168 section 6.1.2)
    intro hng hne
    obtain ⟨cm, cw, css⟩ := TcpLayerTopStreamClosedRxCutBase.handle_ece_cut_cong
      (c := prepared) (h := h2)
      (hwf := sourceWf)
      (hne := by
        show self1.send.una.val ≠ self1.send.iss.val
        rw [s1Una, s1Iss]; exact hne)
      (h1 := by
        show self1.ecn.reduced_until.val ≤ self1.send.una.val
        rw [s1Ru, s1Una]; omega)
      (h2 := by
        show self1.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd self1.send).val
        rw [s1Ru, TcpLayerTier1.eceDataEnd_congr s1Fin s1Max]; omega)
    have cm' : self2.congestion.mss = self1.congestion.mss := cm
    have cw' : self2.congestion.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd
        self1.settings.algorithm self1.congestion.cwnd.val
        (self1.send.max.val - self1.send.una.val) self1.congestion.mss.val := cw
    have css' : self2.congestion.ssthresh.val ≤ lossThresholdFor
        (TcpLayerTopCloseArriveUnaSpec.isCubic self1.settings.algorithm)
        (self1.send.max.val - self1.send.una.val) self1.congestion.mss.val := css
    rw [s1Cong] at cm'
    rw [s1Settings, s1Cong, s1Max, s1Una] at cw' css'
    refine ⟨?_, ?_, hhySs.trans css'⟩
    · have hms : ceHy.mss = self2.congestion.mss := by dsimp only [ceHy]; rw [hhy]
      exact hms.trans cm'
    · have hcw : ceHy.cwnd = self2.congestion.cwnd := by dsimp only [ceHy]; rw [hhy]
      rw [hcw]; exact cw'
  · intro window threshold
    have windowBefore : self1.congestion.mss.val ≤ self1.congestion.cwnd.val := by
      rw [s1Cong]; exact window
    have thresholdBefore : self1.congestion.mss.val ≤ self1.congestion.ssthresh.val := by
      rw [s1Cong]; exact threshold
    obtain ⟨mss, _, floor⟩ :=
      TcpLayerTopCongFloor.handle_ece_floor iR iM eR eM h2 sourceWf windowBefore thresholdBefore
    have hms : ceHy.mss = self2.congestion.mss := by dsimp only [ceHy]; rw [hhy]
    have hcw : ceHy.cwnd = self2.congestion.cwnd := by dsimp only [ceHy]; rw [hhy]
    rw [hms, hcw]
    refine ⟨by rw [mss]; exact floor.1, ?_⟩
    rcases (TcpEffect.hyAcked_frame self2.congestion ack self2.send.max pass r).2 with same | ⟨lowered, _⟩
    · show ceHy.ssthresh.val ≥ self2.congestion.mss.val
      dsimp only [ceHy]; rw [same, mss]; exact floor.2
    · show ceHy.ssthresh.val ≥ self2.congestion.mss.val
      dsimp only [ceHy]; rw [lowered, mss]; exact floor.1

/-- The ECN-Echo advancing ACK's congestion readback in every state but SYN-RECEIVED and
TIME-WAIT, whether or not the SYN was acknowledged earlier (`initial_adv_ack_accept` seeds ssthresh and the
send window first when SND.UNA is still ISS). -/
theorem adv_ack_congestion_cases_ece (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    {step : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true) :
    ∃ (ce : congestion.Congestion) (beforeEntry afterEntry : conn.Conn B E),
      EceAckFrame (TcpEffect.ackCongestion c ack) ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce.cwnd = c.congestion.cwnd) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      beforeEntry.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c beforeEntry ack c.send.max ∧
      beforeEntry.send.una = ack ∧ beforeEntry.send.max = c.send.max ∧
      afterEntry.send = beforeEntry.send ∧
      c2.sacked = beforeEntry.sacked ∧ CcKeep afterEntry c2 ∧
      ((∃ dups mask, afterEntry = { beforeEntry with
          incarnation := { beforeEntry.incarnation with
            cold_mask := mask,
            send_cold := { beforeEntry.send_cold with sack_dups := dups } } }) ∨
        (∃ ns, arrive.Conn.enter_sack_recovery iR iM eR eM beforeEntry true true ns = ok afterEntry ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            beforeEntry beforeEntry.sacked afterEntry.congestion)) ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
          (∃ began, c2.cc.cubic = { c.cc.cubic with limited_since := began }) ∧
          c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.recovery ≠ .Fast) ∧
      beforeEntry.send.fin = c.send.fin ∧
      (¬ (c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c.send.una.val ≠ c.send.iss.val →
        ce.mss = c.congestion.mss ∧
        ce.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
          c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        ce.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val) ∧
      (c.congestion.mss.val ≤ c.congestion.cwnd.val →
        c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        ce.mss.val ≤ ce.cwnd.val ∧ ce.mss.val ≤ ce.ssthresh.val) := by
  by_cases initial : c.send.una = c.send.iss
  · obtain ⟨wnd, pos, mask, -, accept⟩ :=
      initial_adv_ack_accept (iR := iR) (iM := iM) (eR := eR) (eM := eM) notSynReceived initial
        hadv hle recvLimit shift hlift hgo
    obtain ⟨ce, bE, aE, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, _, floor⟩ :=
      accept_ack_congestion_cases_ece
      (c := { c with
        incarnation.cold_mask := mask
        incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.send wnd pos ack })
      lwE hsacked hlim hwfc notTimeWait accept hadv hle hnf hon hece
    rw [TcpEffect.ackCongestion_of_syn ⟨initial, hadv⟩]
    -- our SYN unacknowledged (SND.UNA = ISS): `handle_ece` returns at its guard
    exact ⟨ce, bE, aE, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
      (fun _ hne => absurd (congrArg UScalar.val initial) hne),
      fun window _ => floor window
        (Nat.le_trans hwfc.1 (by decide : 65535 ≤ (1073725440#u64 : U64).val))⟩
  have inside := adv_ack_in_range (c := c) hissued hadv hle
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun ⟨same, _⟩ => initial same
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack hlift inside notSynReceived
  rw [wrapper notInitial] at hgo
  rw [TcpEffect.ackCongestion_of_not_syn notInitial]
  exact accept_ack_congestion_cases_ece lwE hsacked hlim hwfc notTimeWait hgo hadv hle hnf hon hece

#print axioms adv_ack_congestion_cases_ece

/-- The advancing ACK whose ECN-Echo is taken, with explicit evidence that the
final row did not enter fast recovery. -/
theorem adv_ece_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    ∃ ce : congestion.Congestion, EceAckFrame (TcpEffect.ackCongestion c ack) ce ∧
      ((c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) → ce.cwnd = c.congestion.cwnd) ∧
      (ce.round_end = c.congestion.round_end ∨ ce.round_end = c.send.max) ∧
      c2.congestion = { ce with duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep c c2 ack c.send.max := by
  obtain ⟨ce, beforeEntry, afterEntry, frame, guard, round, beforeCong, beforeCold, _, _, _, _, tail,
    branch, _⟩ :=
    adv_ack_congestion_cases_ece lwE hissued hsacked hlim hwfc
      notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle hnf hon hece
  rcases branch with ⟨dups, mask, same⟩ | ⟨_, _, entered⟩
  · have hc2c : c2.congestion = beforeEntry.congestion := by rw [tail.1, same]
    have hcold : ColdKeep beforeEntry c2 := by
      have k1 : ColdKeep beforeEntry afterEntry := by rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact k1.trans (ColdKeep.of_eq tail.2.1)
    exact ⟨ce, frame, guard, round, hc2c.trans beforeCong,
      LossKeep.cold_right beforeCold hcold⟩
  · exact (quiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms adv_ece_congestion

/-- The advancing ACK whose ECN-Echo falls in the reduced window, outside fast
recovery and not entering it, keeps cwnd: `handle_ece` returns at its guard
(RFC 3168 section 6.1.2) and the cold path of `advance_una_inner` holds cwnd
under ECN-Echo. -/
theorem adv_ece_guard_cwnd (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hissued : c.send.iss.val ≤ c.send.una.val)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (quiet : c2.congestion.recovery ≠ .Fast)
    (hg : c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) :
    c2.congestion.cwnd = c.congestion.cwnd := by
  obtain ⟨ce, -, guard, -, hc2, -⟩ :=
    adv_ece_congestion lwE hissued hsacked hlim hwfc notSynReceived notTimeWait recvLimit shift hgo
      hlift hadv hle hnf hon hece quiet
  rw [hc2]; exact guard hg

#print axioms adv_ece_guard_cwnd

end Inner

section CongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `cong_sync` on the advancing slice, from the run, for either controller -/

/-- The ordinary advancing ACK's congestion record, for either controller,
using fields kept by its receive tail. -/
theorem adv_cong_sync_of_ack_view_cc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (cold : ColdKeep c2 c')
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- the congestion state
  obtain ⟨bytes', _, r, cg, hcg, hc2, hk2, -⟩ := TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_open_congestion_cc (iR := iR) (iM := iM) lwE env.iss_le_una env.sacked
    hlim env.cong.1 notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv range.2 hnf
    (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold quiet
  have hk' : LossKeep c c' c'.send.una c.send.max := by
    have k := LossKeep.cold_right hk2 cold
    rwa [show ack = c'.send.una by rw [vsend, una2']] at k
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  refine adv_cong_sync_open_cc hm hft hestL hact hack hnew hnf env.snd_nxt
    (by rw [vcong, hc2]; exact cc_ack_hyAcked_of hcg) (by rw [vcong]; exact quiet)
    (by rw [vsend, una2']; exact hadv)
    (by rw [vsend, una2']; exact huna') (by rw [vsend, una2']; exact range.2)
    (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    hk' (by rw [vhas, has2]) ?_
    (by have := env.flight_le; omega) notTimeWait
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms adv_cong_sync_of_ack_view_cc

end CongSlice
end TcpLayerTopDataGeneralGoAdvCongCc
