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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SetRetransmit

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

theorem cubic_new_ack_shape {c : congestion.Congestion} {cb : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool} {c' : congestion.Congestion} {cb' : congestion.Cubic}
    (hmss : c.mss.val ≤ 65535) (hnf : c.recovery ≠ .Fast)
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb')) :
    CubicShape c c' := by
  have hv := cubic_new_ack_recovery hnf h
  have hhy := cubic_new_ack_hystart hnf h
  obtain ⟨c2, cb2, h2, hm, hr, hp, hs, hre, hd⟩ :=
    TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec c cb acked ack rtt now app hmss
  have hslow := fun hle => TcpLayerCubic.cubic_new_ack_slow_start_le c c' cb cb' acked ack rtt now
    app h hnf hle
  rw [h2] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact cubic_shape_of hm hr hp hs hre hd hv hhy hslow

#print axioms cubic_new_ack_shape

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

theorem advance_una_cubic_cc {x d : conn.Conn B E} {ack acked next : U64}
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast) :
    CubicShape x.congestion d.congestion ∧ d.send_cold = x.send_cold ∧ d.ecn = x.ecn ∧
      d.send = x.send ∧ d.settings = x.settings ∧
      (acked = 0#u64 → d.congestion.cwnd = x.congestion.cwnd) := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨cg, cb⟩, hcg, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  refine ⟨cubic_new_ack_shape hmss hnf hcg, rfl, rfl, rfl, rfl, fun hz => ?_⟩
  subst hz
  exact cubic_new_ack_zero_cwnd hnf hcg

#print axioms advance_una_cubic_cc

/-- With the cold mask's receive bits clear, a row whose `COLD_RX` bit is sound
has no previous loss window, is not in fast recovery and runs Reno (CUBIC sets
`COLD_RX`). -/
theorem quiet_of_mask_clear {x : conn.Conn B E}
    (hrx : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)
    (h18 : x.cold_mask.val &&& 18 = 0) :
    x.send_cold.prev_loss_end = 0#u64 ∧ x.congestion.recovery ≠ .Fast ∧
      x.settings.algorithm = .Reno := by
  have hrx2 : conn.COLD_RX.val = 2 := conn.COLD_RX_val
  have h2 : x.cold_mask.val &&& conn.COLD_RX.val = 0 := by
    have e : x.cold_mask.val &&& 2 = (x.cold_mask.val &&& 18) &&& 2 :=
      (congrArg (fun k => x.cold_mask.val &&& k) (by decide : (2 : Nat) = 18 &&& 2)).trans
        (Nat.and_assoc _ _ _).symm
    rw [hrx2, e, h18, Nat.zero_and]
  have quiet : coldRx x = false := by
    cases hc : coldRx x
    · rfl
    · exact absurd h2 (hrx hc)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have : coldRx x = true := by unfold coldRx; simp [hne]
    rw [quiet] at this
    cases this
  · intro hfast
    have : coldRx x = true := by unfold coldRx; simp [hfast]
    rw [quiet] at this
    cases this
  · cases halg : x.settings.algorithm
    · rfl
    · have : coldRx x = true := by unfold coldRx; simp [halg]
      rw [quiet] at this
      cases this

#print axioms quiet_of_mask_clear

/-- `advance_una_cold` without ECN-Echo, outside fast recovery, for either
controller: the congestion state `congestion.new_ack` gives (`open_ack`
outside fast recovery) with Reno, or CUBIC's (`CubicShape`), and the cold
send state's loss fields kept but the previous loss window's end, which the
ACK clears once it reaches that end or SND.MAX (`prevAfter`). -/
theorem advance_una_cold_cc {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps false = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast) :
    ∃ pass r cg, (congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) acked una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked x.congestion ack x.send.max pass r) cg)) ∧
      d.congestion = cg ∧ LossKeep x d ack x.send.max ∧ d.ecn = x.ecn ∧
      (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ d.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic →
        CubicCall (TcpEffect.hyAcked x.congestion ack x.send.max pass r) x.cc.cubic acked cg d.cc.cubic) ∧
      (x.settings.algorithm = .Reno → d.cc.cubic = x.cc.cubic) := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.ecn = x.ecn ∧
      cleared.cc = x.cc := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨clearCong, clearSend, clearSettings, clearCold, clearEcn, clearCc⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨⟨pass, r, sampledCong⟩, sampledCold, sampledEcn, -, sampledSettings, sampledSend⟩ :=
    sample_from_ack_cc hx1
  have cc1 : x1.cc = x.cc := (sample_from_ack_cubic hx1).trans clearCc
  have cong : x1.congestion = TcpEffect.hyAcked x.congestion ack x.send.max pass r := by
    rw [sampledCong]
    show TcpEffect.hyAcked cleared.congestion ack cleared.send.max pass r = _
    rw [clearCong, clearSend]
  have send : x1.send = x.send := sampledSend.trans clearSend
  have settings : x1.settings = x.settings := sampledSettings.trans clearSettings
  have ecn : x1.ecn = x.ecn := sampledEcn.trans clearEcn
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [sampledCold]
    exact clearCold
  have hrecH := hyAcked_recovery x.congestion ack x.send.max pass r
  have hnfH : (TcpEffect.hyAcked x.congestion ack x.send.max pass r).recovery ≠ .Fast := by
    rw [hrecH]; exact hnf
  have hcwndH := hyAcked_cwnd x.congestion ack x.send.max pass r
  have hrec1 : x1.congestion.recovery = x.congestion.recovery :=
    (congrArg congestion.Congestion.recovery cong).trans hrecH
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x1.congestion.recovery := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  -- the controller's step
  have step : ∃ cg, (congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) acked una x.send.max = ok cg ∨
      (x.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked x.congestion ack x.send.max pass r) cg)) ∧
      x3.congestion = cg ∧ x3.send_cold = x1.send_cold ∧ x3.ecn = x1.ecn ∧
      x3.send = x1.send ∧ (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ x3.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall (TcpEffect.hyAcked x.congestion ack x.send.max pass r) x.cc.cubic acked cg x3.cc.cubic) ∧
      (x.settings.algorithm = .Reno → x3.cc.cubic = x.cc.cubic) := by
    cases halg : x1.settings.algorithm
    · rw [halg] at hx3
      simp only at hx3
      obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
      have hx3e : x3 = y3 := (ok_inj hx3).symm
      subst hx3e
      obtain ⟨cg, hcg, hy3⟩ := bind_ok_inv hy3
      rw [← ok_inj hy3]
      have hopen : congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) acked una x.send.max = ok cg := by
        change congestion.new_ack x1.congestion acked una ack x1.send.max = ok cg at hcg
        rw [cong, send] at hcg
        rw [TcpEffect.Congestion.new_ack_open_eq _ _ _ _ _ hnfH] at hcg
        exact hcg
      refine ⟨cg, Or.inl hopen, rfl, rfl, rfl, rfl, fun hz => ?_, fun hcub => ?_,
        fun _ => congrArg (·.cubic) cc1⟩
      · subst hz
        exact ⟨(open_ack_zero_cwnd hopen).trans hcwndH, congrArg (·.cubic) cc1⟩
      · rw [← settings, halg] at hcub
        cases hcub
    · rw [halg] at hx3
      simp only at hx3
      obtain ⟨y3, hy3, hx3⟩ := bind_ok_inv hx3
      have hx3e : x3 = y3 := (ok_inj hx3).symm
      subst hx3e
      obtain ⟨shape, hsc, hec, hsd, -, _⟩ := advance_una_cubic_cc hy3
        (show x1.congestion.mss.val ≤ 65535 by
          rw [cong, hyAcked_mss]; exact hmss)
        (show x1.congestion.recovery ≠ .Fast by rw [cong]; exact hnfH)
      have shape' : CubicShape x1.congestion x3.congestion := shape
      rw [cong] at shape'
      have call0 := advance_una_cubic_call hy3
      have call : CubicCall x1.congestion x1.cc.cubic acked x3.congestion x3.cc.cubic := call0
      rw [cong, cc1] at call
      refine ⟨x3.congestion, Or.inr ⟨by rw [← settings]; exact halg, shape'⟩, rfl, hsc, hec, hsd,
        ?_, fun _ => call, ?_⟩
      · intro empty
        obtain ⟨_, _, _, _, run⟩ := call
        subst empty
        obtain ⟨kept, epoch⟩ := cubic_new_ack_zero_state hnfH run
        exact ⟨kept.trans hcwndH, epoch⟩
      · intro reno
        rw [← settings, halg] at reno
        cases reno
  obtain ⟨cg, hcg, hc3, hsc3, hec3, hsd3, hzero3, hcall3, reno3⟩ := step
  have hpl3 : x3.send_cold.prev_loss_end = x.send_cold.prev_loss_end := by
    rw [hsc3]; exact cold.2.2.2.2.2
  have hmx3 : x3.send.max = x.send.max := by rw [hsd3, send]
  simp only [hpl3, hmx3] at h
  obtain ⟨v, row, h, hv, rcong, rcold, recn, rcc⟩ : ∃ (v : U64) (row : conn.Conn B E),
      conn.Conn.refresh_cold_mask iR iM eR eM row = ok d ∧
      v = prevAfter x.send_cold.prev_loss_end ack x.send.max ∧
      row.congestion = x3.congestion ∧
      row.send_cold = { x3.send_cold with prev_loss_end := v } ∧ row.ecn = x3.ecn ∧
      row.cc = x3.cc := by
    split at h
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨0#u64, _, h, ?_, rfl, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_left (by simpa using hc)]
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨x.send_cold.prev_loss_end, _, h, ?_, rfl, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_right (by simpa using hc)]
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  have hdcc : d.cc = x3.cc := (refresh_cold_mask_cubic h).trans rcc
  refine ⟨pass, r, cg, hcg, (hd.1.trans rcong).trans hc3, ?_, (hd.2.2.1.trans recn).trans (hec3.trans ecn),
    (fun empty => by rw [hdcc]; exact hzero3 empty),
    (fun hcub => by rw [hdcc]; exact hcall3 hcub),
    fun hreno => by rw [hdcc]; exact reno3 hreno⟩
  unfold LossKeep
  rw [hd.2.1, rcold]
  obtain ⟨flight, budget, last, -, start, _⟩ := cold
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (·.loss_flight) hsc3).trans flight
  · exact (congrArg (·.ep_seg_budget) hsc3).trans budget
  · exact (congrArg (·.ep_last_seq) hsc3).trans last
  · exact (congrArg (·.prev_loss_start) hsc3).trans start
  · exact hv

#print axioms advance_una_cold_cc

open TcpLayerTopCloseArriveAckSpec (EceAckFrame)

/-- `advance_una_cold` with ECN-Echo taken, outside fast recovery: the
duplicate count cleared and fast recovery off, cwnd held (RFC 3168 section
6.1.2), and the cold send state's loss fields as `LossKeep` has them. -/
theorem advance_una_cold_ece_with_epoch {x d : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_cold iR iM eR eM x una ack acked stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    ∃ pass r, d.congestion = { TcpEffect.hyAcked x.congestion ack x.send.max pass r with
        duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max ∧ d.cc.cubic = x.cc.cubic := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  have clearFrame : cleared.congestion = x.congestion ∧ cleared.send = x.send ∧
      cleared.settings = x.settings ∧ ColdKeep x cleared ∧ cleared.cc.cubic = x.cc.cubic := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;>
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨clearCong, clearSend, -, clearCold, clearEpoch⟩ := clearFrame
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  obtain ⟨⟨pass, r, sampledCong⟩, sampledCold, -, -, -, sampledSend⟩ := sample_from_ack_cc hx1
  have sampleEpoch := congrArg (·.cubic) (sample_from_ack_cubic hx1)
  have hmx1 : x1.send.max = x.send.max := by rw [sampledSend, clearSend]
  have cong : x1.congestion = TcpEffect.hyAcked x.congestion ack x.send.max pass r := by
    rw [sampledCong]
    show TcpEffect.hyAcked cleared.congestion ack cleared.send.max pass r = _
    rw [clearCong, clearSend]
  have cold : ColdKeep x x1 := by
    unfold ColdKeep
    rw [sampledCold]
    exact clearCold
  have hrec1 : x1.congestion.recovery = x.congestion.recovery :=
    (congrArg congestion.Congestion.recovery cong).trans (hyAcked_recovery x.congestion ack x.send.max pass r)
  obtain ⟨⟨r1, wf⟩, hr1, h⟩ := bind_ok_inv h
  have hwf : wf = false ∧ r1 = x1.congestion.recovery := by
    revert hr1
    cases hk : x1.congestion.recovery <;> intro hr1
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
    · rw [hrec1] at hk; exact absurd hk hnf
    · exact ⟨(Prod.mk.inj (ok_inj hr1)).2.symm, (Prod.mk.inj (ok_inj hr1)).1.symm⟩
  obtain ⟨rfl, rfl⟩ := hwf
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, eq_self_iff_true, ite_true,
    ↓reduceIte, bind_ok] at h
  have hpl : x1.send_cold.prev_loss_end = x.send_cold.prev_loss_end := cold.2.2.2.2.2
  simp only [hpl, hmx1] at h
  obtain ⟨v, row, h, hv, rcong, rcold, epoch⟩ : ∃ (v : U64) (row : conn.Conn B E),
      conn.Conn.refresh_cold_mask iR iM eR eM row = ok d ∧
      v = prevAfter x.send_cold.prev_loss_end ack x.send.max ∧
      row.congestion = { x1.congestion with duplicate_acks := 0#u64, recovery := .None } ∧
      row.send_cold = { x1.send_cold with prev_loss_end := v } ∧ row.cc.cubic = x1.cc.cubic := by
    split at h
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨0#u64, _, h, ?_, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_left (by simpa using hc)]
    · rename_i hc
      simp only [bind_ok] at h
      refine ⟨x.send_cold.prev_loss_end, _, h, ?_, rfl, rfl, rfl⟩
      unfold prevAfter
      rw [ite_eq_right (by simpa using hc)]
  have hd := refresh_cold_mask_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
  refine ⟨pass, r, ?_, ?_, ?_⟩
  · rw [hd.1, rcong, cong]
  · unfold LossKeep
    rw [hd.2.1, rcold]
    obtain ⟨flight, budget, last, -, start, _⟩ := cold
    exact ⟨flight, budget, last, start, hv⟩
  · obtain ⟨_, updated⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM row d h
    rw [updated]
    exact epoch.trans (sampleEpoch.trans clearEpoch)

#print axioms advance_una_cold_ece_with_epoch

/-- `advance_una_inner` with ECN-Echo taken, outside fast recovery: always
the cold path, which clears the duplicate count and fast recovery and holds
cwnd, and the cold send state's loss fields as `LossKeep` has them. -/
theorem advance_una_inner_ece_with_epoch {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    ∃ pass r, d.congestion = { TcpEffect.hyAcked x.congestion ack x.send.max pass r with
        duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max ∧ d.cc.cubic = x.cc.cubic := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨acked, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max := by
    split at hy
    · have e := left_handshake_edge_cc hy
      exact ⟨e.1, e.2.1, e.2.2.1⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have leftEpoch : y.cc.cubic = x.cc.cubic := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      iterate 3 (obtain ⟨_, _, hy⟩ := bind_ok_inv hy)
      rw [← ok_inj hy]
    · rw [← ok_inj hy]
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ pass r, x1.congestion = { TcpEffect.hyAcked x.congestion ack x.send.max pass r with
        duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x x1 ack x.send.max ∧ x1.cc.cubic = x.cc.cubic := by
    split at hx1
    · obtain ⟨pass, r, hc, hk, epoch⟩ :=
        advance_una_cold_ece_with_epoch hx1 (by rw [hy1.1.1]; exact hnf)
      rw [hy1.1.1, hy1.2.2] at hc
      rw [hy1.2.2] at hk
      exact ⟨pass, r, hc, LossKeep.cold_left (ColdKeep.of_eq hy1.1.2.1) hk, epoch.trans leftEpoch⟩
    · rename_i hcond
      simp at hcond
  obtain ⟨pass, r, hc1, hk1, epoch⟩ := h1
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn ∧ row.cc.cubic = x1.cc.cubic
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    have cubic : after.cc.cubic = before.cc.cubic := by
      rewrite [conn.Conn.set_retransmit_eq] at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      rw [← ok_inj run]
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.1.trans prior.2.2.1, cubic.trans prior.2.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨pass, r, hfin.1.trans hc1, LossKeep.cold_right hk1 hfin.2.1, hfin.2.2.2.trans epoch⟩

theorem advance_una_inner_ece {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps true = ok d)
    (hnf : x.congestion.recovery ≠ .Fast) :
    ∃ pass r, d.congestion = { TcpEffect.hyAcked x.congestion ack x.send.max pass r with
        duplicate_acks := 0#u64, recovery := .None } ∧
      LossKeep x d ack x.send.max := by
  obtain ⟨pass, r, congestion, loss, _⟩ := advance_una_inner_ece_with_epoch h hnf
  exact ⟨pass, r, congestion, loss⟩

#print axioms advance_una_inner_ece_with_epoch
#print axioms advance_una_inner_ece

end Inner

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowRepairHistory` across an advancing ACK with CUBIC outside a loss
episode: the ACK is no repair (no episode runs), and the CUBIC record's
growth is not counted (`cubicOn`) with `round_end` kept. If the record lowers
cwnd, no old repair's premise holds any longer; otherwise ssthresh, kept, is
still at most cwnd. -/
theorem adv_repair_quiet (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : cubicOn (entries inc.log) = true ∨ c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (rep : rowRepairHistory c inc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max = c.send.max)
    (hnotw : c.state ≠ .TimeWait) :
    rowRepairHistory c' (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩]))) := by
  unfold rowRepairHistory at rep ⊢
  dsimp only at rep ⊢
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  rw [hent, hagr]
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have htail : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ (Entry.received x m :: (hs ++ [Entry.congestion t cv])) := by simp
  have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
      (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
      (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
    List.take_left' rfl
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := cubicOn_head tr x m t _ _
  intro i x0 m0 hi hget hrep hprem
  -- the repair is one of the old log's receives
  have hiL : i < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget
      obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hget)
      rw [htail, List.take_left' rfl] at hrep
      unfold repairs at hrep
      rw [hep] at hrep
      cases hrep
    · rw [htail, get_after_arrival] at hget
      rcases List.mem_append.mp (List.mem_of_getElem? hget) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget' : tr[i]? = some (.received x0 m0) := by
    rw [htail, List.getElem?_append_left hiL] at hget; exact hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htail, List.length_append]; omega) e'
      (by rw [htail, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htail, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htail, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨hssOld, hsum⟩ := rep i x0 m0 hiL hget' hrep' hprem'
  have hssC := hssOld hnotw
  -- the record keeps cwnd at or above the old one: otherwise the premise fails at it
  have hgrow : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val := by
    have hk := hprem (tr ++ Entry.received x m :: hs).length (by rw [hlen0]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
      (Entry.congestion t cv) hgetL
    have hre : reactionEnd ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) i ≤
        (tr ++ Entry.received x m :: hs).length := by
      rw [htail]
      have := reactionEnd_le_last tr (hs ++ [Entry.congestion t cv]) x m i hiL
      rw [hlen0]; omega
    have hk' : reactionEnd ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) i ≤
        (tr ++ Entry.received x m :: hs).length →
        ∀ pc', congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
          (tr ++ Entry.received x m :: hs).length) = some pc' → pc'.cwnd ≤ cv.cwnd := hk
    have hle := hk' hre pc (by rw [htakeL]; exact hnow0)
    rw [hpcw] at hle
    exact hle
  refine ⟨fun _ => by omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc hstay
  -- the send is one of the old log's
  have hi'L : i' < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget2; cases hget2
    · rw [htail, get_after_arrival] at hget2
      rcases List.mem_append.mp (List.mem_of_getElem? hget2) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget2' : tr[i']? = some (.sent s n) := by
    rw [htail, List.getElem?_append_left hi'L] at hget2; exact hget2
  have hstream' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hstream; exact hstream
  have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
  have old := hsum i' s n hii' hi'L hget2' hstream' y (by omega) hcy2 hocc (stay_of_prefix (by simp) hstay)
  refine avoid_tail_zero tr.length (tr ++ Entry.received x m :: hs).length _ i' y
    c.congestion.round_end.val c'.congestion.round_end.val _ _ _ _ (by simp; omega) hi'L
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i' |>.trans
      (by rw [List.append_assoc])) ?_
    (hre.imp (congrArg UScalar.val) (fun h => by rw [h]; exact hcy2))
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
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
  · simp only [hgetL, htakeL, hnow0, hcub0]
    split_ifs with hc
    · rcases hcw with hcub | hle
      · simp [hcub] at hc
      · show c'.congestion.cwnd.val - pc.cwnd = 0
        rw [hpcw]; omega
    · rfl

#print axioms adv_repair_quiet

/-- The final row's previous loss window on the processed advancing ACK:
`adv_prev_loss` for the receive, its RTT sample and urgent report, and its
congestion record. -/
theorem adv_prev_loss_proc
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val) (hle' : c'.send.una.val ≤ c.send.max.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hloss : LossKeep c c' c'.send.una c.send.max) :
    rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  obtain ⟨-, -, -, -, -, o6, -, -, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hnf
  have hneu : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)),
      Neutral e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
    · rw [List.mem_singleton] at he
      exact (show Quiet3 e from Or.inr (Or.inr ⟨t, cv, he⟩)).neutral
  exact adv_prev_loss (m := m) o12.1 hep hnew hnxt huna hle' huna' hflight hloss.2.2.2.1 hloss.2.2.2.2
    hneu (by rw [procInc_entries]; simp) rfl

#print axioms adv_prev_loss_proc

end CongSync
end TcpLayerTopDataGeneralGoAdvCongCc
