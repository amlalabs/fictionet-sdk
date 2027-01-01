import TcpLayer.Lemmas.Arrive.AcceptedAck
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.SackStep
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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

import TcpLayer.Effect.Arrive.ArriveAckWith
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK row whose SEG.ACK (lifted to `a`) does not pass SND.UNA
(the same ACK or an old one), split at `handle_ece` and `duplicate`, for the ECN state and the
retransmission timer: `self1` is the row after the SACK step (ECN state,
timers, congestion state, SND.UNA, SND.MAX, clock, RTT state and agreed ECN
of `c`), `self2` is `handle_ece`'s row when ECN is on and the segment carries
ECN-Echo and `self1` otherwise, `self3` is the duplicate stage's row
(`TcpEffect.DuplicateStage`), and the returned row
keeps `self3`'s ECN state, retransmission timer and agreement, unless a
CLOSING row enters TIME-WAIT (`after_ack_go_ecn`). Read from the translated
`arrive_ack_with`. -/
theorem same_ack_ecn_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    ∃ (self1 self2 self3 : conn.Conn B E) (ece newSack : Bool),
      self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
        self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
      self1.rtt = c.rtt ∧ (self1.agreed.ecn = c.agreed.ecn ∧ self1.send.iss = c.send.iss) ∧
      (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = ece ∧
      (ece = true → arrive.Conn.handle_ece iR iM eR eM self1 = ok self2) ∧
      (ece = false → self2 = self1) ∧
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
      TcpEffect.DuplicateStage iR iM eR eM c self2 self3 seg a ece newSack ∧
      (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨ EcnEntry self3 c2) ∨
        (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) ∧
      (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
        EcnEntry self3 c2) ∧
      self1.cc = c.cc ∧ self1.settings = c.settings ∧
      (c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧ e = ece ∧
        c2.congestion = d.congestion) := by
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases hopen with h | h | h | h | h | h <;> rw [h] <;> nofun
  obtain ⟨_, newSack, ece, self1, self2, self3, self9, last, sackStep, eceStep, stage, entryStep, tail,
      after⟩ := TcpLayerArrive.accept_ack_unadvanced
    (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => Nat.not_lt.mpr hle due.2)).1
    notTimeWait hle
  have hself1 : self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
      self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
      self1.rtt = c.rtt ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
      self1.state = c.state ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.iss = c.send.iss ∧
      self1.settings = c.settings := by
    obtain ⟨_, _, _, _, rfl, -⟩ :=
      TcpLayerTopCloseArriveAckSpec.sack_step_row lwE sackStep hsacked hlim
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ecnKept, timersKept, congestionKept, unaKept, maxKept, finKept, clockKept,
    rttKept, agreementKept, controllerKept, stateKept, hasWindowKept, lastWindowKept, issKept,
    settingsKept⟩ := hself1
  have hece : (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = ece := by
    rw [eceBlock_of_step eceStep]
    unfold eceBlock ecnOn
    rw [agreementKept]
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [congestionKept, controllerKept]; exact hwf
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧ self2.state = c.state ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
      self2.send.iss = c.send.iss ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) := by
    cases eceStep with
    | ece _ _ h2 =>
      obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, mono, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      have hs2 := ok_inj h2
      subst hs2
      have h1c : self1.incarnation.congestion = c.congestion := congestionKept
      rw [h1c] at hframe
      refine ⟨hframe, unaKept, maxKept, stateKept,
        hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
      intro held
      have held1 : self1.incarnation.ecn.timer_hold = true := by
        change self1.ecn.timer_hold = true
        rw [ecnKept]; exact held
      have bound := mono (Or.inr held1)
      change self1.timers.retransmit.val ≤ tm.retransmit.val at bound
      rw [timersKept] at bound
      exact bound
    | plain =>
      refine ⟨(show self1.incarnation.congestion = c.congestion from congestionKept) ▸
          TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _,
        unaKept, maxKept, stateKept,
        hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
      intro _
      rw [timersKept]
  obtain ⟨hframe, huna, hmax, hst2, hhas, hlast, hagr2, hiss, heldMono⟩ := hself2
  have hst3 : self3.state = c.state := by
    rcases stage with ⟨_, h3⟩ | ⟨rfl, _⟩
    · exact (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans hst2
    · exact hst2
  -- the rest of the ACK check keeps the ECN state, the retransmission timer and the agreement,
  -- apart from the SACK entry's marker; without the entry the congestion state is as the row left it
  have hrest : (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨
      EcnEntry self3 c2) ∨ (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
      (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
        EcnEntry self3 c2) ∧
      (c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧
        e = ece ∧ c2.congestion = d.congestion) := by
    have e9 : ((EcnKeep self3 self9 ∧ self9.congestion = self3.congestion) ∨ EcnEntry self3 self9) ∧
        self9.state = self3.state := by
      rcases entryStep with rfl | ⟨-, -, h9⟩
      · exact ⟨Or.inl ⟨EcnKeep.refl _, rfl⟩, rfl⟩
      · exact enter_sack_recovery_ecn h9
    have hst9 : self9.state = c.state := e9.2.trans hst3
    have lastState : last.state = c.state := (congrArg (·.state) tail.1).trans hst9
    have rcc : c2.congestion = self9.congestion :=
      (TcpLayerTopDataGeneralGoReactCong.after_ack_cong after).1.trans (congrArg (·.congestion) tail.1)
    have rc : c2.congestion.recovery = self9.congestion.recovery :=
      congrArg congestion.Congestion.recovery rcc
    have hcc : c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧
        e = ece ∧ c2.congestion = d.congestion := by
      rcases entryStep with rfl | ⟨-, -, h9⟩
      · exact Or.inl rcc
      · exact Or.inr ⟨ece, false, newSack, self9, h9, rfl, rcc⟩
    rcases after_ack_go_ecn after with hk | ⟨hcl, htw⟩
    · have k96 : EcnKeep self9 c2 :=
        EcnKeep.trans (y := last) ⟨congrArg (·.ecn) tail.1, tail.2, congrArg (·.agreed) tail.1⟩ hk
      rcases e9.1 with ⟨k, hc9⟩ | k
      · exact ⟨Or.inl (Or.inl ⟨k.trans k96, rcc.trans hc9⟩),
          fun _ hne => absurd (rc.trans (congrArg (·.recovery) hc9)) hne, hcc⟩
      · exact ⟨Or.inl (Or.inr (k.keep k96 rc)), fun _ _ => k.keep k96 rc, hcc⟩
    · exact ⟨Or.inr ⟨lastState.symm.trans hcl, htw⟩, fun hntw => absurd htw hntw, hcc⟩
  have echoed : (ece = true → arrive.Conn.handle_ece iR iM eR eM self1 = ok self2) ∧
      (ece = false → self2 = self1) := by
    cases eceStep with
    | ece _ _ run => exact ⟨fun _ => run, nofun⟩
    | plain => exact ⟨nofun, fun _ => rfl⟩
  exact ⟨self1, self2, self3, ece, newSack, ecnKept, timersKept, congestionKept, unaKept,
    maxKept, finKept, clockKept, rttKept, ⟨agreementKept, issKept⟩, hece,
    echoed.1, echoed.2, hframe,
    huna, hmax, hhas, hlast, hagr2, stage, hrest.1, heldMono, hrest.2.1,
    controllerKept, settingsKept, hrest.2.2⟩

#print axioms same_ack_ecn_walk

end Walk
end TcpLayerTopDataGeneralGoSameAckFields
